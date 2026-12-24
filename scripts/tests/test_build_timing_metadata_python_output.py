"""A .py output path is refused, not overwritten with metadata JSON.

write_metadata already refused a FIFO, a symlink or hard link, the
manifest path itself, and a .lean source -- but a Python source is
also a plain, unlinked, regular file, so passing one as the output
replaced it (this writer itself included) with the timing metadata.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "build_timing_metadata.py"
MANIFEST = '{"packages": []}\n'
SOURCE = "print('keep me')\n"


class PythonOutputTests(unittest.TestCase):
    def run_writer(self, directory, output):
        env = dict(os.environ)
        env.update({
            "BUILD_TIMING_MANIFEST": str(Path(directory) / "lake-manifest.json"),
            "BUILD_TIMING_RUN_ID": "1",
            "BUILD_TIMING_RUN_ATTEMPT": "1",
            "BUILD_TIMING_EVENT": "push",
            "BUILD_TIMING_CHECKOUT_SHA": "a" * 40,
            "BUILD_TIMING_REF": "refs/heads/main",
            "RUNNER_OS": "Linux",
            "RUNNER_ARCH": "X64",
        })
        return subprocess.run(
            [sys.executable, str(SCRIPT), str(output)],
            capture_output=True, text=True, timeout=30, env=env)

    def test_existing_python_source_is_refused_and_kept(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lake-manifest.json").write_text(MANIFEST, encoding="utf-8")
            source = root / "writer.py"
            source.write_text(SOURCE, encoding="utf-8")
            result = self.run_writer(directory, source)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("separate regular file", result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(source.read_text(encoding="utf-8"), SOURCE)

    def test_new_python_output_is_refused_and_not_created(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lake-manifest.json").write_text(MANIFEST, encoding="utf-8")
            for name in ("New.py", "New.PY"):
                with self.subTest(name=name):
                    output = root / name
                    result = self.run_writer(directory, output)
                    self.assertNotEqual(result.returncode, 0,
                                        result.stdout + result.stderr)
                    self.assertIn("separate regular file", result.stderr)
                    self.assertFalse(output.exists())

    def test_plain_json_output_still_written(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lake-manifest.json").write_text(MANIFEST, encoding="utf-8")
            output = root / "metadata.json"
            result = self.run_writer(directory, output)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn('"schema_version": 1',
                          output.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
