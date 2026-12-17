"""A .lean output path is refused, not overwritten with metadata JSON.

write_metadata already refused a FIFO, a symlink or hard link, and the
manifest path itself -- but a Lean source is a plain, unlinked, regular
file, so passing one as the output replaced the source with the timing
metadata that merely describes its build.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "build_timing_metadata.py"
MANIFEST = '{"packages": []}\n'
SOURCE = "theorem foo : True := trivial\n"


class LeanOutputTests(unittest.TestCase):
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

    def test_existing_lean_source_is_refused_and_kept(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lake-manifest.json").write_text(MANIFEST, encoding="utf-8")
            source = root / "Foo.lean"
            source.write_text(SOURCE, encoding="utf-8")
            result = self.run_writer(directory, source)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("separate regular file", result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(source.read_text(encoding="utf-8"), SOURCE)

    def test_new_lean_output_is_refused_and_not_created(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lake-manifest.json").write_text(MANIFEST, encoding="utf-8")
            for name in ("New.lean", "New.LEAN"):
                with self.subTest(name=name):
                    output = root / name
                    result = self.run_writer(directory, output)
                    self.assertNotEqual(result.returncode, 0,
                                        result.stdout + result.stderr)
                    self.assertIn("separate regular file", result.stderr)
                    self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
