"""The metadata output must be a separate regular file.

write_metadata used to write_text whatever path it was given: a FIFO
blocked forever, a symlink or hard link wrote through to another file,
and passing the manifest path replaced lake-manifest.json with the
metadata that merely hashes it.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "build_timing_metadata.py"
MANIFEST = '{"packages": []}\n'


class OutputFileTests(unittest.TestCase):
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

    def assert_refused(self, make_output):
        with tempfile.TemporaryDirectory() as directory:
            manifest = Path(directory) / "lake-manifest.json"
            manifest.write_text(MANIFEST, encoding="utf-8")
            output = make_output(Path(directory), manifest)
            result = self.run_writer(directory, output)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("separate regular file", result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(manifest.read_text(encoding="utf-8"), MANIFEST)

    def test_manifest_path_itself_is_refused(self):
        self.assert_refused(lambda root, manifest: manifest)

    def test_symlink_output_is_refused(self):
        def make(root, manifest):
            victim = root / "victim.txt"
            victim.write_text("keep\n", encoding="utf-8")
            link = root / "metadata.json"
            link.symlink_to(victim)
            return link
        self.assert_refused(make)

    @unittest.skipUnless(hasattr(os, "mkfifo"), "requires POSIX named pipes")
    def test_fifo_output_is_refused_instead_of_blocking(self):
        def make(root, manifest):
            fifo = root / "metadata.json"
            os.mkfifo(fifo)
            return fifo
        self.assert_refused(make)

    def test_plain_output_still_written(self):
        with tempfile.TemporaryDirectory() as directory:
            manifest = Path(directory) / "lake-manifest.json"
            manifest.write_text(MANIFEST, encoding="utf-8")
            output = Path(directory) / "metadata.json"
            result = self.run_writer(directory, output)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn('"schema_version": 1',
                          output.read_text(encoding="utf-8"))
            self.assertEqual(manifest.read_text(encoding="utf-8"), MANIFEST)


if __name__ == "__main__":
    unittest.main()
