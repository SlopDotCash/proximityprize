"""The MCA sampler must refuse an unwritable --out before sampling.

A directory (or a parent that is a file) tracebacked only after every
regime had been sampled and printed, losing the report.
"""
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/proximity_prize_mca_sampler.py"


class McaSamplerOutput(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def test_output_directory_refused_before_sampling(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.assert_refused(
                "--q", "101", "--n", "12", "--k", "2",
                "--pairs-per-family", "1", "--out", directory)
            self.assertNotIn("eps_mca", result.stdout)

    def test_output_parent_file_refused_before_sampling(self):
        with tempfile.TemporaryDirectory() as directory:
            blocker = Path(directory) / "blocker"
            blocker.write_text("not a directory", encoding="utf-8")
            result = self.assert_refused(
                "--q", "101", "--n", "12", "--k", "2",
                "--pairs-per-family", "1", "--out", str(blocker / "report.json"))
            self.assertNotIn("eps_mca", result.stdout)

    def test_linked_output_refused_before_sampling(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "source"
            source.write_text("preserve me")
            hard = Path(directory) / "alias.json"
            hard.hardlink_to(source)
            loop = Path(directory) / "loop"
            loop.symlink_to(loop)
            for target in (hard, loop, loop / "report.json"):
                with self.subTest(target=target):
                    result = self.assert_refused(
                        "--q", "101", "--n", "12", "--k", "2",
                        "--pairs-per-family", "1", "--out", str(target))
                    self.assertIn("--out", result.stderr)
                    self.assertNotIn("eps_mca", result.stdout)
            self.assertEqual(source.read_text(), "preserve me")

    def test_valid_output_still_written(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "nested" / "report.json"
            result = self.run_probe(
                "--q", "101", "--n", "12", "--k", "2",
                "--pairs-per-family", "1", "--out", str(out))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(out.is_file())


if __name__ == "__main__":
    unittest.main()
