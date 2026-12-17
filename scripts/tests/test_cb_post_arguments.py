"""Argument validation for the cbsearch HIT post-processor.

No input file printed "classes 0" for a search that never ran, a
composite p has no F_p arithmetic, and a g whose order is not
exactly n makes the grid points repeat.
"""
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/post.py"


class CbPostArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120, cwd=cwd or ROOT,
        )

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            empty = Path(directory) / "empty.txt"
            empty.write_text("", encoding="utf-8")
            bad = Path(directory) / "bad.txt"
            bad.write_text("HIT only three fields\n", encoding="utf-8")
            for args in [("8", "2", "17", "2"), ("8", "2", "15", "2", str(empty)),
                         ("8", "2", "17", "4", str(empty)),
                         ("8", "-1", "17", "2", str(empty)),
                         ("8", "2", "17", "2", str(Path(directory) / "missing.txt")),
                         ("8", "2", "17", "2", str(bad))]:
                with self.subTest(args=args):
                    result = self.assert_refused(*args)
                    self.assertNotIn("classes 0", result.stdout)

    def test_hit_masks_and_counts(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "hits"
            for line in ("HIT 1 1 1 1 2 100", "HIT 1 1 1 1 1 4",
                         "HIT 1 1 1 1 2 -1", "HIT 2 1 1 1 2 4"):
                path.write_text(line)
                self.assert_refused("8", "2", "17", "2", str(path))
            path.write_text("")
            # 73 divides one common Miller-Rabin base but is prime.
            self.assertEqual(self.run_probe("8", "2", "73", "10", str(path)).returncode, 0)

    def test_valid_empty_input_still_runs(self):
        with tempfile.TemporaryDirectory() as directory:
            empty = Path(directory) / "empty.txt"
            empty.write_text("", encoding="utf-8")
            result = self.run_probe("8", "2", "17", "2", str(empty))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("classes 0", result.stdout)



if __name__ == "__main__":
    unittest.main()
