"""Argument validation for the power-sum coincidence probe.

No arguments tracebacked; a two-mask line crashed inside dependent(); masks of the wrong size or with exponents outside [0, N) crashed or were silently truncated, since d was never checked."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_identities/powersum_coincidences.py"


class PowersumCoincidencesArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=cwd or PROBE.parent)

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result


    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as d:
            cases = {"empty.txt": "# nothing\n", "duplicate.txt": "3 3 6\n",
                     "extra.txt": "SOL 3 5 6 8\n", "two.txt": "1 2\n", "size.txt": "ff 1 2\n",
                     "range.txt": "103 5 6\n", "nonhex.txt": "zz 5 6\n"}
            self.assert_refused(cwd=d)
            for name, text in cases.items():
                path = Path(d) / name; path.write_text(text, encoding="utf-8")
                with self.subTest(name=name):
                    self.assert_refused("8", "2", "97", str(path), cwd=d)
            good = Path(d) / "good.txt"; good.write_text("3 5 6\n", encoding="utf-8")
            self.assert_refused("8", "2", "100", str(good), cwd=d)
            self.assert_refused("8", "2", "65", str(good), cwd=d)

    def test_valid_masks_still_work(self):
        with tempfile.TemporaryDirectory() as d:
            good = Path(d) / "good.txt"; good.write_text("3 5 6\n", encoding="utf-8")
            result = self.run_probe("8", "2", "97", str(good), cwd=d)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("'AB'", result.stdout)


if __name__ == "__main__":
    unittest.main()
