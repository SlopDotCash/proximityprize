"""residual_census must refuse duplicate scalar options.

Plain argparse ``store`` is last-wins, so ``--out x --out y`` wrote
only y and ``--root A --root B`` scanned only B; the first values were
silently dropped instead of failing as a usage error.
"""
from pathlib import Path
import subprocess
import sys
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "residual_census.py"


def run(*args):
    return subprocess.run([sys.executable, str(SCRIPT), *args],
                          capture_output=True, text=True, timeout=120)


class DuplicateOptionsTests(unittest.TestCase):
    def test_duplicate_options_are_refused(self):
        for args in (
                ("--out", "x.json", "--out", "y.json"),
                ("--root", "A", "--root", "B"),
                ("--wiki-out", "a.md", "--wiki-out", "b.md"),
        ):
            with self.subTest(args=args):
                result = run(*args)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("may only be given once", result.stderr)

    def test_help_still_works(self):
        self.assertEqual(run("--help").returncode, 0)


if __name__ == "__main__":
    unittest.main()
