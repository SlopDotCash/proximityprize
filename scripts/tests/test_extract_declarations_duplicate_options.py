"""extract_declarations must refuse duplicate --root/--out options.

Plain argparse ``store`` is last-wins, so ``--root A --root B`` scanned
only B and ``--out x.json --out y.json`` wrote only y.json; the first
values were silently dropped instead of failing as a usage error.
"""
from pathlib import Path
import subprocess
import sys
import unittest

SCRIPT = (Path(__file__).resolve().parents[1]
          / "kb" / "extract_declarations.py")


def run(*args):
    return subprocess.run([sys.executable, str(SCRIPT), *args],
                          capture_output=True, text=True, timeout=120)


class DuplicateOptionsTests(unittest.TestCase):
    def test_duplicate_options_are_refused(self):
        for args in (
                ("--root", "A", "--root", "B"),
                ("--out", "x.json", "--out", "y.json"),
                ("--root", "A", "B", "--root", "C"),
        ):
            with self.subTest(args=args):
                result = run(*args)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("may only be given once", result.stderr)

    def test_single_spelling_and_help_still_work(self):
        result = run("--root", "/nonexistent-xyz")
        self.assertIn("Missing roots", result.stderr)
        self.assertEqual(run("--help").returncode, 0)


if __name__ == "__main__":
    unittest.main()
