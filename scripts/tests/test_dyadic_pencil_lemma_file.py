"""Lemma-file handling for the dyadic pencil parity probe.

Rows were parsed with eval(), so a crafted census file executed
arbitrary code; missing/malformed files and a bogus N trace-backed.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_dyadic_pencil_parity_lemma.py"


class DyadicPencilLemmaFile(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120, cwd=PROBE.parent,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertNotIn("PWNED", result.stdout)
        return result

    def test_crafted_and_malformed_files_refused_without_eval(self):
        with tempfile.TemporaryDirectory() as directory:
            evil = Path(directory) / "evil.txt"
            evil.write_text("  (__import__('os').system('echo PWNED'),(0,1),(2,3))\n")
            bad = Path(directory) / "bad.txt"
            bad.write_text("  ((0,1),\n")
            scalar = Path(directory) / "scalar.txt"
            scalar.write_text("  (1,2,3)\n")
            for path in (evil, bad, scalar, Path(directory) / "absent.txt"):
                with self.subTest(path=path.name):
                    self.assert_refused("lemma", "16", str(path))
            self.assert_refused("lemma", "bogus", str(evil))

    def test_invalid_fibres_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "rows.txt"
            for row in (((), (), ()), ((0, 1), (2,), (3, 4)),
                        ((0, 0), (1, 2), (3, 4)), ((0, 1), (2, 3), (3, 4))):
                with self.subTest(row=row):
                    path.write_text(f"  {row}\n")
                    self.assert_refused("lemma", "16", str(path))

    def test_failed_parity_refused_under_optimization(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "rows.txt"
            path.write_text("  ((0,2,4),(1,3,5),(6,7,8))\n")
            for flags in ([], ["-O"]):
                with self.subTest(flags=flags):
                    result = subprocess.run(
                        [sys.executable, *flags, str(PROBE), "lemma", "16", str(path)],
                        capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
                    )
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("parity lemma failed", result.stderr)
                    self.assertNotIn("all hold", result.stdout)

    def test_valid_row_still_checked(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "rows.txt"
            path.write_text("  ((0,1,2),(3,4,5),(6,7,8))\n")
            result = self.run_probe("lemma", "16", str(path))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("1 pencils", result.stdout)


if __name__ == "__main__":
    unittest.main()
