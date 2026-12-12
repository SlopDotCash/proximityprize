"""Argument-validation tests for probe_dyadic_pencil_parity_lemma.py.

Any unrecognised mode fell through to regulator(), so a typo such as
"lattic" printed regulator determinants with exit 0 instead of the
requested lattice check.  In lemma mode an empty file reported
"0 pencils, 0 lemma instances, all hold", and exponents outside 0..n-1
were checked as if they were sites of mu_n.  Such invocations must be
refused.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_dyadic_pencil_parity_lemma.py")


class DyadicPencilParityArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def run_lemma(self, n, text):
        with tempfile.NamedTemporaryFile(
                "w", suffix=".txt", delete=False) as handle:
            handle.write(text)
            path = handle.name
        try:
            return self.run_probe("lemma", str(n), path)
        finally:
            Path(path).unlink(missing_ok=True)

    def test_valid_modes_run(self):
        result = self.run_probe("regulator")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("8 det =", result.stdout)
        result = self.run_lemma(16, "  ((0, 1), (2, 3), (4, 5))\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("1 pencils", result.stdout)
        self.assertIn("all hold", result.stdout)

    def test_invalid_invocations_refused_without_output(self):
        for args in [("lattic",), ("lemma",), ("lemma", "16"),
                     ("regulator", "extra"), ()]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")
        for n, text in [(16, ""),                       # empty: "all hold"
                        (12, "  ((0, 1), (2, 3), (4, 5))\n"),
                        (16, "  ((0, 1), (2, 3), (4, 16))\n")]:
            with self.subTest(n=n, text=text):
                result = self.run_lemma(n, text)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
