"""Argument validation for the pencil identity verifier.

A max of 0 (or less) verified no pencil at all and exited 0, a
header-only census file did the same, and extra arguments were
dropped. p must be a prime 1 mod N for the F_p / mu_N arithmetic.
"""
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_identities/verify_identities.py"


class VerifyIdentitiesArguments(unittest.TestCase):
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

    def census(self, directory, body="g=64\n11 22 44\n", name="raw.txt"):
        path = Path(directory) / name
        path.write_text(body, encoding="utf-8")
        return str(path)

    def test_valid_pencil(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_probe("8", "2", "97", self.census(directory))
            self.assertEqual(result.returncode, 0, result.stderr)
            for key in ("pencil", "I1_values", "I2", "Omega_odd"):
                self.assertIn(f"'{key}': True", result.stdout)

    def test_invalid_census_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            for body in ("g=640\n11 22 44", "g=64 g=3\n11 22 44",
                         "g=64\n11 22", "g=64\n11 22 xyz", "g=64\n1 2 4",
                         "g=64\n11 13 44", "g=64\n11 22 104", "g=64\n3 c 30"):
                with self.subTest(body=body):
                    self.assert_refused("8", "2", "97", self.census(directory, body))

    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            raw = self.census(directory)
            header_only = self.census(directory, "g=64\n", "header.txt")
            for args in [("8", "2", "97", raw, "0"), ("8", "2", "97", raw, "-1"),
                         ("8", "2", "97", raw, "1", "EXTRA"),
                         ("6", "2", "97", raw), ("8", "3", "97", raw), ("8", "2", "91", raw),
                         ("8", "2", "101", raw), ("8", "2", "97", header_only),
                         ("8", "2", "97", str(Path(directory) / "missing.txt"))]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
