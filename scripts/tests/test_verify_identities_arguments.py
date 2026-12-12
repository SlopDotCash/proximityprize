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

    def census(self, directory, body="g=64\n1 2 4\n"):
        path = Path(directory) / "raw.txt"
        path.write_text(body, encoding="utf-8")
        return str(path)

    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            raw = self.census(directory)
            header_only = self.census(directory, "g=64\n")
            for args in [("8", "2", "97", raw, "0"), ("8", "2", "97", raw, "-1"),
                         ("8", "2", "97", raw, "1", "EXTRA"),
                         ("8", "3", "97", raw), ("8", "2", "91", raw),
                         ("8", "2", "101", raw), ("8", "2", "97", header_only),
                         ("8", "2", "97", str(Path(directory) / "missing.txt"))]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
