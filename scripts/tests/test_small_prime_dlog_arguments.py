"""Argument-validation tests for probe_small_prime_dlog_table.py.

The table is over mu_N in F_p.  A negative N passed the old divisibility
assert ((p - 1) % -16 == 0) and wrote a header-only table "-16 96" with
exit 0, ready to be consumed downstream as an empty domain.  The assert
also vanished under python -O.  Invalid invocations must be refused
before the output file is created.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

PROBE = (Path(__file__).resolve().parents[1] / "probes"
         / "probe_small_prime_dlog_table.py")


class SmallPrimeDlogArguments(unittest.TestCase):
    def run_probe(self, *args):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "table.txt"
            result = subprocess.run(
                [sys.executable, str(PROBE), *args, str(output)],
                capture_output=True, text=True, timeout=60)
            text = output.read_text() if output.exists() else None
            return result, text

    def test_valid_table_written(self):
        result, text = self.run_probe("97", "16")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIsNotNone(text)
        self.assertEqual(text.splitlines()[0], "16 96")
        self.assertEqual(len(text.splitlines()), 17)

    def test_invalid_domains_refused_without_file(self):
        cases = [
            ("97", "-16"),   # wrote header "-16 96", exit 0
            ("97", "1"),
            ("97", "0"),
            ("97", "10"),    # 10 does not divide 96
            ("91", "15"),    # composite modulus
            ("1", "2"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result, text = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertIsNone(text)


if __name__ == "__main__":
    unittest.main()
