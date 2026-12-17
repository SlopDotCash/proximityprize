"""Certificate-path validation for the sparse cyclotomic probe.

A missing, empty, or directory ``--certificate`` path died with a
traceback, as did a certificate whose digest does not match the
pinned PRIMO certificate.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_sparse_cyclotomic_period.py"


class SparseCyclotomicCertificate(unittest.TestCase):
    def assert_refused(self, arg):
        result = subprocess.run(
            [sys.executable, str(PROBE), "--certificate", arg],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"arg={arg}")
        self.assertNotIn("subgroup order", result.stdout, f"arg={arg}")
        self.assertNotIn("Traceback", result.stderr, f"arg={arg}")

    def test_invalid_certificate_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            wrong = Path(tmp) / "wrong.cert"
            wrong.write_text("hello\n")
            for arg in ["", "/nonexistent-xyz.cert", tmp, str(wrong)]:
                with self.subTest(arg=arg):
                    self.assert_refused(arg)


if __name__ == "__main__":
    unittest.main()
