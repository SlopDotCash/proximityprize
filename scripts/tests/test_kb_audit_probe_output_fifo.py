import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (
    Path(__file__).resolve().parents[1]
    / "kb"
    / "audit_probe_retention.py"
)


class AuditOutputFifoTests(unittest.TestCase):
    def test_fifo_output_is_refused_instead_of_blocking(self):
        with tempfile.TemporaryDirectory() as directory:
            fifo = Path(directory) / "inventory.json"
            os.mkfifo(fifo)
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--output", str(fifo)],
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertNotEqual(
                result.returncode, 0, result.stdout + result.stderr
            )
            self.assertIn("non-regular", result.stderr)


if __name__ == "__main__":
    unittest.main()
