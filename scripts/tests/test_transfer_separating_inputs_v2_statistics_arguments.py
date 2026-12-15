"""transfer_separating_inputs_v2_statistics must refuse invalid arguments instead of proceeding."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/transfer_separating_inputs/v2_statistics.py"


class TransferSeparatingInputsV2StatisticsArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            args = [tmp if a == "{TMP}" else a for a in ['{TMP}', '32', '8']]
            result = subprocess.run(
                [sys.executable, str(SCRIPT), *args],
                capture_output=True, text=True, timeout=60, cwd=ROOT,
            )
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("no census files", result.stderr)
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
