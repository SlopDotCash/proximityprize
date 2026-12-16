"""fourth_order_brion_bands must refuse invalid arguments instead of proceeding."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/fourth_order_lists/brion_bands.py"


class FourthOrderBrionBandsArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "empty.txt").write_text("")
            Path(tmp, "rows.json").write_text('[{"acc_classes": []}]')
            Path(tmp, "levels.json").write_text('[{"case": "II"}]')
            args = [a.replace("{TMP}", tmp) for a in ['-1', '1', '0', '0']]
            result = subprocess.run(
                [sys.executable, str(SCRIPT), *args],
                capture_output=True, text=True, timeout=60, cwd=ROOT,
            )
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Usage:", result.stderr)
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
