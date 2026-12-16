"""census_32_6_97_hex must refuse signed hex mask tokens instead of proceeding."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/transfer_wall_referee/census_32_6_97.py"


class Census32697HexArgumentsTests(unittest.TestCase):
    def test_signed_hex_mask_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            raw = Path(tmp, "raw.txt")
            raw.write_text("+3f fc0 3f000\n", encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(raw)],
                capture_output=True, text=True, timeout=60,
            )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("malformed census line", result.stderr)


if __name__ == "__main__":
    unittest.main()
