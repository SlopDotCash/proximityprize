"""sw1_f1_middle_slot_lift_plain must refuse mistyped integer arguments instead of proceeding."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/sw1_f1_middle_slot_lift.py"


class Sw1F1MiddleSlotLiftPlainArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            args = [a.replace("{tmp}", tmp) for a in []]
            result = subprocess.run(
                [sys.executable, str(SCRIPT), *args],
                capture_output=True, text=True, timeout=60,
                env={**os.environ, **{'SW1_B_TRIALS': '+1'}},
            )
            self.assertFalse(Path(tmp, "table.txt").exists())
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("usage:", result.stderr)


if __name__ == "__main__":
    unittest.main()
