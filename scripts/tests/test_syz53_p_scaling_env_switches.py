"""syz53_p_scaling_env must refuse mistyped boolean environment switches."""
import os
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/probe_syz53_p_scaling.py"


class Syz53PScalingEnvArgumentsTests(unittest.TestCase):
    def test_mistyped_switch_refused(self):
        result = subprocess.run(
            [sys.executable, str(SCRIPT)],
            capture_output=True, text=True, timeout=20,
            env={**os.environ, "SYZ53_QUICK": "banana"},
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("usage:", result.stderr)


if __name__ == "__main__":
    unittest.main()
