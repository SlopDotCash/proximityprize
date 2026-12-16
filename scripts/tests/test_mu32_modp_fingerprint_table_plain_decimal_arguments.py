"""mu32_modp_fingerprint_table_plain must refuse mistyped integer arguments instead of proceeding."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/probe_mu32_modp_fingerprint_table.py"


class Mu32ModpFingerprintTablePlainArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            args = [a.replace("{tmp}", tmp) for a in ['+97', '16', '{tmp}/table.txt']]
            result = subprocess.run(
                [sys.executable, str(SCRIPT), *args],
                capture_output=True, text=True, timeout=60,
            )
            self.assertFalse(Path(tmp, "table.txt").exists())
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("usage:", result.stderr)


if __name__ == "__main__":
    unittest.main()
