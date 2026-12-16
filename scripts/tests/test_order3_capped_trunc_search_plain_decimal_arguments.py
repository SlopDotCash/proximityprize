"""order3_capped_trunc_search_plain must refuse mistyped integer arguments instead of proceeding."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/fourth_order_lists/order3_capped_trunc_search.py"


class Order3CappedTruncSearchPlainArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            args = [a.replace("{tmp}", tmp) for a in ['+2', 'bls', '1', '1', '0', '0', '0', '0', '0']]
            result = subprocess.run(
                [sys.executable, str(SCRIPT), *args],
                capture_output=True, text=True, timeout=60,
                env={**os.environ, **{}},
            )
            self.assertFalse(Path(tmp, "table.txt").exists())
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("usage:", result.stderr)


if __name__ == "__main__":
    unittest.main()
