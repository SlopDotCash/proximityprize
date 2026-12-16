"""pl_heuristic_plain must refuse signed histogram counts instead of proceeding."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/transfer_separating_inputs/pl_heuristic.py"


class PlHeuristicPlainArgumentsTests(unittest.TestCase):
    def test_signed_count_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            raw = Path(tmp, "pl_16_97.txt")
            raw.write_text(
                "n=16 p=97\nm=2 canonA=10 PLmax=3 hist PL: 0 0 +5\n",
                encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(raw)],
                capture_output=True, text=True, timeout=60,
            )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("malformed histogram counts", result.stderr)


if __name__ == "__main__":
    unittest.main()
