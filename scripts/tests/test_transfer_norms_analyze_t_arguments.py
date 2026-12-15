"""transfer_norms_analyze_t must refuse invalid arguments instead of proceeding."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/transfer_norms/analyze_T.py"


class TransferNormsAnalyzeTArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "empty.txt").write_text("")
            Path(tmp, "clean.lean").write_text(
                "/-\nCopyright (c) 2026 Someone\nAuthors: Someone\n-/\n\n"
                "/-! Module. -/\nset_option autoImplicit false\n")
            args = [a.replace("{TMP}", tmp) for a in ['16', '4', '65', '{TMP}/empty.txt']]
            result = subprocess.run(
                [sys.executable, str(SCRIPT), *args],
                capture_output=True, text=True, timeout=60, cwd=ROOT,
            )
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("usage:", result.stderr)
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
