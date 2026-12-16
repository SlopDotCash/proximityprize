"""transfer_norms_check64 must refuse invalid arguments instead of proceeding."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/transfer_norms/check64.py"


class TransferNormsCheck64ArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "empty.txt").write_text("")
            Path(tmp, "clean.lean").write_text(
                "/-\nCopyright (c) 2026 Someone\nAuthors: Someone\n-/\n\n"
                "/-! Module. -/\nset_option autoImplicit false\n")
            args = [a.replace("{TMP}", tmp) for a in ['{TMP}/empty.txt', '193']]
            result = subprocess.run(
                [sys.executable, str(SCRIPT), *args],
                capture_output=True, text=True, timeout=60, cwd=ROOT,
            )
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("no SOL", result.stderr)
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
