"""fourth_order_late_eleven_part must refuse invalid arguments instead of proceeding."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/fourth_order_lists/late_eleven.py"


class FourthOrderLateElevenPartArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "empty.txt").write_text("")
            Path(tmp, "rows.json").write_text('[{"acc_classes": []}]')
            Path(tmp, "levels.json").write_text('[{"case": "II"}]')
            Path(tmp, "Mod.lean").write_text("theorem x : True := trivial\n")
            Path(tmp, "src.lean").write_text("import Foo\ntheorem x : True := trivial\n")
            args = [a.replace("{TMP}", tmp) for a in ['--part', 'primary']]
            result = subprocess.run(
                [sys.executable, str(SCRIPT), *args],
                capture_output=True, text=True, timeout=60, cwd=ROOT,
            )
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("usage:", result.stderr)
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
