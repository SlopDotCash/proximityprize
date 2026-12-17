import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
SPACED = "ArkLib/Research/ProximityGap/Has Space.lean"


class SpacedBaselinePathTests(unittest.TestCase):
    def run_lint(self, baseline, files):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            scripts = root / "scripts"
            scripts.mkdir()
            for name in ("lint-style.py", "lean_lexer.py"):
                shutil.copy(SCRIPTS / name, scripts / name)
            (scripts / "style-exceptions.txt").write_text(
                baseline, encoding="utf-8")
            for relative, text in files.items():
                target = root / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text, encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(scripts / "lint-style.py"), *files],
                cwd=root, capture_output=True, text=True)

    def test_spaced_path_exception_is_read_and_applied(self):
        result = self.run_lint(
            f"{SPACED} : line 1 : ERR_LIN : Line has more than 100 characters\n",
            {SPACED: "import ArkLib." + "A" * 100 + "\n"})
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_spaced_path_num_lin_watermark_is_read(self):
        baseline = "".join(
            f"{SPACED} : line 1 : {code} : fixture\n"
            for code in ("ERR_COP", "ERR_MOD"))
        baseline += (f"{SPACED} : line 1 : ERR_NUM_LIN : "
                     "1900 file contains 1600 lines, try to split it up\n")
        body = "".join(
            f"theorem fixture{i} : True := trivial\n" for i in range(1600))
        result = self.run_lint(baseline, {SPACED: body})
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_unknown_errno_for_spaced_path_still_fails_closed(self):
        result = self.run_lint(
            f"{SPACED} : line 1 : ERR_FAKE : fixture\n",
            {SPACED: "theorem fixture : True := trivial\n"})
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("unexpected errno", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
