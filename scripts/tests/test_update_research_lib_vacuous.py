"""The research umbrella generator must not write an empty All.lean.

With zero tracked non-excluded research modules (the research tree
renamed, or the script run against the wrong tree), ``render_umbrella``
returned ``""`` and ``update`` overwrote ``All.lean`` with that empty
text, printed ``0 imports`` and exited 0 -- silently dropping every
research import instead of failing closed, as the neighbouring
zero-input guards in check-layout.py and check-research-boundary.py do.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "update-research-lib.py"
TARGET = Path("ArkLib/Research/ProximityGap/All.lean")


class VacuousUmbrellaTests(unittest.TestCase):
    def run_generator(self, root):
        scripts = root / "scripts"
        scripts.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(SCRIPT, scripts / "update-research-lib.py")
        return subprocess.run(
            [sys.executable, str(scripts / "update-research-lib.py")],
            capture_output=True, text=True)

    def make_repo(self, root, modules):
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        target = root / TARGET
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text("import ArkLib.Research.ProximityGap.Kept\n",
                          encoding="utf-8")
        for name in modules:
            (target.parent / name).write_text("", encoding="utf-8")
        subprocess.run(["git", "add", "-A"], cwd=root, check=True)
        return target

    def test_zero_modules_fails_closed_and_keeps_umbrella(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = self.make_repo(root, [])
            result = self.run_generator(root)
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn("No tracked Lean modules", result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(
                target.read_text(encoding="utf-8"),
                "import ArkLib.Research.ProximityGap.Kept\n")

    def test_tracked_module_still_generates_umbrella(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = self.make_repo(root, ["New.lean"])
            result = self.run_generator(root)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertEqual(
                target.read_text(encoding="utf-8"),
                "import ArkLib.Research.ProximityGap.New\n")


if __name__ == "__main__":
    unittest.main()
