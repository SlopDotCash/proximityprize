"""A research module named ``_.lean`` must be quoted in the umbrella.

``_PLAIN_COMPONENT`` matches a bare underscore, so ``module_name``
emitted ``import ArkLib.Research.ProximityGap._`` -- but ``_`` is
Lean's anonymous placeholder, not a name component, so the generated
umbrella does not parse as an import of that module. Quoting it
(``«_»``) spells the component the same way a hyphenated or keyword
component is already spelled.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "update-research-lib.py"
TARGET = Path("ArkLib/Research/ProximityGap/All.lean")


class UnderscoreModuleTests(unittest.TestCase):
    def test_underscore_module_is_quoted(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            target = root / TARGET
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text("", encoding="utf-8")
            (target.parent / "_.lean").write_text("", encoding="utf-8")
            (target.parent / "New.lean").write_text("", encoding="utf-8")
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            scripts = root / "scripts"
            scripts.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(SCRIPT, scripts / "update-research-lib.py")
            result = subprocess.run(
                [sys.executable, str(scripts / "update-research-lib.py")],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertEqual(
                target.read_text(encoding="utf-8"),
                "import ArkLib.Research.ProximityGap.New\n"
                "import ArkLib.Research.ProximityGap.«_»\n")


if __name__ == "__main__":
    unittest.main()
