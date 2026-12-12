"""check-imports.sh must report a missing generated umbrella, not die on it.

The backup loop copied all five generated files unguarded, so a checkout
missing one (e.g. a deleted ``ArkLib/Extensions.lean`` -- exactly the
out-of-date state the check exists to report) died with a raw
``cp: cannot stat`` before any generator ran and produced no verdict.
The missing file must be recorded like the concurrent-deletion markers
``snapshot()`` already uses, reported as out of date, and its original
absence restored afterwards.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "check-imports.sh"
FILES = {
    "ArkLib.lean": "import ArkLib.Basic\n",
    "lakefile.toml": "[package]\nname = \"ArkLib\"\n",
    "ArkLib/Downstream.lean": "import ArkLib.Downstream.Basic\n",
    "ArkLib/Research/ProximityGap/All.lean": "import ArkLib.Research.All\n",
}
MISSING = "ArkLib/Extensions.lean"


class CheckImportsMissingUmbrella(unittest.TestCase):
    def make_repo(self, root, update_body):
        subprocess.run(["git", "init", "-q", str(root)], check=True)
        scripts = root / "scripts"
        (scripts / "integration").mkdir(parents=True)
        shutil.copy2(SCRIPT, scripts / "check-imports.sh")
        (scripts / "integration" / "check_consolidation.py").write_text("")
        (scripts / "check-research-boundary.py").write_text("")
        (scripts / "update-research-lib.py").write_text("")
        update = scripts / "update-lib.sh"
        update.write_text("#!/usr/bin/env bash\nset -euo pipefail\n" + update_body)
        update.chmod(0o755)
        for name, content in FILES.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")

    def run_check(self, root):
        return subprocess.run(
            ["bash", str(root / "scripts" / "check-imports.sh")],
            cwd=root, env=dict(os.environ, TMPDIR=str(root)),
            text=True, capture_output=True, check=False,
        )

    def test_missing_umbrella_regenerated_is_reported_and_absence_restored(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_repo(root, "echo 'import ArkLib.Extensions.Basic' "
                                 "> ArkLib/Extensions.lean\n")
            result = self.run_check(root)
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn("ArkLib/Extensions.lean is out of date", result.stdout)
            self.assertNotIn("cannot stat", result.stderr)
            # The check borrows the tree: the file was absent before, so
            # the generated copy must not be left behind.
            self.assertFalse((root / MISSING).exists())
            for name, content in FILES.items():
                self.assertEqual((root / name).read_text(encoding="utf-8"),
                                 content, name)

    def test_missing_umbrella_not_regenerated_is_still_reported(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_repo(root, "true\n")
            result = self.run_check(root)
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn("ArkLib/Extensions.lean is out of date", result.stdout)
            self.assertNotIn("cannot stat", result.stderr)
            self.assertFalse((root / MISSING).exists())


if __name__ == "__main__":
    unittest.main()
