"""check-imports.sh must check its own checkout, not the caller's.

The script used to ``cd`` to ``git rev-parse --show-toplevel``, which
resolves the caller's tree: invoking it by path (or through a symlink)
from inside another checkout regenerated, compared, and restored that
checkout's umbrellas and reported a verdict for a tree it never looked
at. It now resolves its own directory, following symlinks, and checks
the checkout it lives in.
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
    "ArkLib/Extensions.lean": "import ArkLib.Extensions.Basic\n",
    "ArkLib/Downstream.lean": "import ArkLib.Downstream.Basic\n",
    "ArkLib/Research/ProximityGap/All.lean": "import ArkLib.Research.All\n",
}


class CheckImportsOwnCheckout(unittest.TestCase):
    def make_repo(self, root, stale):
        subprocess.run(["git", "init", "-q", str(root)], check=True)
        scripts = root / "scripts"
        (scripts / "integration").mkdir(parents=True)
        shutil.copy2(SCRIPT, scripts / "check-imports.sh")
        (scripts / "integration" / "check_consolidation.py").write_text("")
        (scripts / "check-research-boundary.py").write_text("")
        (scripts / "update-research-lib.py").write_text("")
        update = scripts / "update-lib.sh"
        # A stale checkout's generator rewrites ArkLib.lean, so the check
        # must report it out of date; a clean one regenerates it as-is.
        update.write_text(
            "#!/usr/bin/env bash\n"
            "set -euo pipefail\n"
            + ("echo 'import ArkLib.Generated' > ArkLib.lean\n" if stale
               else "cat ArkLib.lean > ArkLib.lean.tmp"
                    " && mv ArkLib.lean.tmp ArkLib.lean\n")
        )
        update.chmod(0o755)
        for name, content in FILES.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")

    def test_invoked_from_another_checkout_checks_its_own(self):
        with tempfile.TemporaryDirectory() as directory:
            own = Path(directory) / "own"
            caller = Path(directory) / "caller"
            self.make_repo(own, stale=True)
            self.make_repo(caller, stale=False)
            result = subprocess.run(
                ["bash", str(own / "scripts" / "check-imports.sh")],
                cwd=caller, env=dict(os.environ, TMPDIR=directory),
                text=True, capture_output=True, check=False,
            )
            # The stale own checkout is reported, not the clean caller.
            self.assertEqual(result.returncode, 1,
                             result.stdout + result.stderr)
            self.assertIn("ArkLib.lean is out of date", result.stdout)
            # Both trees keep their original umbrellas afterwards.
            for root in (own, caller):
                self.assertEqual(
                    (root / "ArkLib.lean").read_text(encoding="utf-8"),
                    FILES["ArkLib.lean"], str(root))

    def test_invoked_through_symlink_checks_its_own(self):
        with tempfile.TemporaryDirectory() as directory:
            own = Path(directory) / "own"
            caller = Path(directory) / "caller"
            self.make_repo(own, stale=True)
            self.make_repo(caller, stale=False)
            link = caller / "check-imports-link.sh"
            link.symlink_to(own / "scripts" / "check-imports.sh")
            result = subprocess.run(
                ["bash", str(link)],
                cwd=caller, env=dict(os.environ, TMPDIR=directory),
                text=True, capture_output=True, check=False,
            )
            self.assertEqual(result.returncode, 1,
                             result.stdout + result.stderr)
            self.assertIn("ArkLib.lean is out of date", result.stdout)


if __name__ == "__main__":
    unittest.main()
