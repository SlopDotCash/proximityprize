"""check-imports.sh must restore the tree it borrowed without side effects.

The script regenerates five umbrella files, compares them with a backup,
and restores the originals from an EXIT trap. Restoring must preserve the
original mtimes (an unconditional plain ``cp`` bumps all five on every run,
even a clean one, retriggering downstream rebuilds), and it must not
silently clobber an edit that lands after generation but before the trap
runs.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "check-imports.sh"
OLD_MTIME = 1_000_000_000
FILES = {
    "ArkLib.lean": "import ArkLib.Basic\n",
    "lakefile.toml": "[package]\nname = \"ArkLib\"\n",
    "ArkLib/Extensions.lean": "import ArkLib.Extensions.Basic\n",
    "ArkLib/Downstream.lean": "import ArkLib.Downstream.Basic\n",
    "ArkLib/Research/ProximityGap/All.lean": "import ArkLib.Research.All\n",
}


class CheckImportsRestore(unittest.TestCase):
    def make_repo(self, root):
        subprocess.run(["git", "init", "-q", str(root)], check=True)
        scripts = root / "scripts"
        (scripts / "integration").mkdir(parents=True)
        shutil.copy2(SCRIPT, scripts / "check-imports.sh")
        (scripts / "integration" / "check_consolidation.py").write_text("")
        (scripts / "check-research-boundary.py").write_text("")
        (scripts / "update-research-lib.py").write_text("")
        update = scripts / "update-lib.sh"
        update.write_text(
            "#!/usr/bin/env bash\n"
            "set -euo pipefail\n"
            'case "${UPDATE_MODE:-identical}" in\n'
            "  identical) cat ArkLib.lean > ArkLib.lean.tmp"
            " && mv ArkLib.lean.tmp ArkLib.lean ;;\n"
            "  changed) echo 'import ArkLib.Generated' > ArkLib.lean ;;\n"
            "  failing) echo 'partial generation' > ArkLib.lean; exit 3 ;;\n"
            "esac\n"
        )
        update.chmod(0o755)
        for name, content in FILES.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
            os.utime(path, (OLD_MTIME, OLD_MTIME))

    def run_check(self, root, mode="identical", extra_env=None):
        env = dict(os.environ, UPDATE_MODE=mode, TMPDIR=str(root))
        if extra_env:
            env.update(extra_env)
        return subprocess.run(
            ["bash", str(root / "scripts" / "check-imports.sh")],
            cwd=root, env=env, text=True, capture_output=True, check=False,
        )

    def assert_restored(self, root):
        for name, content in FILES.items():
            path = root / name
            self.assertEqual(path.read_text(encoding="utf-8"), content, name)
            self.assertEqual(int(path.stat().st_mtime), OLD_MTIME, name)

    def test_clean_run_preserves_contents_and_mtimes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_repo(root)
            result = self.run_check(root)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assert_restored(root)

    def test_stale_umbrella_is_reported_and_original_restored(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_repo(root)
            result = self.run_check(root, mode="changed")
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn("ArkLib.lean is out of date", result.stdout)
            self.assert_restored(root)

    def test_generator_failure_restores_originals(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_repo(root)
            result = self.run_check(root, mode="failing")
            self.assertEqual(result.returncode, 3, result.stdout + result.stderr)
            self.assert_restored(root)

    def test_concurrent_edit_after_generation_is_not_clobbered(self):
        # A cmp shim lands an edit on the first comparison -- after the
        # generators have run, before the EXIT-trap restore -- simulating
        # a concurrent editor in that window.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_repo(root)
            bindir = root / "bin"
            bindir.mkdir()
            shim = bindir / "cmp"
            shim.write_text(
                "#!/bin/sh\n"
                'if [ ! -e "$CONCURRENT_FLAG" ]; then\n'
                '  : > "$CONCURRENT_FLAG"\n'
                "  printf 'concurrent edit\\n' >> \"$CONCURRENT_FILE\"\n"
                "fi\n"
                f'exec {shutil.which("cmp")} "$@"\n'
            )
            shim.chmod(0o755)
            result = self.run_check(root, extra_env={
                "PATH": str(bindir) + os.pathsep + os.environ["PATH"],
                "CONCURRENT_FLAG": str(root / "edited"),
                "CONCURRENT_FILE": str(root / "ArkLib.lean"),
            })
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn("concurrent edit",
                          (root / "ArkLib.lean").read_text(encoding="utf-8"))
            self.assertIn("changed during check-imports", result.stderr)


if __name__ == "__main__":
    unittest.main()
