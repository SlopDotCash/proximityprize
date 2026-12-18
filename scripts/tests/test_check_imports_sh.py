"""check-imports.sh must restore the tree it borrowed without side effects.

The script regenerates five umbrella files, compares them with a backup,
and restores the originals from an EXIT trap. Restoring must preserve the
original mtimes (an unconditional plain ``cp`` bumps all five on every run,
even a clean one, retriggering downstream rebuilds), and it must not
silently clobber an edit that lands while a generator is running (on a
file that generator does not rewrite) or after generation but before the
trap runs.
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
        (scripts / "update-research-lib.py").write_text(
            "import os\n"
            "if os.environ.get('RESEARCH_MODE') == 'delete-concurrent':\n"
            "    os.remove('lakefile.toml')\n"
            "elif os.environ.get('RESEARCH_MODE') == 'concurrent':\n"
            "    # An edit landing while this generator runs, on a file it\n"
            "    # does not rewrite (the research generator writes only\n"
            "    # ArkLib/Research/ProximityGap/All.lean).\n"
            "    with open('lakefile.toml', 'a', encoding='utf-8') as fh:\n"
            "        fh.write('concurrent edit\\n')\n"
        )
        update = scripts / "update-lib.sh"
        update.write_text(
            "#!/usr/bin/env bash\n"
            "set -euo pipefail\n"
            'case "${UPDATE_MODE:-identical}" in\n'
            "  identical) cat ArkLib.lean > ArkLib.lean.tmp"
            " && mv ArkLib.lean.tmp ArkLib.lean ;;\n"
            "  changed) echo 'import ArkLib.Generated' > ArkLib.lean ;;\n"
            "  failing) echo 'partial generation' > ArkLib.lean; exit 3 ;;\n"
            "  concurrent-delete) rm ArkLib/Research/ProximityGap/All.lean ;;\n"
            "  failing-concurrent) printf 'concurrent edit\\n'"
            " >> ArkLib/Research/ProximityGap/All.lean;"
            " echo 'partial generation' > ArkLib.lean; exit 3 ;;\n"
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

    def test_concurrent_edit_during_generation_is_not_clobbered(self):
        # The edit lands while the research generator runs, on
        # lakefile.toml, which that generator does not rewrite. It must
        # not be captured into the generated snapshot and then restored
        # over.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_repo(root)
            result = self.run_check(root, extra_env={
                "RESEARCH_MODE": "concurrent",
            })
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn("concurrent edit",
                          (root / "lakefile.toml").read_text(encoding="utf-8"))
            self.assertIn("lakefile.toml changed during check-imports",
                          result.stderr)
            ark = root / "ArkLib.lean"
            self.assertEqual(ark.read_text(encoding="utf-8"), FILES["ArkLib.lean"])
            self.assertEqual(int(ark.stat().st_mtime), OLD_MTIME)

    def test_concurrent_edit_during_failing_generation_is_not_clobbered(self):
        # update-lib.sh fails after an edit lands on the research
        # umbrella, which update-lib.sh does not rewrite: the trap must
        # restore its own partial output but leave the edit.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_repo(root)
            result = self.run_check(root, mode="failing-concurrent")
            self.assertEqual(result.returncode, 3, result.stdout + result.stderr)
            research = root / "ArkLib/Research/ProximityGap/All.lean"
            self.assertIn("concurrent edit",
                          research.read_text(encoding="utf-8"))
            self.assertIn("changed during check-imports", result.stderr)
            ark = root / "ArkLib.lean"
            self.assertEqual(ark.read_text(encoding="utf-8"), FILES["ArkLib.lean"])
            self.assertEqual(int(ark.stat().st_mtime), OLD_MTIME)

    def test_concurrent_deletion_during_generation_is_preserved(self):
        # update-lib.sh does not rewrite the research umbrella; deleting
        # it while update-lib.sh runs is a concurrent change. The check
        # must not die in snapshot() on the missing file: the remaining
        # generator and comparisons run, the deletion is preserved like
        # a concurrent edit, and it is reported via the warning path.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_repo(root)
            result = self.run_check(root, mode="concurrent-delete")
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertNotIn("cannot stat", result.stderr)
            self.assertIn("Research All.lean is out of date", result.stdout)
            self.assertFalse(
                (root / "ArkLib/Research/ProximityGap/All.lean").exists())
            self.assertIn("changed during check-imports", result.stderr)
            ark = root / "ArkLib.lean"
            self.assertEqual(ark.read_text(encoding="utf-8"), FILES["ArkLib.lean"])
            self.assertEqual(int(ark.stat().st_mtime), OLD_MTIME)

    def test_concurrent_deletion_during_research_is_preserved(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_repo(root)
            result = self.run_check(root, extra_env={
                "RESEARCH_MODE": "delete-concurrent",
            })
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertNotIn("cannot stat", result.stderr)
            self.assertFalse((root / "lakefile.toml").exists())
            self.assertIn("lakefile.toml changed during check-imports",
                          result.stderr)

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

    def test_invoked_from_another_checkout_checks_its_own_tree(self):
        # Invoked by path (or through a symlink) while standing in
        # another git checkout, the script must still check its own
        # tree: resolving the root from the caller's cwd ran the other
        # tree's generators and reported that tree's result.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            repo = root / "repo"
            repo.mkdir()
            self.make_repo(repo)
            other = root / "other"
            subprocess.run(["git", "init", "-q", str(other)], check=True)
            (other / "scripts").mkdir()
            env = dict(os.environ, UPDATE_MODE="identical",
                       TMPDIR=str(root))
            for script in (repo / "scripts" / "check-imports.sh",):
                result = subprocess.run(
                    ["bash", str(script)], cwd=other, env=env,
                    text=True, capture_output=True, check=False)
                self.assertEqual(result.returncode, 0,
                                 result.stdout + result.stderr)
                self.assert_restored(repo)
            link = other / "scripts" / "check-imports.sh"
            link.symlink_to(repo / "scripts" / "check-imports.sh")
            result = subprocess.run(
                ["bash", str(link)], cwd=other, env=env,
                text=True, capture_output=True, check=False)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assert_restored(repo)


if __name__ == "__main__":
    unittest.main()
