"""validate.sh must build an axiom-audit module whose name contains a space.

``axiom_audit.py --print-modules`` prints one module per line, and a module
under a spaced directory is quoted (``ArkLib.«Foo Bar».Baz``). validate.sh
piped that list through ``xargs``, which splits on any whitespace, so Lake
was asked to build the two nonexistent targets ``ArkLib.«Foo`` and
``Bar».Baz`` instead of the one real module.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class ValidateSpacedAuditModule(unittest.TestCase):
    def run_validate(self, audit_modules):
        with tempfile.TemporaryDirectory(prefix="validate-sh-test-") as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            scripts = root / "scripts"
            scripts.mkdir()
            shutil.copy2(Path(__file__).resolve().parents[1] / "validate.sh",
                         scripts / "validate.sh")
            (scripts / "check-layout.py").write_text("")
            (scripts / "check-kernel-bypass.py").write_text("")
            clients = root / "ArkLib" / "Tests"
            clients.mkdir(parents=True)
            (clients / "Example.lean").write_text("def main : IO Unit := pure ()\n")
            (clients / "Skip.lean").write_text("def mainCandidates : Nat := 0\n")
            subprocess.run(["git", "add", "ArkLib/Tests"], cwd=root, check=True)
            for name in ("check-imports.sh", "test-retiredsweep.sh", "test-universe-rule.sh",
                         "test-lint-plugin.sh", "test-build-timing-report.sh"):
                stub = scripts / name
                stub.write_text("#!/usr/bin/env bash\nexit 0\n")
                stub.chmod(0o755)
            lake = scripts / "lake-locked.sh"
            # Bracket each argument so a split module name is visible.
            lake.write_text(
                '#!/usr/bin/env bash\n'
                '{ printf "CALL"; for arg in "$@"; do printf " <%s>" "$arg"; '
                'done; printf "\\n"; } >> "$LAKE_LOG"\n')
            lake.chmod(0o755)
            bindir = root / "bin"
            bindir.mkdir()
            shutil.copy2(lake, bindir / "lake")
            uv = bindir / "uv"
            uv.write_text(
                "#!/usr/bin/env bash\n"
                'for arg in "$@"; do\n'
                '  if [[ "$arg" == "--print-modules" && -n "${AUDIT_MODULES:-}" ]]; then\n'
                '    printf "%s\\n" "$AUDIT_MODULES"\n'
                "  fi\n"
                "done\n"
                "exit 0\n")
            uv.chmod(0o755)
            env = {
                **os.environ,
                "PATH": str(bindir) + os.pathsep + os.environ["PATH"],
                "TMPDIR": str(root),
                "LAKE_LOG": str(root / "lake.log"),
                "AUDIT_MODULES": audit_modules,
            }
            env.pop("GITHUB_ACTIONS", None)
            result = subprocess.run(
                ["bash", "scripts/validate.sh"], cwd=root, env=env,
                capture_output=True, text=True, check=False)
            log = (root / "lake.log").read_text(encoding="utf-8").splitlines()
            return result, log

    def test_spaced_module_is_one_build_target(self):
        result, log = self.run_validate("ArkLib.«Foo Bar».Baz\nArkLib.Bar")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("CALL <build> <ArkLib.«Foo Bar».Baz> <ArkLib.Bar>", log)


if __name__ == "__main__":
    unittest.main()
