"""validate.sh must run interpreter clients whose `main` carries a modifier.

A module-system test file spells its entry point `public def main`;
the client scan only matched a bare `def main` at column zero, so such
a client was silently never run while the wrapper still reported every
check passed.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class ValidatePublicMainClient(unittest.TestCase):
    def test_public_def_main_client_is_run(self):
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
            (clients / "Example.lean").write_text(
                "module\n\npublic def main : IO Unit := pure ()\n")
            (clients / "Skip.lean").write_text("def mainCandidates : Nat := 0\n")
            subprocess.run(["git", "add", "ArkLib/Tests"], cwd=root, check=True)
            for name in ("check-imports.sh", "test-retiredsweep.sh",
                         "test-universe-rule.sh", "test-lint-plugin.sh",
                         "test-build-timing-report.sh"):
                stub = scripts / name
                stub.write_text("#!/usr/bin/env bash\nexit 0\n")
                stub.chmod(0o755)
            lake = scripts / "lake-locked.sh"
            lake.write_text(
                '#!/usr/bin/env bash\nprintf "%s\\n" "$*" >> "$LAKE_LOG"\n')
            lake.chmod(0o755)
            bindir = root / "bin"
            bindir.mkdir()
            shutil.copy2(lake, bindir / "lake")
            uv = bindir / "uv"
            uv.write_text("#!/usr/bin/env bash\nexit 0\n")
            uv.chmod(0o755)
            env = {
                **os.environ,
                "PATH": str(bindir) + os.pathsep + os.environ["PATH"],
                "TMPDIR": str(root),
                "LAKE_LOG": str(root / "lake.log"),
            }
            env.pop("GITHUB_ACTIONS", None)
            result = subprocess.run(
                ["bash", "scripts/validate.sh"], cwd=root, env=env,
                capture_output=True, text=True, check=False)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            log = (root / "lake.log").read_text(encoding="utf-8").splitlines()
            self.assertEqual(
                [call for call in log if "--run" in call],
                ["env lean --run ArkLib/Tests/Example.lean"])


if __name__ == "__main__":
    unittest.main()
