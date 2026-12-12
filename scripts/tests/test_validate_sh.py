"""validate.sh must answer --help / unknown flags without a git checkout."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class ValidateArgsOutsideRepo(unittest.TestCase):
    def run_validate(self, *args):
        with tempfile.TemporaryDirectory(prefix="validate-sh-test-") as directory:
            root = Path(directory)
            script = root / "validate.sh"
            shutil.copy2(Path(__file__).resolve().parents[1] / "validate.sh", script)
            # A bogus GIT_DIR makes any git invocation fail, standing in for
            # running outside a checkout (where `git rev-parse` exits 128).
            env = {**os.environ, "GIT_DIR": str(root / "no-such-git-dir")}
            return subprocess.run(
                ["bash", str(script), *args], capture_output=True, text=True,
                cwd=root, env=env, check=False,
            )

    def test_help_prints_usage_and_exits_zero(self):
        for flag in ("--help", "-h"):
            with self.subTest(flag=flag):
                result = self.run_validate(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("Usage: ./scripts/validate.sh", result.stdout)

    def test_unknown_flag_is_named_and_exits_one(self):
        result = self.run_validate("--bogus")
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("ERROR: Unknown flag: --bogus", result.stderr)
        self.assertIn("Usage: ./scripts/validate.sh", result.stderr)


class ValidateAxiomModuleBuild(unittest.TestCase):
    """An empty --print-modules list must not launch a bare default build.

    GNU xargs runs its command once even on empty input, so piping an
    empty module list into `xargs ./scripts/lake-locked.sh build` started
    a full default-target build in the axiom-audit step.
    """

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
            lake.write_text(
                '#!/usr/bin/env bash\nprintf "%s\\n" "$*" >> "$LAKE_LOG"\n')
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

    def test_empty_module_list_builds_nothing_extra(self):
        result, log = self.run_validate("")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        # The one bare `build` is the project build; the axiom step must
        # not add a second one.
        self.assertEqual(log.count("build"), 1, log)

    def test_module_list_is_built_explicitly(self):
        result, log = self.run_validate("ArkLib.Foo\nArkLib.Bar")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(log.count("build"), 1, log)
        self.assertIn("build ArkLib.Foo ArkLib.Bar", log)
        self.assertEqual([call for call in log if "--run" in call],
                         ["env lean --run ArkLib/Tests/Example.lean"])


if __name__ == "__main__":
    unittest.main()
