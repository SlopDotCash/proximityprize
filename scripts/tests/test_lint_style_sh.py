"""Exercise the executable-bit scan in lint-style.sh on a scratch repo.

The scan guards tracked Lean sources, so executable `.lean` files that
git does not track -- dependency checkouts under `.lake/`, untracked
scratch files -- must not fail the lint, while a tracked executable
`.lean` file still must.
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class ExecutableBitScan(unittest.TestCase):
    def make_repo(self, root):
        def git(*args):
            subprocess.run(["git", "-C", str(root), *args], check=True,
                           capture_output=True, text=True)

        git("init", "-q")
        git("config", "user.email", "test@example.com")
        git("config", "user.name", "test")
        scripts = root / "scripts"
        scripts.mkdir()
        shutil.copy2(Path(__file__).resolve().parents[1] / "lint-style.sh",
                     scripts / "lint-style.sh")
        (scripts / "arklib-upstream.json").write_text('{"files": []}\n')
        stub = scripts / "lint-style.py"
        stub.write_text("#!/usr/bin/env python3\nimport sys\nsys.exit(0)\n")
        stub.chmod(0o755)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Foo.lean").write_text(
            "theorem foo : True := trivial\n")
        git("add", "-A")
        git("commit", "-qm", "init")
        return git

    def run_lint(self, root):
        return subprocess.run(["bash", "scripts/lint-style.sh"], cwd=root,
                              capture_output=True, text=True, check=False)

    def test_empty_selection_fails_before_xargs_can_skip_the_linter(self):
        with tempfile.TemporaryDirectory(prefix="lint-style-test-") as directory:
            root = Path(directory)
            self.make_repo(root)
            (root / "scripts/arklib-upstream.json").write_text(
                '{"files":["ArkLib/Foo.lean"]}\n')
            result = self.run_lint(root)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("No classic Lean sources", result.stderr)

    def test_untracked_executable_lean_files_do_not_fail(self):
        with tempfile.TemporaryDirectory(prefix="lint-style-test-") as directory:
            root = Path(directory)
            self.make_repo(root)
            dependency = root / ".lake" / "packages" / "mathlib" / "Mathlib"
            dependency.mkdir(parents=True)
            dep_file = dependency / "Bar.lean"
            dep_file.write_text("theorem bar : True := trivial\n")
            dep_file.chmod(0o755)
            scratch = root / "Scratch.lean"
            scratch.write_text("theorem scratch : True := trivial\n")
            scratch.chmod(0o755)

            result = self.run_lint(root)

            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertNotIn("executable bit", result.stdout)

    def test_run_from_subdirectory_lints_the_repository(self):
        # All paths in lint-style.sh are repository-root relative; run
        # from a subdirectory it used to die touching
        # scripts/style-exceptions.txt under the caller's cwd.
        with tempfile.TemporaryDirectory(prefix="lint-style-test-") as directory:
            root = Path(directory)
            self.make_repo(root)
            subdir = root / "ArkLib"
            result = subprocess.run(
                ["bash", "../scripts/lint-style.sh"], cwd=subdir,
                capture_output=True, text=True, check=False)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertTrue((root / "scripts" / "style-exceptions.txt").exists())
            self.assertFalse((subdir / "scripts").exists())

    def test_tracked_executable_lean_file_still_fails(self):
        with tempfile.TemporaryDirectory(prefix="lint-style-test-") as directory:
            root = Path(directory)
            git = self.make_repo(root)
            tracked = root / "ArkLib" / "Foo.lean"
            tracked.chmod(0o755)
            git("add", "ArkLib/Foo.lean")

            result = self.run_lint(root)

            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn("ArkLib/Foo.lean", result.stdout)
            self.assertNotIn(".lake", result.stdout)


if __name__ == "__main__":
    unittest.main()
