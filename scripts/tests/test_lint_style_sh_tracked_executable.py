"""The executable-bit scan in lint-style.sh reads the tracked mode.

It judged tracked paths by their worktree stat, so a `.lean` file
committed executable but deleted from the worktree (or sparse-checked
out) had no file to stat and passed, while an unstaged `chmod +x` --
which a fresh checkout would not have -- failed. The index mode from
`git ls-files -s` is the bit that actually lands in the repository.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class TrackedExecutableMode(unittest.TestCase):
    def make_repo(self, root, executable=False):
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
        foo = root / "ArkLib" / "Foo.lean"
        foo.write_text("theorem foo : True := trivial\n")
        if executable:
            foo.chmod(0o755)
        git("add", "-A")
        git("commit", "-qm", "init")
        return foo

    def run_lint(self, root):
        return subprocess.run(["bash", "scripts/lint-style.sh"], cwd=root,
                              capture_output=True, text=True, check=False)

    def test_tracked_executable_deleted_from_worktree_still_fails(self):
        with tempfile.TemporaryDirectory(prefix="lint-style-test-") as directory:
            root = Path(directory)
            foo = self.make_repo(root, executable=True)
            foo.unlink()
            result = self.run_lint(root)
            self.assertEqual(result.returncode, 1,
                             result.stdout + result.stderr)
            self.assertIn("executable bit", result.stdout)
            self.assertIn("ArkLib/Foo.lean", result.stdout)

    def test_unstaged_chmod_does_not_fail(self):
        with tempfile.TemporaryDirectory(prefix="lint-style-test-") as directory:
            root = Path(directory)
            foo = self.make_repo(root)
            foo.chmod(0o755)
            result = self.run_lint(root)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
