"""The sorry-tracker workflow must survive a zero/unreachable before-SHA.

``github.event.before`` is the all-zero SHA when a branch is created and
names a commit the checkout may not contain after a force-push; the old
``git diff ${{ github.event.before }} ${{ github.event.after }}`` then died
with ``fatal: bad object`` and the tracker never ran.  The workflow's diff
step is extracted and run in a scratch repository for a normal before, the
zero SHA, and an unreachable SHA.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import textwrap
import unittest

REPO = Path(__file__).resolve().parents[2]
BASH = shutil.which("bash")
GIT = shutil.which("git")
ZERO = "0" * 40


def diff_step_script():
    lines = (REPO / ".github/workflows/sorry-tracker.yml").read_text(
        encoding="utf-8").splitlines()
    start = next(i for i, line in enumerate(lines)
                 if line.strip() == "- name: Generate diff of changes")
    run = next(i for i in range(start, len(lines))
               if lines[i].strip() == "run: |")
    block = []
    for line in lines[run + 1:]:
        if line.strip() and not line.startswith("          "):
            break
        block.append(line)
    return textwrap.dedent("\n".join(block))


@unittest.skipIf(BASH is None or GIT is None, "bash and git are required")
class SorryTrackerWorkflowDiff(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t",
               "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t"}
        self.env = env
        subprocess.run([GIT, "init", "-q", "."], cwd=self.root, check=True, env=env)
        (self.root / "A.lean").write_text("theorem a : True := trivial\n")
        subprocess.run([GIT, "add", "."], cwd=self.root, check=True, env=env)
        subprocess.run([GIT, "commit", "-qm", "one"], cwd=self.root, check=True, env=env)
        self.first = subprocess.run(
            [GIT, "rev-parse", "HEAD"], cwd=self.root, check=True, env=env,
            capture_output=True, text=True).stdout.strip()
        (self.root / "A.lean").write_text("theorem a : False := by sorry\n")
        subprocess.run([GIT, "commit", "-qam", "two"], cwd=self.root, check=True, env=env)
        self.second = subprocess.run(
            [GIT, "rev-parse", "HEAD"], cwd=self.root, check=True, env=env,
            capture_output=True, text=True).stdout.strip()

    def run_diff_step(self, before):
        result = subprocess.run(
            [BASH, "-e", "-c", diff_step_script()], cwd=self.root,
            env={**self.env, "BEFORE": before, "AFTER": self.second},
            capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return (self.root / "sorry-diff.txt").read_text(encoding="utf-8")

    def test_normal_before_diffs_the_push(self):
        diff = self.run_diff_step(self.first)
        self.assertIn("+theorem a : False := by sorry", diff)

    def test_zero_before_diffs_against_empty_tree(self):
        diff = self.run_diff_step(ZERO)
        self.assertIn("+theorem a : False := by sorry", diff)

    def test_unreachable_before_diffs_against_empty_tree(self):
        diff = self.run_diff_step("1" * 40)
        self.assertIn("+theorem a : False := by sorry", diff)


if __name__ == "__main__":
    unittest.main()
