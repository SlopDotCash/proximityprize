"""The triage workflow's diff cap must survive a diff larger than the cap.

GitHub Actions runs ``run:`` steps under ``bash -eo pipefail``.  Piping
``gh pr diff`` into ``head -c 400000`` therefore kills the fetch step with
SIGPIPE (exit 141) as soon as a PR diff exceeds the cap -- exactly the giant
PRs the cap exists for -- and no triage verdict is ever produced.  This test
extracts the fetch step from the workflow and runs it, under the same shell
flags, against a stub ``gh`` whose diff is larger than the cap.
"""

import os
from pathlib import Path
import stat
import subprocess
import tempfile
import unittest

WORKFLOW = (
    Path(__file__).resolve().parents[2]
    / ".github" / "workflows" / "claude-pr-triage.yml"
)

STUB_GH = """#!/usr/bin/env python3
import sys

args = sys.argv[1:]
if args[:2] == ["pr", "view"]:
    print('{"author": {"login": "someone"}}')
elif args[:1] == ["api"]:
    print("ArkLib/Example.lean")
elif args[:2] == ["pr", "diff"]:
    sys.stdout.write("x" * 1_000_000)
else:
    sys.exit(f"unexpected gh invocation: {args}")
"""


def fetch_step_script() -> str:
    lines = WORKFLOW.read_text(encoding="utf-8").splitlines()
    start = next(i for i, line in enumerate(lines) if "Fetch PR data" in line)
    run = next(i for i in range(start, len(lines)) if lines[i].strip() == "run: |")
    script = []
    for line in lines[run + 1:]:
        if line.strip() and not line.startswith("          "):
            break
        script.append(line[10:] if line.startswith("          ") else line)
    return "\n".join(script) + "\n"


class ClaudePrTriageDiffCap(unittest.TestCase):
    def test_fetch_step_survives_diff_larger_than_cap(self):
        with tempfile.TemporaryDirectory(prefix="triage-diff-cap-") as tmp:
            tmp_path = Path(tmp)
            stub = tmp_path / "gh"
            stub.write_text(STUB_GH, encoding="utf-8")
            stub.chmod(stub.stat().st_mode | stat.S_IEXEC)
            workdir = tmp_path / "pr-triage"
            env = dict(
                os.environ,
                PATH=f"{tmp_path}:{os.environ['PATH']}",
                WORKDIR=str(workdir),
                PR_NUMBER="1",
                REPO="SlopDotCash/proximityprize",
                GITHUB_ENV=str(tmp_path / "github-env"),
            )
            result = subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c",
                 fetch_step_script()],
                capture_output=True, text=True, env=env, timeout=60,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual((workdir / "diff.patch").stat().st_size, 400000)
            self.assertIn("AUTHOR=someone",
                          (tmp_path / "github-env").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
