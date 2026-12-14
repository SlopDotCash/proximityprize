import os
from pathlib import Path
import re
import stat
import subprocess
import tempfile
import unittest

WORKFLOW = (
    Path(__file__).resolve().parents[2]
    / ".github" / "workflows" / "claude-pr-triage.yml"
)
HEAD_SHA = "a" * 40

STUB_GH = """#!/usr/bin/env python3
import sys

args = sys.argv[1:]
if args[:2] == ["pr", "view"]:
    print('{"author": {"login": "someone"}, "changedFiles": 1, '
          '"headRefOid": "' + "a" * 40 + '"}')
elif args[:1] == ["api"]:
    print("ArkLib/Example.lean")
elif args[:2] == ["pr", "diff"]:
    sys.stdout.write("x" * 10)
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


class ClaudePrTriageHeadPinTest(unittest.TestCase):
    def test_fetch_records_the_triaged_head(self):
        with tempfile.TemporaryDirectory(prefix="triage-head-pin-") as tmp:
            tmp_path = Path(tmp)
            stub = tmp_path / "gh"
            stub.write_text(STUB_GH, encoding="utf-8")
            stub.chmod(stub.stat().st_mode | stat.S_IEXEC)
            env = dict(
                os.environ,
                PATH=f"{tmp_path}:{os.environ['PATH']}",
                WORKDIR=str(tmp_path / "pr-triage"),
                PR_NUMBER="1",
                REPO="SlopDotCash/proximityprize",
                GITHUB_ENV=str(tmp_path / "github-env"),
                GITHUB_OUTPUT=str(tmp_path / "github-output"),
            )
            result = subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c",
                 fetch_step_script()],
                capture_output=True, text=True, env=env, timeout=60,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(f"HEAD_SHA={HEAD_SHA}",
                          (tmp_path / "github-env").read_text(encoding="utf-8"))
            self.assertIn("truncated=false",
                          (tmp_path / "github-output").read_text(encoding="utf-8"))

    def test_every_merge_is_pinned_to_the_triaged_head(self):
        text = WORKFLOW.read_text(encoding="utf-8")
        self.assertIn("headRefName,headRefOid,isDraft", text)
        merges = re.findall(
            r"gh pr merge [^\n]*(?:\n\s+--match-head-commit[^\n]*)?", text)
        self.assertEqual(len(merges), 4)
        for merge in merges:
            self.assertIn('--match-head-commit "$HEAD_SHA"', merge)


if __name__ == "__main__":
    unittest.main()
