"""A truncated diff must deterministically block triage auto-merge.

The fetch step caps the diff at 400 KB and the changed-files API returns at
most 3000 files.  The prompts tell the model truncation disqualifies a PR
from auto-merge, but the deterministic gates only checked protected paths:
a model verdict of auto_merge/merge on a giant PR merged it with the tail
of the diff (and possibly protected paths past the files cap) unseen.
The fetch step must publish a `truncated` output and both merge gates must
consult it (and fail closed when the protected-path grep itself errors).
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
import os
import sys

args = sys.argv[1:]
if args[:2] == ["pr", "view"]:
    print('{"author": {"login": "someone"}, "changedFiles": '
          + os.environ.get("STUB_CHANGED_FILES", "1") + '}')
elif args[:1] == ["api"]:
    print("ArkLib/Example.lean")
elif args[:2] == ["pr", "diff"]:
    sys.stdout.write("x" * int(os.environ.get("STUB_DIFF_SIZE", "10")))
    if os.environ.get("STUB_DIFF_ERROR"):
        sys.exit("HTTP 406: PullRequest.diff too_large")
else:
    sys.exit(f"unexpected gh invocation: {args}")
"""


def step_script(name: str) -> str:
    lines = WORKFLOW.read_text(encoding="utf-8").splitlines()
    start = next(i for i, line in enumerate(lines) if name in line)
    run = next(i for i in range(start, len(lines)) if lines[i].strip() == "run: |")
    script = []
    for line in lines[run + 1:]:
        if line.strip() and not line.startswith("          "):
            break
        script.append(line[10:] if line.startswith("          ") else line)
    return "\n".join(script) + "\n"


def run_fetch(diff_size: int, changed_files: int, *, fail_diff: bool = False) -> str:
    with tempfile.TemporaryDirectory(prefix="triage-trunc-") as tmp:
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
            STUB_DIFF_ERROR="406" if fail_diff else "",
            STUB_DIFF_SIZE=str(diff_size),
            STUB_CHANGED_FILES=str(changed_files),
        )
        result = subprocess.run(
            ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c",
             step_script("Fetch PR data")],
            capture_output=True, text=True, env=env, timeout=60,
        )
        assert result.returncode == 0, result.stderr
        if fail_diff:
            assert "HTTP 406" in result.stderr
            assert not (tmp_path / "pr-triage/diff.patch").read_bytes()
        return (tmp_path / "github-output").read_text(encoding="utf-8")


class TruncationGateTest(unittest.TestCase):
    def test_small_pr_is_not_truncated(self):
        self.assertIn("truncated=false", run_fetch(10, 1))

    def test_diff_over_cap_is_truncated(self):
        self.assertIn("truncated=true", run_fetch(400_001, 1))

    def test_changed_files_over_api_cap_is_truncated(self):
        self.assertIn("truncated=true", run_fetch(10, 3001))

    def test_failed_diff_discards_partial_data(self):
        self.assertIn("truncated=true", run_fetch(10, 301, fail_diff=True))

    def test_empty_diff_is_unreviewable(self):
        self.assertIn("truncated=true", run_fetch(0, 1))

    def test_exact_byte_cap_remains_reviewable(self):
        self.assertIn("truncated=false", run_fetch(400_000, 1))

    def test_incomplete_input_only_requests_human_review(self):
        # Skipping the verdict parser also disables the fallback to research
        # and every downstream verdict-dependent action.
        steps = WORKFLOW.read_text(encoding="utf-8").split("      - name: ")
        manual = next(i for i, step in enumerate(steps)
                      if step.startswith("Require manual review"))
        self.assertIn("if: steps.fetch.outputs.truncated != 'false'", steps[manual])
        self.assertEqual(step_script("Require manual review").strip(),
                         'gh pr edit "$PR_NUMBER" --repo "$REPO" --add-label needs-human-review')
        for step in steps[manual + 1:manual + 3]:
            self.assertIn("if: steps.fetch.outputs.truncated == 'false'", step)
        self.assertIn("id: claude_triage", steps[manual + 1])
        self.assertIn("id: verdict", steps[manual + 2])
        for step in steps[manual + 3:]:
            self.assertIn("if: steps.verdict.outputs.verdict == '", step)

    def test_both_merge_gates_consult_truncation(self):
        text = WORKFLOW.read_text(encoding="utf-8")
        # auto_merge path gate + research-verdict merge gate.
        self.assertGreaterEqual(text.count("steps.fetch.outputs.truncated"), 2)


if __name__ == "__main__":
    unittest.main()
