"""Non-object verdict JSON must fail safe, not kill the triage step.

`jq -e .` accepts arrays and strings, and the following
`jq -r '.verdict // empty'` then errors ("Cannot index array"), which under
the runner's `bash -eo pipefail` kills the parse step before any label or
fallback verdict is produced. The same shape in the research verdict kills
the post-review step. Both steps must treat non-object JSON as invalid and
fall back (needs_research / manual_review).
"""

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = ROOT / ".github" / "workflows" / "claude-pr-triage.yml"


def extract_block(start: str, end: str) -> str:
    lines = WORKFLOW.read_text().splitlines()
    begin = next(i for i, line in enumerate(lines) if start in line)
    finish = next(i for i, line in enumerate(lines) if end in line and i > begin)
    block = lines[begin : finish + 1]
    indent = min(len(line) - len(line.lstrip()) for line in block if line.strip())
    return "\n".join(line[indent:] for line in block) + "\n"


@unittest.skipUnless(shutil.which("jq"), "jq is required")
class VerdictObjectTest(unittest.TestCase):
    def run_block(self, script: str, files: dict[str, str]) -> subprocess.CompletedProcess:
        with tempfile.TemporaryDirectory() as tmp:
            workdir = Path(tmp)
            for name, content in files.items():
                (workdir / name).write_text(content)
            env = dict(os.environ)
            env["WORKDIR"] = str(workdir)
            env["GITHUB_OUTPUT"] = str(workdir / "github_output")
            return subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )

    def test_triage_verdict_fails_safe_on_non_objects(self) -> None:
        script = extract_block('VERDICT="needs_research"', "Triage verdict:")
        for payload in ["[]", '"auto_merge"', "123", "null", "not json", ""]:
            result = self.run_block(script, {"verdict.json": payload})
            self.assertEqual(result.returncode, 0, (payload, result.stderr))
            self.assertIn("Triage verdict: needs_research", result.stdout, payload)
        result = self.run_block(script, {})
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Triage verdict: needs_research", result.stdout)
        result = self.run_block(
            script, {"verdict.json": '{"verdict": "auto_merge"}'}
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Triage verdict: auto_merge", result.stdout)

    def test_research_verdict_fails_safe_on_non_objects(self) -> None:
        script = extract_block('FINAL="manual_review"', "failing safe to manual_review")
        script += 'fi\necho "final=$FINAL"\n'
        for payload in ["[]", '"merge"', "123", "null", "not json"]:
            result = self.run_block(script, {"research_verdict.json": payload})
            self.assertEqual(result.returncode, 0, (payload, result.stderr))
            self.assertIn("final=manual_review", result.stdout, payload)
        result = self.run_block(
            script, {"research_verdict.json": '{"verdict": "merge"}'}
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("final=merge", result.stdout)


if __name__ == "__main__":
    unittest.main()
