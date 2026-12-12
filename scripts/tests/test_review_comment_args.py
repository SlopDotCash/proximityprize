"""The /review comment parser must keep text written on the header line.

`Internal: docs/kb/papers/X.md`, `External: https://...`, `Comments: ...`
and `/review <instructions>` are the natural one-line spellings, but the
awk extractor matched the header and `next`ed, silently dropping everything
after the colon (and everything after `/review`), so the review ran with
no manual spec refs and no additional comments.
"""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

WORKFLOW = (
    Path(__file__).resolve().parents[2] / ".github" / "workflows" / "review.yml"
)


def extract_step_script() -> str:
    lines = WORKFLOW.read_text(encoding="utf-8").splitlines()
    start = next(i for i, line in enumerate(lines)
                 if "Extract arguments from comment" in line)
    run = next(i for i in range(start, len(lines)) if lines[i].strip() == "run: |")
    script = []
    for line in lines[run + 1:]:
        if line.strip() and not line.startswith("          "):
            break
        script.append(line[10:] if line.startswith("          ") else line)
    return "\n".join(script) + "\n"


def parse_comment(body: str) -> dict:
    with tempfile.TemporaryDirectory(prefix="review-args-") as tmp:
        output = Path(tmp) / "github-output"
        env = dict(os.environ, COMMENT_BODY=body, GITHUB_OUTPUT=str(output))
        result = subprocess.run(
            ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c",
             extract_step_script()],
            capture_output=True, text=True, env=env, timeout=30,
        )
        assert result.returncode == 0, result.stderr
        text = output.read_text(encoding="utf-8")
    parsed = {}
    lines = text.splitlines()
    for i, line in enumerate(lines):
        if line.startswith("manual_spec_refs="):
            parsed["spec"] = line.split("=", 1)[1]
        elif line.startswith("additional_comments<<"):
            delim = line.split("<<", 1)[1]
            body_lines = []
            for rest in lines[i + 1:]:
                if rest == delim:
                    break
                body_lines.append(rest)
            parsed["comments"] = "\n".join(body_lines)
    return parsed


class ReviewCommentArgsTest(unittest.TestCase):
    def test_inline_header_content_is_kept(self):
        parsed = parse_comment(
            "/review please focus on the radius\n"
            "Internal: docs/kb/papers/AGGLZ25.md\n"
            "External: https://example.org/paper\n"
            "Comments: check the edge case\n"
        )
        self.assertEqual(parsed["spec"], "docs/kb/papers/AGGLZ25.md")
        self.assertIn("please focus on the radius", parsed["comments"])
        self.assertIn("https://example.org/paper", parsed["comments"])
        self.assertIn("check the edge case", parsed["comments"])

    def test_block_form_still_works(self):
        parsed = parse_comment(
            "/review\n"
            "Internal:\n"
            "- docs/kb/papers/A.md\n"
            "- docs/kb/papers/B.md\n"
            "Comments:\n"
            "first line\n"
            "second line\n"
        )
        self.assertEqual(parsed["spec"],
                         "docs/kb/papers/A.md,docs/kb/papers/B.md")
        self.assertEqual(parsed["comments"], "first line\nsecond line")

    def test_inline_and_block_entries_combine(self):
        parsed = parse_comment(
            "/review\n"
            "Internal: docs/kb/papers/A.md\n"
            "- docs/kb/papers/B.md\n"
        )
        self.assertEqual(parsed["spec"],
                         "docs/kb/papers/A.md,docs/kb/papers/B.md")


if __name__ == "__main__":
    unittest.main()
