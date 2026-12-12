#!/usr/bin/env python3
"""The timing-comment upsert must only adopt its own bot's comment.

Any other bot (or a GitHub App) can post a comment containing the marker;
matching on ``user.type === 'Bot'`` alone would select that foreign comment,
try to edit it (which fails), and never create the real timing comment.
"""
import json
import re
import shutil
import subprocess
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
WORKFLOW = REPO / ".github" / "workflows" / "build-timing-report.yml"
MARKER = "<!-- arklib-build-timing-report -->"


def existing_predicate() -> str:
    text = WORKFLOW.read_text(encoding="utf-8")
    match = re.search(
        r"const existing = comments\.find\(comment =>\s*(.*?)\s*\);",
        text, re.DOTALL)
    if not match:
        raise AssertionError("upsert find predicate not found")
    return match.group(1)


@unittest.skipUnless(shutil.which("node"), "node is required")
class TimingCommentUpsertTests(unittest.TestCase):
    def select(self, comments):
        script = (
            f"const marker = {json.dumps(MARKER)};\n"
            f"const comments = {json.dumps(comments)};\n"
            f"const existing = comments.find(comment => {existing_predicate()});\n"
            "console.log(existing ? existing.id : 'none');\n"
        )
        result = subprocess.run(["node", "-e", script],
                                capture_output=True, text=True, check=True)
        return result.stdout.strip()

    def test_foreign_bot_marker_comment_is_not_adopted(self):
        comments = [
            {"id": 1, "user": {"type": "Bot", "login": "some-app[bot]"},
             "body": MARKER + "\nplanted"},
            {"id": 2, "user": {"type": "Bot", "login": "github-actions[bot]"},
             "body": MARKER + "\nreal"},
        ]
        self.assertEqual(self.select(comments), "2")

    def test_no_own_comment_means_create(self):
        comments = [
            {"id": 1, "user": {"type": "Bot", "login": "dependabot[bot]"},
             "body": MARKER},
            {"id": 2, "user": {"type": "User", "login": "github-actions[bot]"},
             "body": MARKER},
        ]
        self.assertEqual(self.select(comments), "none")


if __name__ == "__main__":
    unittest.main()
