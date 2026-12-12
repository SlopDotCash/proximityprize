#!/usr/bin/env python3
"""PR-controlled text in the timing report must not become live Markdown.

The report is posted as a bot PR comment. `md_text` escaped HTML but not
Markdown, so a head-commit subject like `![x](https://tracker/…)` or
`[click](https://evil/…)` rendered as a live image/link in the bot's
comment, and a backtick in the branch name broke out of its code span.
"""
import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
SCRIPT = REPO / "scripts" / "build_timing_report.sh"


@unittest.skipUnless(shutil.which("bash"), "bash is required")
class BuildTimingMarkdownTests(unittest.TestCase):
    def render(self, subject: str, branch: str, *, base_table=None) -> str:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            if base_table is not None:
                (root / "module-times-base.json").write_text(
                    json.dumps(base_table), encoding="utf-8")
            # Shim `uv run ... python` to the system python3.
            uv = root / "uv"
            uv.write_text(
                "#!/bin/sh\n"
                "while [ \"$1\" != python ]; do shift; done\n"
                "shift\nexec python3 \"$@\"\n", encoding="utf-8")
            uv.chmod(0o755)
            env = {**os.environ,
                   "PATH": f"{root}:{os.environ['PATH']}",
                   "GITHUB_REPOSITORY": "owner/repository",
                   "BUILD_TIMING_SOURCE_SUBJECT": subject,
                   "BUILD_TIMING_SOURCE_BRANCH": branch,
                   "BUILD_TIMING_LOG_DIR": tmp}
            result = subprocess.run(
                ["bash", str(SCRIPT), "render", str(root / "results.jsonl")],
                cwd=REPO, env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout

    def test_omitted_cache_commit_renders_as_unknown(self):
        base = {"schema_version": 1, "modules": {}}
        out = self.render("title", "branch", base_table=base)
        self.assertIn("restored the `main` build of `unknown`", out)

    def test_invalid_cache_commit_drops_the_baseline(self):
        base = {"schema_version": 1, "modules": {},
                "commit": "aaaaaaa](https://tracker.example) @someone"}
        out = self.render("title", "branch", base_table=base)
        self.assertIn("Build cache: none restored", out)
        self.assertNotIn("tracker.example", out)
        self.assertNotIn("@someone", out)

    def test_valid_cache_commit_links_to_the_revision(self):
        sha = "a1b2c3d4" * 5
        base = {"schema_version": 1, "modules": {}, "commit": sha}
        out = self.render("title", "branch", base_table=base)
        self.assertIn(f"[`{sha[:7]}`](https://github.com/owner/repository/commit/{sha})", out)

    def test_subject_link_and_image_are_escaped(self):
        out = self.render("![x](https://tracker.example/p.png) "
                          "[click](https://evil.example) @someone",
                          "feature")
        self.assertNotIn("![x](", out)
        self.assertNotIn("[click](", out)
        self.assertNotIn("@someone", out)
        self.assertIn("tracker.example", out)


if __name__ == "__main__":
    unittest.main()
