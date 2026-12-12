"""verify-export must not count attributes quoted in comments or scripts.

The id/href/src scans ran over the raw HTML, so a comment quoting sample
markup (a broken ``href="#gone"``, a second ``id="top"``) or a script
string naming a ``/_next/`` asset failed verification of a good export,
even though no such attribute exists in the document. The real
``<script src="/_next/...">`` opening tag must still count as an asset.
"""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


SCRIPT = (Path(__file__).resolve().parents[2]
          / "website/deltastar-paper/scripts/verify-export.mjs")
ONBOARDING = [
    ("docs/contributing/agent-workflows/MISSION.md", "mission.md",
     "mission-version: 1\n"),
    ("docs/contributing/agent-workflows/claude/proximity-prize/SKILL.md",
     "skill.md", "bootstrap-version: 1\n"),
    ("docs/contributing/agent-workflows/codex/AGENTS.md", "codex.md",
     "bootstrap-version: 1\n"),
]


class VerifyExportCommentAttrsTests(unittest.TestCase):
    def test_quoted_attributes_do_not_fail_a_good_export(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            site = root / "website/deltastar-paper"
            (site / "scripts").mkdir(parents=True)
            shutil.copyfile(SCRIPT, site / "scripts/verify-export.mjs")
            out = site / "out"
            (out / "_next").mkdir(parents=True)
            (out / "_next/app.js").write_text("x", encoding="utf-8")
            (out / "index.html").write_text(
                '<link rel="canonical" '
                'href="https://proximityprize.pages.dev">'
                '<h1 id="top">prize conjecture remains open</h1>'
                '<a href="#top">top</a><p>0.12345</p>'
                '<!-- sample: <h2 id="top">x</h2>'
                '<a href="#gone">old</a> -->'
                '<script>const sample = '
                '\'<img src="/_next/fake.js">\';</script>'
                '<style>/* href="#alsogone" */</style>'
                '<script>const sample2 = \'</style><a href="#fake">\';</script>'
                '<div title=\'href="#inside-title"\'>href="#inside-text"</div>'
                '<textarea><a href="#quoted">quoted</a></textarea>'
                '<script src="/_next/app.js"></script>',
                encoding="utf-8")
            for source, name, text in ONBOARDING:
                path = root / source
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
                (out / name).write_text(text, encoding="utf-8")
            (site / "data").mkdir()
            (site / "data/research.json").write_text(json.dumps(
                {"sourceCommit": "a" * 40,
                 "records": [{"radius": "0.12345"}]}), encoding="utf-8")
            result = subprocess.run(
                ["node", str(site / "scripts/verify-export.mjs")],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("1 assets", result.stdout)
            page = out / "index.html"
            page.write_text(
                page.read_text() + '<script>const start = "<!--";</script>'
                '<a href="#absent">bad</a><!-- end -->',
                encoding="utf-8")
            bad = subprocess.run(
                ["node", str(site / "scripts/verify-export.mjs")],
                capture_output=True, text=True)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("Broken anchor absent", bad.stderr)


if __name__ == "__main__":
    unittest.main()
