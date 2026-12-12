"""verify-export must not write a deployment manifest without a commit.

With ``sourceCommit`` missing from research.json the export verified
successfully and wrote ``out/deployment.json`` with no ``commit`` key at
all -- a manifest the live readback then rejects, after the deploy the
export check was supposed to gate.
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


class VerifyExportSourceCommitTests(unittest.TestCase):
    def run_verify(self, research):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        site = root / "website/deltastar-paper"
        (site / "scripts").mkdir(parents=True)
        shutil.copyfile(SCRIPT, site / "scripts/verify-export.mjs")
        out = site / "out"
        (out / "_next").mkdir(parents=True)
        (out / "_next/app.js").write_text("x", encoding="utf-8")
        (out / "index.html").write_text(
            '<link rel="canonical" href="https://proximityprize.pages.dev">'
            "<p>prize conjecture remains open</p><p>0.12345</p>"
            '<script src="/_next/app.js"></script>',
            encoding="utf-8")
        for source, name, text in ONBOARDING:
            path = root / source
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
            (out / name).write_text(text, encoding="utf-8")
        (site / "data").mkdir()
        (site / "data/research.json").write_text(
            json.dumps(research), encoding="utf-8")
        result = subprocess.run(
            ["node", str(site / "scripts/verify-export.mjs")],
            capture_output=True, text=True)
        result.manifest = out / "deployment.json"
        return result

    def test_missing_source_commit_fails_without_manifest(self):
        for research in (
                {"records": [{"radius": "0.12345"}]},
                {"sourceCommit": "   ", "records": [{"radius": "0.12345"}]},
                {"sourceCommit": "", "records": [{"radius": "0.12345"}]},
                {"sourceCommit": 7, "records": [{"radius": "0.12345"}]}):
            with self.subTest(research=research):
                result = self.run_verify(research)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertIn("sourceCommit", result.stdout + result.stderr)
                self.assertFalse(result.manifest.exists())

    def test_present_source_commit_still_verifies(self):
        result = self.run_verify(
            {"sourceCommit": "a" * 40, "records": [{"radius": "0.12345"}]})
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        manifest = json.loads(result.manifest.read_text(encoding="utf-8"))
        self.assertEqual(manifest["commit"], "a" * 40)


if __name__ == "__main__":
    unittest.main()
