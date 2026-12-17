"""verify-export must compare and hash the exported bytes, not decoded text.

The onboarding files were compared as UTF-8 strings, so a canonical
``MISSION.md`` and an exported ``mission.md`` carrying different invalid
UTF-8 bytes both decoded to the same replacement character and compared
equal, and the deployment manifest hashed the re-encoded decoded string
instead of the bytes production serves, so the live readback could never
match a page containing such a byte.
"""

import hashlib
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
     b"mission-version: 1\n"),
    ("docs/contributing/agent-workflows/claude/proximity-prize/SKILL.md",
     "skill.md", b"bootstrap-version: 1\n"),
    ("docs/contributing/agent-workflows/codex/AGENTS.md", "codex.md",
     b"bootstrap-version: 1\n"),
]


class VerifyExportBytesTests(unittest.TestCase):
    def run_export(self, root, index_bytes, mission_source, mission_out):
        site = root / "website/deltastar-paper"
        (site / "scripts").mkdir(parents=True)
        shutil.copyfile(SCRIPT, site / "scripts/verify-export.mjs")
        out = site / "out"
        (out / "_next").mkdir(parents=True)
        (out / "_next/app.js").write_text("x", encoding="utf-8")
        (out / "index.html").write_bytes(index_bytes)
        for source, name, text in ONBOARDING:
            path = root / source
            path.parent.mkdir(parents=True, exist_ok=True)
            if name == "mission.md":
                path.write_bytes(mission_source)
                (out / name).write_bytes(mission_out)
            else:
                path.write_bytes(text)
                (out / name).write_bytes(text)
        (site / "data").mkdir()
        (site / "data/research.json").write_text(json.dumps(
            {"sourceCommit": "a" * 40,
             "records": [{"radius": "0.12345"}]}), encoding="utf-8")
        result = subprocess.run(
            ["node", str(site / "scripts/verify-export.mjs")],
            capture_output=True, text=True)
        return result, out

    def index(self, extra=b""):
        return (b'<link rel="canonical" '
                b'href="https://proximityprize.pages.dev">'
                b"<h1>prize conjecture remains open</h1><p>0.12345</p>"
                + extra
                + b'<script src="/_next/app.js"></script>')

    def test_different_invalid_bytes_are_not_equal_onboarding(self):
        with tempfile.TemporaryDirectory() as directory:
            result, _ = self.run_export(
                Path(directory), self.index(),
                b"mission-version: 1 \xff\n",
                b"mission-version: 1 \xfe\n")
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("Stale onboarding file: mission.md",
                          result.stderr)

    def test_manifest_hashes_the_exported_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            index = self.index(b"<p>caf\xff</p>")
            result, out = self.run_export(
                Path(directory), index,
                b"mission-version: 1\n", b"mission-version: 1\n")
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            manifest = json.loads(
                (out / "deployment.json").read_text(encoding="utf-8"))
            self.assertEqual(manifest["files"]["index.html"],
                             hashlib.sha256(index).hexdigest())


if __name__ == "__main__":
    unittest.main()
