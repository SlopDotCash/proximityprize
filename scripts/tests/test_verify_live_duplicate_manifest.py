"""verify-live must refuse duplicate keys in deployment.json.

``JSON.parse`` keeps the last duplicate silently, so a manifest carrying
two ``commit`` values (or two hashes for one file) would verify
production against whichever happened to come last.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


SCRIPT = (Path(__file__).resolve().parents[2]
          / "website/deltastar-paper/scripts/verify-live.mjs")
HASHES = ", ".join(
    f'"{name}": "{"b" * 64}"'
    for name in ("index.html", "mission.md", "skill.md", "codex.md"))


class VerifyLiveDuplicateManifestTests(unittest.TestCase):
    def run_verify(self, manifest_text):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        site = Path(temp.name) / "website/deltastar-paper"
        (site / "scripts").mkdir(parents=True)
        shutil.copyfile(SCRIPT, site / "scripts/verify-live.mjs")
        (site / "out").mkdir()
        (site / "out/deployment.json").write_text(
            manifest_text, encoding="utf-8")
        # A bad origin fails fast if the duplicate is not refused first,
        # so this never reaches the fetch/retry loop either way.
        return subprocess.run(
            ["node", str(site / "scripts/verify-live.mjs"), "not a url"],
            capture_output=True, text=True, timeout=10)

    def test_duplicate_commit_key_is_refused(self):
        result = self.run_verify(
            '{"commit": "%s", "commit": "%s", "files": {%s}}'
            % ("a" * 40, "c" * 40, HASHES))
        self.assertNotEqual(result.returncode, 0,
                            result.stdout + result.stderr)
        self.assertIn("duplicate key", result.stdout + result.stderr)
        self.assertNotIn("Readback", result.stdout)

    def test_duplicate_file_hash_key_is_refused(self):
        result = self.run_verify(
            '{"commit": "%s", "files": {%s, "index.html": "%s"}}'
            % ("a" * 40, HASHES, "d" * 64))
        self.assertNotEqual(result.returncode, 0,
                            result.stdout + result.stderr)
        self.assertIn("duplicate key", result.stdout + result.stderr)
        self.assertNotIn("Readback", result.stdout)


if __name__ == "__main__":
    unittest.main()
