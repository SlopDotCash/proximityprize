"""The retention audit must not write its inventory over a tracked file.

The output guards refused evidence paths, `.lean` targets and linked
files, but a plain tracked file such as `README.md` (or a script, or
a tracked JSON manifest) passed them all and was replaced by the
inventory JSON. Untracked in-repo and out-of-repo outputs stay
allowed.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import audit_probe_retention


class TrackedOutputTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        (self.root / "README.md").write_text("original\n", encoding="utf-8")
        (self.root / "scripts").mkdir()
        (self.root / "scripts" / "tool.py").write_text("x = 1\n", encoding="utf-8")
        (self.root / "a1.json").write_text("{}\n", encoding="utf-8")
        (self.root / ":foo.json").write_text("{}\n", encoding="utf-8")
        subprocess.run(["git", "add", "-A"], cwd=self.root, check=True)

    def run_main(self, output):
        argv = ["audit_probe_retention.py", "--output", str(output)]
        with mock.patch.object(sys, "argv", argv), mock.patch.object(
                audit_probe_retention, "REPO_ROOT", self.root), \
                mock.patch.object(audit_probe_retention, "inventory",
                                  return_value={"records": []}):
            audit_probe_retention.main()

    def test_tracked_files_are_refused(self):
        for relative in ("README.md", "scripts/tool.py", ":foo.json"):
            with self.subTest(relative=relative):
                target = self.root / relative
                before = target.read_bytes()
                with self.assertRaises(SystemExit) as caught:
                    self.run_main(target)
                self.assertIn("tracked file", str(caught.exception))
                self.assertEqual(target.read_bytes(), before)

    def test_untracked_output_still_written(self):
        output = self.root / "inventory.json"
        self.run_main(output)
        self.assertIn('"records": []', output.read_text(encoding="utf-8"))

    def test_glob_characters_match_literally(self):
        # A tracked `a1.json` must not make an untracked `a[1].json` look
        # tracked through pathspec globbing.
        output = self.root / "a[1].json"
        self.run_main(output)
        self.assertIn('"records": []', output.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
