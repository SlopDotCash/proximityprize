"""A tracked source missing from the worktree must fail the audit.

The audit skipped non-files silently, so deleting a tracked module
(pending deletion, broken symlink) shrank the inventory and could hide
duplicate public names, with the audit still reporting success.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from audit_public_declarations import audit


class MissingTrackedSourceTests(unittest.TestCase):
    def test_missing_tracked_source_is_a_parse_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "A.lean").write_text(
                "def foo := 1\ndef foo := 2\n", encoding="utf-8")
            (root / "ArkLib" / "B.lean").write_text(
                "def bar := 1\n", encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            (root / "ArkLib" / "A.lean").unlink()
            report = audit(root)
            self.assertEqual(report["parse_failure_count"], 1)
            self.assertEqual(report["parse_failures"][0]["path"],
                             "ArkLib/A.lean")
            self.assertEqual(report["source_files"], 1)


if __name__ == "__main__":
    unittest.main()
