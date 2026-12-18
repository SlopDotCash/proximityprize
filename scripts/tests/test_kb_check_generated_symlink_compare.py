"""A symlinked generated KB file is stale, even if its target matches.

``compare_payload``/``compare_text`` read through symlinks, so a
generated file replaced by a link to a file holding the expected
content passed the freshness check -- while ``regenerate.py``
publishes by renaming a temp file onto the path, replacing the link
with a regular file. The check therefore certified as current a tree
that regeneration immediately changed. The untracked-catalog refresh
already refuses symlinks; the comparison must too.
"""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

import check_generated


class SymlinkedGeneratedCompareTests(unittest.TestCase):
    def generated(self, root: Path, name: str) -> Path:
        path = root / "docs" / "kb" / "_generated" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        return path

    def test_symlinked_json_with_matching_target_is_stale(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            outside = Path(tmp) / "outside.json"
            outside.write_text('{"a": 1}\n', encoding="utf-8")
            path = self.generated(root, "references.json")
            path.symlink_to(outside)
            with mock.patch.object(check_generated, "REPO_ROOT", root):
                errors = check_generated.compare_payload(
                    "sync_from_bib.py", {"a": 1}, path)
            self.assertEqual(1, len(errors))
            self.assertIn("out of date", errors[0])

    def test_symlinked_report_with_matching_target_is_stale(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            outside = Path(tmp) / "outside.md"
            outside.write_text("report\n", encoding="utf-8")
            path = self.generated(root, "dedup-report.md")
            path.symlink_to(outside)
            with mock.patch.object(check_generated, "REPO_ROOT", root):
                errors = check_generated.compare_text(
                    "find_dedup_candidates.py", "report\n", path)
            self.assertEqual(1, len(errors))
            self.assertIn("out of date", errors[0])

    def test_regular_generated_files_still_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            payload_path = self.generated(root, "references.json")
            payload_path.write_text('{"a": 1}\n', encoding="utf-8")
            report_path = self.generated(root, "dedup-report.md")
            report_path.write_text("report\n", encoding="utf-8")
            with mock.patch.object(check_generated, "REPO_ROOT", root):
                self.assertEqual([], check_generated.compare_payload(
                    "sync_from_bib.py", {"a": 1}, payload_path))
                self.assertEqual([], check_generated.compare_text(
                    "find_dedup_candidates.py", "report\n", report_path))


if __name__ == "__main__":
    unittest.main()
