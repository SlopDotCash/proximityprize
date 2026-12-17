"""The declaration audit must not pass on a tree with no sources.

With no tracked ``ArkLib`` Lean sources (a renamed tree, or the wrong
checkout) the audit reported zero records, zero duplicates and zero
failures, so ``main`` exited 0 having audited nothing at all.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import audit_public_declarations as audit_module


class AuditPublicDeclarationsEmptyTests(unittest.TestCase):
    def make_repo(self, directory, files):
        root = Path(directory)
        subprocess.run(["git", "init", "-q", "-b", "main", "--template="],
                       cwd=root, check=True, capture_output=True)
        for relative, text in files.items():
            path = root / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        subprocess.run(["git", "add", "-A"], cwd=root, check=True,
                       capture_output=True)
        return root

    def test_no_sources_is_a_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_repo(directory, {"README.md": "x\n"})
            report = audit_module.audit(root=root)
            self.assertEqual(report["source_files"], 0)
            self.assertEqual(report["parse_failure_count"], 1)
            self.assertIn("no tracked", report["parse_failures"][0]["error"])

    def test_tests_only_sources_are_a_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_repo(
                directory,
                {"ArkLib/Tests/Foo.lean": "theorem foo : True := trivial\n"})
            report = audit_module.audit(root=root)
            self.assertEqual(report["parse_failure_count"], 1)

    def test_one_source_still_passes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_repo(
                directory,
                {"ArkLib/Foo.lean": "theorem foo : True := trivial\n"})
            report = audit_module.audit(root=root)
            self.assertEqual(report["source_files"], 1)
            self.assertEqual(report["parse_failure_count"], 0)
            self.assertEqual(report["duplicate_names"], 0)


if __name__ == "__main__":
    unittest.main()
