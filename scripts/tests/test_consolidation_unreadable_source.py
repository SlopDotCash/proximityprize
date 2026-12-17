"""A local source that is not valid UTF-8 is a finding, not a crash.

check() read every local source (and the umbrella) with a bare
read_text(), so one non-UTF-8 .lean file raised UnicodeDecodeError and
hid every other error the check had already found. The sibling
check-research-boundary.py already reports an unreadable production
source as an ordinary failure; the consolidation check now does the
same for its sources, its umbrella, and a pinned tree path that is not
valid UTF-8. A valid-UTF-8 but lexically malformed source (unclosed raw
string, string, or block comment) is likewise reported: imports()
raises ValueError from the lexical mask, which must not hide the
errors already collected either.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
CHECK = Path(__file__).resolve().parents[1] / "integration" / "check_consolidation.py"
spec = importlib.util.spec_from_file_location(
    "check_consolidation_unreadable", CHECK)
consolidation = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = consolidation
spec.loader.exec_module(consolidation)


class UnreadableSourceTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.content = b"module\n\ndef base : Nat := 1\n"
        self.write("ArkLib/Base.lean", self.content)
        self.write("ArkLib.lean", b"module\npublic import ArkLib.Base\n")
        self.write("scripts/arklib-upstream.json", json.dumps(
            {"revision": "a" * 40, "files": ["ArkLib/Base.lean"]}).encode())
        self.blob = hashlib.sha1(
            b"blob " + str(len(self.content)).encode() + b"\0" + self.content
        ).hexdigest()

    def write(self, path, data):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)

    def run_check(self, pinned=None):
        if pinned is None:
            pinned = {"ArkLib/Base.lean": self.blob}
        with patch.object(consolidation, "ROOT", self.root), patch.object(
                consolidation, "pinned_blobs", return_value=pinned):
            return consolidation.check()

    def test_non_utf8_local_source_is_reported_not_a_crash(self):
        self.write("ArkLib/Client.lean", b"import ArkLib.Base\n-- caf\xff\n")
        errors, counts = self.run_check()
        self.assertTrue(any(
            error.startswith("Unreadable local source: ArkLib/Client.lean")
            for error in errors), errors)
        self.assertEqual(counts["canonical_modules"], 1)

    def test_non_utf8_umbrella_is_reported_not_a_crash(self):
        self.write("ArkLib.lean", b"module\npublic import ArkLib.Base\n-- \xff\n")
        errors, _counts = self.run_check()
        self.assertTrue(any(
            error.startswith("Unreadable ArkLib.lean umbrella")
            for error in errors), errors)

    def test_unclosed_raw_string_local_source_is_reported_not_a_crash(self):
        # A pre-existing error from an earlier source must survive: the
        # lexer failure is a finding for Client.lean, not a crash that
        # discards everything collected before it.
        self.write("ArkLib/Aaa.lean", b"import ArkLib.Missing\n")
        self.write("ArkLib/Client.lean",
                   b'import ArkLib.Base\ndef s := r#"unclosed\n')
        errors, counts = self.run_check()
        self.assertTrue(any(
            error.startswith("Unreadable local source: ArkLib/Client.lean")
            and "unclosed raw string" in error
            for error in errors), errors)
        self.assertIn(
            "Missing local import: ArkLib/Aaa.lean -> ArkLib.Missing", errors)
        self.assertEqual(counts["canonical_modules"], 1)

    def test_unclosed_raw_string_umbrella_is_reported_not_a_crash(self):
        self.write("ArkLib/Aaa.lean", b"import ArkLib.Missing\n")
        self.write("ArkLib.lean",
                   b'module\npublic import ArkLib.Base\ndef s := r#"unclosed\n')
        errors, _counts = self.run_check()
        self.assertTrue(any(
            error.startswith("Unreadable ArkLib.lean umbrella")
            and "unclosed raw string" in error
            for error in errors), errors)
        self.assertIn(
            "Missing local import: ArkLib/Aaa.lean -> ArkLib.Missing", errors)

    def test_non_utf8_pinned_path_is_reported_not_a_crash(self):
        def pinned(revision):
            raise UnicodeDecodeError(
                "utf-8", b"\xff", 0, 1, "invalid start byte")

        with patch.object(consolidation, "ROOT", self.root), patch.object(
                consolidation, "pinned_blobs", side_effect=pinned):
            errors, _counts = consolidation.check()
        self.assertTrue(any(
            error.startswith("Cannot read pinned revision")
            for error in errors), errors)

    def test_readable_tree_still_passes(self):
        self.write("ArkLib/Client.lean", b"import ArkLib.Base\n")
        errors, _counts = self.run_check()
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
