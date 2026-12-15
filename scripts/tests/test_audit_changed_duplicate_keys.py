"""A Lake trace with duplicate JSON keys establishes no freshness."""
import importlib.util
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
SPEC = importlib.util.spec_from_file_location(
    "audit_changed_modules", SCRIPTS / "audit-changed-modules.py")
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class AuditChangedDuplicateKeysTests(unittest.TestCase):
    def recorded(self, root, text):
        trace = root / "Foo.trace"
        trace.write_text(text, encoding="utf-8")
        return MODULE.recorded_source_hash(trace, "ArkLib/Foo.lean")

    def test_duplicate_keys_establish_no_freshness(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for text in (
                    '{"inputs": [["ArkLib/Foo.lean", "old"]],'
                    ' "inputs": [["ArkLib/Foo.lean", "new"]]}',
                    '{"inputs": [["ArkLib/Foo.lean", "new"]],'
                    ' "inputs": [["ArkLib/Foo.lean", "old"]]}'):
                self.assertIsNone(self.recorded(root, text), text)

    def test_valid_trace_still_reads(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = self.recorded(
                Path(tmp), '{"inputs": [["ArkLib/Foo.lean", "abc123"]]}')
            self.assertEqual(result, "abc123")


if __name__ == "__main__":
    unittest.main()
