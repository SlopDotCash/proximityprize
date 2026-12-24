"""A deeply nested trace file cannot prove freshness.

``recorded_source_hash`` returns None for a malformed trace so the
module rebuilds, but a deeply nested trace makes the JSON decoder
raise RecursionError instead of ValueError, which escaped and crashed
the audit instead of rebuilding the module.
"""

import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "audit_changed_trace_hash_nested", SCRIPTS / "audit-changed-modules.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class TraceHashNestedTest(unittest.TestCase):
    def recorded(self, text, source="ArkLib/Foo.lean"):
        with tempfile.TemporaryDirectory() as directory:
            trace = Path(directory) / "Foo.trace"
            trace.write_text(text, encoding="utf-8")
            return audit.recorded_source_hash(trace, source)

    def test_deeply_nested_trace_rebuilds(self):
        text = '{"inputs": ' + "[" * 2000 + "]" * 2000 + "}"
        self.assertIsNone(self.recorded(text))

    def test_ordinary_trace_still_counts(self):
        text = json.dumps({"inputs": [["ArkLib/Foo.lean", "hash-a"]]})
        self.assertEqual(self.recorded(text), "hash-a")


if __name__ == "__main__":
    unittest.main()
