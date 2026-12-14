"""Conflicting exact-path trace entries cannot prove freshness.

A trace recording two different hashes for the module's own source path
returned whichever entry the walk popped first, so the same trace could
mark a stale compiled module current (or a current one stale) depending
on entry order. Conflicting suffix matches already rebuild; exact-path
conflicts must do the same, while agreeing duplicates still count.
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
    "audit_changed_trace_hash_conflict", SCRIPTS / "audit-changed-modules.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class TraceHashConflictTest(unittest.TestCase):
    def recorded(self, inputs, source="ArkLib/Foo.lean"):
        with tempfile.TemporaryDirectory() as directory:
            trace = Path(directory) / "Foo.trace"
            trace.write_text(json.dumps({"inputs": inputs}), encoding="utf-8")
            return audit.recorded_source_hash(trace, source)

    def test_conflicting_exact_entries_do_not_prove_freshness(self):
        inputs = [["ArkLib/Foo.lean", "hash-a"], ["ArkLib/Foo.lean", "hash-b"]]
        self.assertIsNone(self.recorded(inputs))
        self.assertIsNone(self.recorded(inputs[::-1]))

    def test_agreeing_exact_duplicates_still_count(self):
        inputs = [["ArkLib/Foo.lean", "hash-a"], ["ArkLib/Foo.lean", "hash-a"],
                  ["/other/checkout/ArkLib/Foo.lean", "foreign-hash"]]
        self.assertEqual(self.recorded(inputs), "hash-a")


if __name__ == "__main__":
    unittest.main()
