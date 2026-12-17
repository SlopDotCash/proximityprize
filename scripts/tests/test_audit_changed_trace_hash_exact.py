"""The trace hash for a module's own source must beat a same-suffix entry.

A Lake trace records its inputs as nested `[path, hash]` pairs, and the
audit accepts a path that merely ends with `/` + the source path (trace
paths may be absolute).  The depth-first walk returned the first such
suffix match it popped, so a trace that also mentions another checkout's
or package's `.../ArkLib/Foo.lean` could report that file's hash as the
module's own — marking a stale compiled module current (or a current one
stale) and skipping a needed recompile.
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
    "audit", SCRIPTS / "audit-changed-modules.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class TraceHashExactTest(unittest.TestCase):
    def recorded(self, inputs, source="ArkLib/Foo.lean"):
        with tempfile.TemporaryDirectory() as directory:
            trace = Path(directory) / "Foo.trace"
            trace.write_text(json.dumps({"inputs": inputs}), encoding="utf-8")
            return audit.recorded_source_hash(trace, source)

    def test_exact_path_wins_over_suffix_match(self):
        inputs = [
            ["ArkLib/Foo.lean", "own-hash"],
            ["/other/checkout/ArkLib/Foo.lean", "foreign-hash"],
        ]
        self.assertEqual(self.recorded(inputs), "own-hash")

    def test_conflicting_absolute_paths_do_not_prove_freshness(self):
        inputs = [
            ["/a/ArkLib/Foo.lean", "first"],
            ["/b/ArkLib/Foo.lean", "second"],
        ]
        self.assertIsNone(self.recorded(inputs))
        self.assertIsNone(self.recorded(inputs[::-1]))

    def test_absolute_path_still_accepted(self):
        inputs = [["/home/user/project/ArkLib/Foo.lean", "abs-hash"]]
        self.assertEqual(self.recorded(inputs), "abs-hash")


if __name__ == "__main__":
    unittest.main()
