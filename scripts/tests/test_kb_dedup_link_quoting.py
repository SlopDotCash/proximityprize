import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from find_dedup_candidates import build_report


def decl(name, line):
    return {"short_name": name, "name": name, "kind": "def", "namespace": "",
            "line": line, "doc": "alpha beta gamma delta epsilon"}


class DedupLinkQuotingTests(unittest.TestCase):
    def test_space_and_paren_paths_quoted(self):
        data = {"files": {
            "a/Foo Bar.lean": {"declarations": [decl("foo", 1)]},
            "b/Baz).lean": {"declarations": [decl("foo", 2)]},
        }, "stats": {}}
        report = build_report(data)
        self.assertIn("](../../../a/Foo%20Bar.lean#L1)", report)
        self.assertIn("](../../../b/Baz%29.lean#L2)", report)
        self.assertNotIn("](../../../a/Foo Bar.lean", report)

    def test_plain_paths_unchanged(self):
        data = {"files": {
            "a/Foo.lean": {"declarations": [decl("foo", 1)]},
            "b/Bar.lean": {"declarations": [decl("foo", 2)]},
        }, "stats": {}}
        self.assertIn("](../../../a/Foo.lean#L1)", build_report(data))


if __name__ == "__main__":
    unittest.main()
