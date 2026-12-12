"""Regression tests: named `instance (priority := ...)` declarations."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

from extract_declarations import parse_file


def names(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "X.lean"
        path.write_text(source, encoding="utf-8")
        return [(d["kind"], d["name"]) for d in parse_file(path)]


class PriorityInstanceTests(unittest.TestCase):
    def test_named_priority_instance_keeps_its_name(self):
        self.assertEqual(
            names("instance (priority := 100) myInst : Foo where\n"),
            [("instance", "myInst")],
        )

    def test_named_priority_instance_with_binders(self):
        self.assertEqual(
            names("instance (priority := low) myInst {a : Nat} : Foo a where\n"),
            [("instance", "myInst")],
        )

    def test_anonymous_priority_instance_stays_anonymous(self):
        result = names("instance (priority := 100) : Foo where\n")
        self.assertEqual(result[0][0], "instance")
        self.assertTrue(result[0][1].startswith("_anon_instance_"), result)

    def test_plain_named_instance_unchanged(self):
        self.assertEqual(
            names("instance plainInst : Foo where\n"),
            [("instance", "plainInst")],
        )


if __name__ == "__main__":
    unittest.main()
