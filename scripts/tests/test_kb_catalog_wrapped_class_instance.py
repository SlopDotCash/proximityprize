import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from extract_declarations import parse_file


def decls(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "X.lean"
        path.write_text(source, encoding="utf-8")
        return [(d["kind"], d["name"], d["namespace"]) for d in parse_file(path)]


class WrappedClassInstanceTests(unittest.TestCase):
    def test_wrapped_class_name(self):
        self.assertEqual(
            decls("class\n  Foo (a : Type) where\n  val : a\n"),
            [("class", "Foo", "")],
        )

    def test_wrapped_instance_name(self):
        self.assertEqual(
            decls("instance\n  myInst : Foo Nat where\n"),
            [("instance", "myInst", "")],
        )

    def test_wrapped_name_after_priority_clause(self):
        self.assertEqual(
            decls("instance (priority := 100)\n  myInst : Foo Nat where\n"),
            [("instance", "myInst", "")],
        )

    def test_anonymous_wrapped_instance_stays_anonymous(self):
        result = decls("instance\n  : Foo Nat where\n")
        self.assertTrue(result[0][1].startswith("_anon_instance_"), result)
        result = decls("instance\n  Foo Nat where\n")
        self.assertTrue(result[0][1].startswith("_anon_instance_"), result)


if __name__ == "__main__":
    unittest.main()
