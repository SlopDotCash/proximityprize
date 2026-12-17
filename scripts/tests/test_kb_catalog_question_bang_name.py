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


class QuestionBangNameTests(unittest.TestCase):
    def test_question_mark_name_kept(self):
        self.assertEqual(
            decls("def findIdxRev? (x : Nat) : Nat := x\n"),
            [("def", "findIdxRev?", "")],
        )

    def test_bang_name_and_namespace(self):
        self.assertEqual(
            decls("namespace Foo\ntheorem bar! : True := trivial\nend Foo\n"),
            [("theorem", "Foo.bar!", "Foo")],
        )

    def test_plain_name_unchanged(self):
        self.assertEqual(
            decls("theorem plain : True := trivial\n"),
            [("theorem", "plain", "")],
        )


if __name__ == "__main__":
    unittest.main()
