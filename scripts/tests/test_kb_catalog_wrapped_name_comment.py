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


class WrappedNameCommentTests(unittest.TestCase):
    def test_trailing_comment_then_wrapped_name(self):
        self.assertEqual(
            decls("theorem -- the main result\n  foo : True := trivial\n"),
            [("theorem", "foo", "")],
        )

    def test_blank_line_then_wrapped_name(self):
        self.assertEqual(
            decls("theorem\n\n  foo : True := trivial\n"),
            [("theorem", "foo", "")],
        )

    def test_comment_line_then_wrapped_name(self):
        self.assertEqual(
            decls("theorem\n  -- a comment\n  foo : True := trivial\n"),
            [("theorem", "foo", "")],
        )

    def test_next_command_not_swallowed(self):
        result = decls("theorem\n\ndef foo : Nat := 1\n")
        self.assertTrue(result[0][1].startswith("_anon_theorem_"), result)
        self.assertEqual(result[1], ("def", "foo", ""))


if __name__ == "__main__":
    unittest.main()
