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


class InPrefixDeclTests(unittest.TestCase):
    def test_omit_in_theorem_catalogued(self):
        self.assertEqual(
            decls("omit [DecidableEq Nat] in theorem foo : True := trivial\n"),
            [("theorem", "foo", "")],
        )

    def test_omit_in_private_theorem_catalogued(self):
        self.assertEqual(
            decls("omit [DecidableEq Nat] in private theorem foo : True := trivial\n"),
            [("theorem", "foo", "")],
        )

    def test_set_option_and_open_in_catalogued(self):
        self.assertEqual(
            decls("set_option maxHeartbeats 400 in theorem a : True := trivial\n"
                  "open Nat in theorem b : True := trivial\n"),
            [("theorem", "a", ""), ("theorem", "b", "")],
        )

    def test_plain_open_is_not_a_declaration(self):
        self.assertEqual(
            decls("open Nat\ntheorem foo : True := trivial\n"),
            [("theorem", "foo", "")],
        )


if __name__ == "__main__":
    unittest.main()
