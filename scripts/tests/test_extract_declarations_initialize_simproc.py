import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

import extract_declarations as ed


def parse_source(text):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Sample.lean"
        path.write_text(text, encoding="utf-8")
        return ed.parse_file(path)


class InitializeSimprocTests(unittest.TestCase):
    def test_named_initialize_and_simproc_are_catalogued(self):
        decls = parse_source(
            "namespace Foo\n"
            "initialize myRef : IO.Ref Nat ← IO.mkRef 0\n"
            "builtin_initialize myCache : IO.Ref Nat ← IO.mkRef 0\n"
            "simproc mySimproc (Nat.add _ _) := fun e => return .continue\n"
            "def realDef := 1\n"
            "end Foo\n"
        )
        self.assertEqual(
            [(d["kind"], d["name"]) for d in decls],
            [
                ("initialize", "Foo.myRef"),
                ("builtin_initialize", "Foo.myCache"),
                ("simproc", "Foo.mySimproc"),
                ("def", "Foo.realDef"),
            ],
        )

    def test_anonymous_initialize_is_not_a_named_decl(self):
        decls = parse_source(
            "initialize IO.println \"hi\"\n"
            "def realDef := 1\n"
        )
        self.assertEqual([d["name"] for d in decls], ["realDef"])


if __name__ == "__main__":
    unittest.main()
