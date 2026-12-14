"""Irreducible definitions reach the catalog under their real name."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations as extract


def decls_for(source):
    with tempfile.NamedTemporaryFile(
            "w", suffix=".lean", delete=False, encoding="utf-8") as handle:
        handle.write(source)
        path = Path(handle.name)
    try:
        return extract.parse_file(path)
    finally:
        path.unlink()


class IrreducibleDefTests(unittest.TestCase):
    def test_irreducible_def_is_catalogued(self):
        decls = decls_for("irreducible_def foo : Nat := 1\n")
        self.assertEqual([(d["kind"], d["name"]) for d in decls],
                         [("irreducible_def", "foo")])

    def test_modified_and_wrapped_irreducible_def(self):
        decls = decls_for(
            "/-- Doc. -/\nprivate irreducible_def foo : Nat := 1\n"
            "irreducible_def\n  bar : Nat := 2\n")
        self.assertEqual(
            [(d["kind"], d["name"], d["doc"]) for d in decls],
            [("irreducible_def", "foo", "Doc."),
             ("irreducible_def", "bar", "")])

    def test_plain_def_unchanged_and_lookalike_ignored(self):
        decls = decls_for(
            "def foo : Nat := 1\nirreducible_defx bar : Nat := 2\n")
        self.assertEqual([(d["kind"], d["name"]) for d in decls],
                         [("def", "foo")])


if __name__ == "__main__":
    unittest.main()
