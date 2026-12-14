"""An alias name wrapped onto the next line reaches the catalog."""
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


class WrappedAliasTests(unittest.TestCase):
    def test_wrapped_alias_name_is_catalogued(self):
        decls = decls_for("alias\n  fooAlias = Foo.bar\n")
        self.assertEqual([(d["kind"], d["name"]) for d in decls],
                         [("alias", "fooAlias")])
        decls = decls_for("alias\n  fooAlias\n    = Foo.bar\n")
        self.assertEqual([d["name"] for d in decls], ["fooAlias"])

    def test_same_line_alias_unchanged(self):
        decls = decls_for("alias fooAlias = Foo.bar\n")
        self.assertEqual([d["name"] for d in decls], ["fooAlias"])

    def test_equals_tail_does_not_name_a_theorem(self):
        decls = decls_for("theorem\n  foo = True\n")
        self.assertEqual([d["name"] for d in decls], ["_anon_theorem_1"])


if __name__ == "__main__":
    unittest.main()
