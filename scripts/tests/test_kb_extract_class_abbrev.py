"""Class abbreviations reach the catalog under their real name."""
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


class ClassAbbrevTests(unittest.TestCase):
    def test_class_abbrev_is_catalogued(self):
        decls = decls_for("class abbrev Foo (α : Type) := Bar α\n")
        self.assertEqual([(d["kind"], d["name"]) for d in decls],
                         [("class abbrev", "Foo")])

    def test_wrapped_class_abbrev_name_is_catalogued(self):
        decls = decls_for("class abbrev\n  Foo := Bar\n")
        self.assertEqual([(d["kind"], d["name"]) for d in decls],
                         [("class abbrev", "Foo")])

    def test_plain_class_and_abbrev_unchanged(self):
        decls = decls_for("class Foo where\n  x : Nat\nabbrev Bar := Nat\n")
        self.assertEqual([(d["kind"], d["name"]) for d in decls],
                         [("class", "Foo"), ("abbrev", "Bar")])


if __name__ == "__main__":
    unittest.main()
