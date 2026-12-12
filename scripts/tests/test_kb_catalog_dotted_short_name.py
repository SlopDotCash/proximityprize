"""short_name is the last name component, also for dotted declarations.

``def Foo.bar`` inside ``namespace Ns`` recorded short_name ``Foo.bar``
while ``def _root_.Baz.qux`` recorded ``qux``; the dedup report buckets
by short_name, so ``Foo.bar`` never grouped with a plain ``bar``
elsewhere.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class DottedShortNameTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.lean"
            path.write_text(source, encoding="utf-8")
            return extract_declarations.parse_file(path)

    def test_dotted_name_short_name_is_last_component(self):
        decls = self.parse(
            "namespace Ns\n"
            "def Foo.bar : Nat := 1\n"
            "def plain : Nat := 2\n"
            "def Foo.«a.b» : Nat := 3\n"
            "def _root_.Baz.«a.b» : Nat := 4\n"
            "end Ns\n")
        self.assertEqual(
            [(d["name"], d["namespace"], d["short_name"]) for d in decls],
            [("Ns.Foo.bar", "Ns", "bar"),
             ("Ns.plain", "Ns", "plain"),
             ("Ns.Foo.«a.b»", "Ns", "«a.b»"),
             ("Baz.«a.b»", "Baz", "«a.b»")])


if __name__ == "__main__":
    unittest.main()
