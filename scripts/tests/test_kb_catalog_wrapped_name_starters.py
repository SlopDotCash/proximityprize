"""A wrapped declaration name may be followed by extends/universe/etc.

The wrapped-name lookahead only accepted a following ``(``, ``{``,
``[``, ``:``, ``:=``, or ``where``, so ``structure`` with its name on
the next line followed by ``extends`` (or a theorem name followed by
a universe binder ``.{u}``, or an inductive name followed by its
constructors ``| mk``) was catalogued as anonymous.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class WrappedNameStarterTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.lean"
            path.write_text(source, encoding="utf-8")
            return extract_declarations.parse_file(path)

    def names(self, source):
        return [d["name"] for d in self.parse(source)]

    def test_wrapped_structure_extends(self):
        self.assertEqual(
            self.names("structure\nFoo extends Bar where\n  x : Nat\n"),
            ["Foo"])

    def test_wrapped_structure_extends_next_line(self):
        self.assertEqual(
            self.names("structure\nFoo\nextends Bar where\n  x : Nat\n"),
            ["Foo"])

    def test_wrapped_class_extends(self):
        self.assertEqual(
            self.names("class\nFoo extends Bar where\n  x : Nat\n"),
            ["Foo"])

    def test_wrapped_name_universe_binder(self):
        self.assertEqual(
            self.names("theorem\nfoo.{u} : True := trivial\n"), ["foo"])

    def test_wrapped_inductive_constructors(self):
        self.assertEqual(
            self.names("inductive\nFoo | mk\n"), ["Foo"])

    def test_following_command_not_swallowed(self):
        # A bare kind followed by another command is still anonymous
        # for the first and named for the second.
        self.assertEqual(
            self.names("theorem\ntheorem bar : True := trivial\n"),
            ["_anon_theorem_1", "bar"])


if __name__ == "__main__":
    unittest.main()
