"""Declaration heads the extension extractor must name correctly.

``class inductive Foo`` declares ``Foo``; reading the head as a ``class``
named ``inductive`` makes every class-inductive in a namespace share the
full name ``Ns.inductive``, so a downstream ``class inductive Bar`` can be
pruned as a duplicate of an upstream ``class inductive Foo``. A column-zero
``nonrec def`` is likewise a plain declaration head, not an unrecognized
command.
"""

from pathlib import Path
import sys
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import extract_downstream_extensions as extractor


class ClassInductiveHeadTests(unittest.TestCase):
    def test_class_inductive_is_named_after_the_type(self):
        source = (
            "namespace Ns\n"
            "class inductive Foo where\n"
            "  bar : Nat\n"
            "class inductive Bar where\n"
            "  baz : Nat\n"
            "end Ns\n"
        )
        self.assertEqual(extractor.declaration_names(source), {"Ns.Foo", "Ns.Bar"})
        names = [c.full_name for c in extractor.parse_commands(source)
                 if c.kind == "class"]
        self.assertEqual(names, ["Ns.Foo", "Ns.Bar"])

    def test_nonrec_def_is_a_declaration(self):
        for source in ("nonrec def foo : Nat := 1\n",
                       "private nonrec def foo : Nat := 1\n"):
            with self.subTest(source=source):
                commands = extractor.parse_commands(source)
                self.assertEqual([(c.kind, c.name) for c in commands],
                                 [("def", "foo")])
        self.assertEqual(
            extractor.declaration_names("nonrec def foo : Nat := 1\n"), {"foo"})


if __name__ == "__main__":
    unittest.main()
