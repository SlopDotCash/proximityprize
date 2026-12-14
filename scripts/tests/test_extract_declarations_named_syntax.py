import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class NamedSyntaxDeclarationTests(unittest.TestCase):
    def catalog(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Demo.lean"
            path.write_text(source, encoding="utf-8")
            return [(d["kind"], d["name"])
                    for d in extract_declarations.parse_file(path)]

    def test_named_syntax_elab_and_macro_are_catalogued(self):
        source = (
            'syntax (name := finVecNotation) "!v[" term,* "]" : term\n'
            'elab (name := myElab) "foo" : tactic => do\n'
            'macro (name := myMacro) "bar" : term => do\n'
            "theorem real : True := trivial\n"
        )
        self.assertEqual(
            self.catalog(source),
            [("syntax", "finVecNotation"), ("elab", "myElab"),
             ("macro", "myMacro"), ("theorem", "real")])

    def test_scoped_named_syntax_keeps_its_namespace(self):
        source = (
            "namespace Demo\n"
            'scoped syntax (name := demoNotation) "!d" : term\n'
            "end Demo\n"
        )
        self.assertEqual(
            self.catalog(source), [("syntax", "Demo.demoNotation")])

    def test_anonymous_syntax_and_elab_are_not_catalogued(self):
        source = (
            'syntax "!x" : term\n'
            'elab "kernel_rfl" : tactic => do\n'
            'macro "bar" : term => do\n'
            "theorem real : True := trivial\n"
        )
        self.assertEqual(self.catalog(source), [("theorem", "real")])


if __name__ == "__main__":
    unittest.main()
