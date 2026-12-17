"""Syntax-keyword module components must be quoted by every generator.

The shared keyword set quoted ``where``/``match``/``by`` but not the
other Lean syntax words, so a module in ``ArkLib/with.lean`` (or
``in``/``return``/``try``/``sorry``/...) generated ``import ArkLib.with``
in the library surfaces, the research umbrella and the axiom audit,
which does not parse as a module name instead of ``ArkLib.«with»``.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import axiom_audit


def load(name):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


KEYWORDS = ("with", "in", "at", "return", "try", "catch", "for", "while",
            "sorry", "admit", "extends", "forall", "have", "show", "calc",
            "suffices")


class KeywordModuleComponentsTest(unittest.TestCase):
    def test_axiom_audit_quotes_syntax_keywords(self):
        for keyword in KEYWORDS:
            self.assertEqual(axiom_audit.module_of(f"ArkLib/{keyword}.lean"),
                             f"ArkLib.«{keyword}»", keyword)

    def test_generators_quote_syntax_keywords(self):
        for name in ("update-library-surfaces", "update-research-lib"):
            module = load(name)
            for keyword in KEYWORDS:
                self.assertEqual(
                    module.module_name(f"ArkLib/{keyword}.lean"),
                    f"ArkLib.«{keyword}»", (name, keyword))

    def test_plain_components_stay_unquoted(self):
        self.assertEqual(axiom_audit.module_of("ArkLib/Foo.lean"),
                         "ArkLib.Foo")
        for name in ("update-library-surfaces", "update-research-lib"):
            self.assertEqual(load(name).module_name("ArkLib/Foo.lean"),
                             "ArkLib.Foo")


if __name__ == "__main__":
    unittest.main()
