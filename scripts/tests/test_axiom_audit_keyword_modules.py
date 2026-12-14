"""Keyword-named modules must be quoted by ``module_of`` like the generators.

``update-library-surfaces.py`` and ``update-research-lib.py`` quote 36
keyword components; ``axiom_audit.py`` listed only 27, missing ``by``,
``do``, ``else``, ``fun``, ``if``, ``let``, ``match``, ``then`` and
``where``. A residual pinned in ``ArkLib/where.lean`` therefore generated
``import ArkLib.where`` in the audit file, which does not parse, instead
of ``import ArkLib.«where»``.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import axiom_audit
import forbidden_tokens


class KeywordModuleOfTest(unittest.TestCase):
    def test_syntax_keyword_components_are_quoted(self):
        for keyword in ("by", "do", "else", "fun", "if", "let", "match",
                        "then", "where"):
            self.assertEqual(
                axiom_audit.module_of(f"ArkLib/{keyword}.lean"),
                f"ArkLib.«{keyword}»")

    def test_inventory_matches_quoted_keyword_module(self):
        pin = forbidden_tokens.Pin(
            "Foo.residualAx", "ArkLib/where.lean", "sha256:" + "0" * 64, "", 1)
        output = "AXIOM-INVENTORY\tFoo.residualAx\tArkLib.«where»\n"
        failures, warnings = axiom_audit.check_inventory(
            output, {"Foo.residualAx": pin})
        self.assertEqual(failures, [])
        self.assertEqual(warnings, [])


if __name__ == "__main__":
    unittest.main()
