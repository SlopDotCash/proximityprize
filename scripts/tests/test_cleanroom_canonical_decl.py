"""Clean-room audit matches declarations under their canonical name.

The manifest may pin a declaration with redundant guillemets
(``«ProximityGap».«flagship»``) or root-qualified
(``_root_.ProximityGap.flagship``); Lean's ``#check`` signature and
``#print axioms`` report use the canonical ``ProximityGap.flagship``.
Comparing verbatim failed such a pin with "no #check signature found"
and "no axiom report produced" for a declaration Lean had reported on.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import proximity_prize_cleanroom_audit as audit

OUTPUT = (
    "ProximityGap.flagship : mcaPrize 0\n"
    "'ProximityGap.flagship' depends on axioms: [propext]\n"
)


class CanonicalDeclTest(unittest.TestCase):
    def test_redundantly_quoted_decl_and_conclusion_match(self):
        entry = audit.Entry("active", "ArkLib.Foo",
                            "«ProximityGap».«flagship»", "«mcaPrize»", (), 1)
        self.assertEqual(audit.check_signature(entry, OUTPUT), [])
        self.assertEqual(audit.parse_axioms(OUTPUT),
                         {"ProximityGap.flagship": {"propext"}})

    def test_root_qualified_decl_matches(self):
        entry = audit.Entry("active", "ArkLib.Foo",
                            "_root_.ProximityGap.flagship", "mcaPrize", (), 1)
        self.assertEqual(audit.check_signature(entry, OUTPUT), [])

    def test_different_decl_still_has_no_signature(self):
        entry = audit.Entry("active", "ArkLib.Foo",
                            "«ProximityGap».other", "mcaPrize", (), 1)
        self.assertTrue(audit.check_signature(entry, OUTPUT))

    def test_keyword_component_decl_and_conclusion_match(self):
        # Lean always prints a keyword component quoted, so the canonical
        # (unquoted) spelling must still match `Ns.«sorry»` and `«with»`.
        output = ("Ns.«sorry» : Ns.«with» 0\n"
                  "'Ns.«sorry»' depends on axioms: [propext]\n")
        for decl, conclusion in (("Ns.«sorry»", "Ns.«with»"),
                                 ("Ns.sorry", "Ns.with")):
            entry = audit.Entry("active", "ArkLib.Foo", decl, conclusion, (), 1)
            self.assertEqual(audit.check_signature(entry, output), [], decl)
        self.assertEqual(audit.parse_axioms(output), {"Ns.sorry": {"propext"}})
        entry = audit.Entry("active", "ArkLib.Foo", "Ns.«sorry»", "Ns.«other»", (), 1)
        self.assertTrue(audit.check_signature(entry, output))

    def test_quoted_axiom_names_are_canonical(self):
        reported = audit.parse_axioms(
            "'x' depends on axioms: [«sorryAx», _root_.propext]\n")
        self.assertEqual(reported, {"x": {"sorryAx", "propext"}})

    def test_quoted_module_names_resolve_to_source(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Foo.lean").write_text("module\n")
            (root / "ArkLib/Foo.Bar.lean").write_text("module\n")
            for module in ("«ArkLib».Foo", "_root_.ArkLib.Foo",
                           "ArkLib.«Foo.Bar»"):
                entry = audit.Entry("active", module, "x", "y", (), 1)
                self.assertEqual(audit.missing_local_modules([entry], root),
                                 [], module)
            entry = audit.Entry("active", "ArkLib.Missing", "x", "y", (), 1)
            self.assertTrue(audit.missing_local_modules([entry], root))


if __name__ == "__main__":
    unittest.main()
