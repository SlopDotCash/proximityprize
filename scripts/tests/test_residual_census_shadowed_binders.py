"""A shadowed binder is not used by mentions of the inner binder.

`assess` credited every entry bearing a name when the atom text
mentioned it.  When a result binder rebinds a declaration binder's
name, the atom's mention resolves to the result binder only:

* `(h : 0 < 5) : ∀ h : Nat, FooResidual h` discharged the residual
  although the declaration hypothesis `h` is never used;
* the same held under a refuted `¬ ∀ h, FooResidual h`, whose inner
  binder shadows the declaration binder inside the atom;
* `extra_explicit_binders` had the text-level version of the hole:
  `mentions_word(result, "h")` counted the `h` inside
  `∀ h : Q, FooResidual h` as a use of the declaration binder.

An atom mention now credits only the innermost entry of that name
(and none when a refuted ∀ binds it), and the helper blanks the
scopes where the name is rebound before mention-checking.  A mention
in the shadowing binder's own type (`∀ h : Q h, ...`) still credits
the outer binder, since that type is elaborated in the outer scope.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "residual_census.py"


def _load_census():
    spec = importlib.util.spec_from_file_location("residual_census", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


rc = _load_census()
extra_explicit_binders = rc.extra_explicit_binders

FOO = "def FooResidual (k : Nat) : Prop := True\n"
BINDERS = "(h : 0 < n)"


class ShadowedBinderHelper(unittest.TestCase):
    def test_forall_shadowing_makes_decl_binder_extra(self):
        self.assertEqual(
            extra_explicit_binders(BINDERS, "∀ h : Q, FooResidual h"), ["h"]
        )

    def test_mention_in_later_binder_type_is_inner(self):
        self.assertEqual(
            extra_explicit_binders(
                BINDERS, "∀ (h : Q) (x : R h), FooResidual x"
            ),
            ["h"],
        )

    def test_mention_in_shadowing_type_credits_outer(self):
        self.assertEqual(
            extra_explicit_binders(BINDERS, "∀ h : Q h, FooResidual h"), []
        )

    def test_first_conjunct_is_outer(self):
        self.assertEqual(
            extra_explicit_binders(
                BINDERS, "FooResidual h ∧ ∀ h : Q, BarResidual h"
            ),
            [],
        )

    def test_scope_ends_at_closing_paren(self):
        self.assertEqual(
            extra_explicit_binders(
                BINDERS, "(∀ h : Q, BarResidual h) ∧ FooResidual h"
            ),
            [],
        )

    def test_different_binder_name_control(self):
        self.assertEqual(
            extra_explicit_binders(BINDERS, "∀ x : Q, FooResidual h"), []
        )

    def test_plain_mention_control(self):
        self.assertEqual(extra_explicit_binders(BINDERS, "FooResidual h"), [])


class CensusCase(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def row(self, source, name="FooResidual"):
        folder = self.root / "ArkLib"
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "Fixture.lean").write_text(source, encoding="utf-8")
        decls, residuals, _ = rc.collect(self.root)
        rc.find_providers(decls, residuals)
        return {r["name"]: r for r in residuals}[name]


class ShadowedBinderCensus(CensusCase):
    def test_result_binder_shadowing_keeps_provider_conditional(self):
        src = FOO + (
            "theorem foo_shadow (h : 0 < 5) : "
            "∀ h : Nat, FooResidual h := fun _ => trivial\n"
        )
        row = self.row(src)
        self.assertEqual(len(row["providers"]), 1)
        self.assertEqual(row["providers"][0]["extra_explicit_binders"], ["h"])
        self.assertEqual(row["providers"][0]["verdict"], "conditional")
        self.assertEqual(row["status"], "open")

    def test_shadowing_type_mention_still_needs_decl_binder(self):
        src = FOO + (
            "theorem foo_shadow_ty (h : 0 < 5) : "
            "∀ h : Fin h, FooResidual h := fun _ => trivial\n"
        )
        row = self.row(src)
        self.assertEqual(row["providers"][0]["extra_explicit_binders"], ["h"])
        self.assertEqual(row["providers"][0]["verdict"], "conditional")

    def test_unshadowed_control_discharges(self):
        src = FOO + (
            "theorem foo_plain (h : 0 < 5) : FooResidual h := trivial\n"
        )
        row = self.row(src)
        self.assertEqual(row["providers"][0]["extra_explicit_binders"], [])
        self.assertEqual(row["status"], "discharged")

    def test_refuted_forall_shadowing_keeps_refutation_conditional(self):
        src = FOO + (
            "theorem foo_ref (h : 0 < 5) : "
            "¬ ∀ h : Nat, FooResidual h := fun _ => trivial\n"
        )
        row = self.row(src)
        self.assertEqual(len(row["refutations"]), 1)
        self.assertEqual(row["refutations"][0]["extra_explicit_binders"], ["h"])
        self.assertEqual(row["refutations"][0]["verdict"], "conditional")

    def test_refutation_control_unconditional(self):
        src = FOO + (
            "theorem foo_ref_plain : "
            "¬ ∀ h : Nat, FooResidual h := fun _ => trivial\n"
        )
        row = self.row(src)
        self.assertEqual(len(row["refutations"]), 1)
        self.assertEqual(row["refutations"][0]["extra_explicit_binders"], [])
        self.assertEqual(row["refutations"][0]["verdict"], "unconditional")


if __name__ == "__main__":
    unittest.main()
