"""Regression coverage for residual_census status classification."""
import importlib.util
from pathlib import Path
import tempfile
import unittest

HEADER = "namespace T\n\n"
FOOTER = "\nend T\n"

# The prize-path residual of `ArkLib/Data/CodingTheory/ProximityGap/SubJohnsonListSupply.lean`
# (the open list-bound core of #389), with a true implication that proves nothing about it.
SUPPLY = """namespace ProximityGap.Ownership

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {n : ℕ} [NeZero n]

def SubJohnsonListBound (dom : Fin n ↪ F) (k m L A : ℕ) : Prop :=
  ∀ w : Fin n → F,
    (bigAgreeCodewords dom k m w).card ≤ L
      ∧ ∀ c ∈ bigAgreeCodewords dom k m w, (listAgreeSet c w).card ≤ A

def SubJohnsonListResidual (dom : Fin n ↪ F) (k m L A : ℕ) : Prop :=
  SubJohnsonListBound dom k m L A

theorem subJohnsonListResidual_and_false_imp (dom : Fin n ↪ F) (k m L A : ℕ) :
    SubJohnsonListResidual dom k m L A ∧ False → True := fun _ => trivial

end ProximityGap.Ownership
"""


class ResidualCensusTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "residual_census", Path(__file__).resolve().parents[1] / "residual_census.py")
        self.census = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.census)
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def statuses(self, body):
        folder = self.root / "ArkLib" / "Data"
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "A.lean").write_text(HEADER + body + FOOTER, encoding="utf-8")
        decls, residuals, _ = self.census.collect(self.root)
        self.census.find_providers(decls, residuals)
        return {r["name"]: r["status"] for r in residuals}

    def test_provider_in_relocated_extension_preserves_discharge(self):
        canonical = self.root / "ArkLib" / "Data" / "A.lean"
        extension = self.root / "ArkLib" / "Extensions" / "Data" / "A.lean"
        canonical.parent.mkdir(parents=True)
        extension.parent.mkdir(parents=True)
        canonical.write_text(HEADER + "def FooResidual : Prop := True\n" + FOOTER)
        extension.write_text(HEADER +
            "theorem fooResidual_holds : FooResidual := trivial\n" + FOOTER)
        decls, residuals, _ = self.census.collect(self.root)
        self.census.find_providers(decls, residuals)
        self.assertEqual(len(residuals), 1)
        self.assertEqual(residuals[0]["status"], "discharged")
        self.assertEqual(residuals[0]["providers"][0]["file"],
                         "ArkLib/Extensions/Data/A.lean")

    def test_relocated_residual_stays_in_production_census(self):
        source = self.root / "ArkLib" / "Extensions" / "Data" / "A.lean"
        research = self.root / "ArkLib" / "Research" / "ProximityGap" / "A.lean"
        source.parent.mkdir(parents=True)
        research.parent.mkdir(parents=True)
        source.write_text(HEADER + "def FooResidual : Prop := True\n" + FOOTER)
        research.write_text(HEADER +
            "theorem fooResidual_holds : FooResidual := trivial\n" + FOOTER)
        decls, residuals, _ = self.census.collect(self.root)
        self.census.find_providers(decls, residuals)
        self.assertEqual(len(residuals), 1)
        self.assertEqual(residuals[0]["status"], "open")
        self.assertEqual(residuals[0]["file"], "ArkLib/Extensions/Data/A.lean")
        self.assertEqual(self.census.top_dir(residuals[0]["file"]), "Data")

    def test_research_and_test_declarations_cannot_discharge_production_residuals(self):
        source = self.root / "ArkLib" / "Extensions" / "Data" / "A.lean"
        source.parent.mkdir(parents=True)
        source.write_text(HEADER + "def FooResidual : Prop := True\n" + FOOTER)
        for name in ("ArkLib/Research/ProximityGap/Probe.lean", "ArkLib/Tests/Probe.lean"):
            path = self.root / name
            path.parent.mkdir(parents=True)
            path.write_text(HEADER +
                "def ExcludedResidual : Prop := True\n"
                "theorem fooResidual_holds : FooResidual := trivial\n" + FOOTER)
        decls, residuals, near_misses = self.census.collect(self.root)
        self.census.find_providers(decls, residuals)
        self.assertEqual({decl["file"] for decl in decls}, {"ArkLib/Extensions/Data/A.lean"})
        self.assertEqual([row["name"] for row in residuals], ["FooResidual"])
        self.assertEqual(residuals[0]["status"], "open")
        self.assertEqual(residuals[0]["providers"], [])
        self.assertEqual(near_misses, [])

    def test_general_provider_discharges(self):
        got = self.statuses(
            "def FooResidual {k : Nat} : Prop := True\n\n"
            "theorem fooResidual_holds {k : Nat} : FooResidual (k := k) := trivial\n")
        self.assertEqual(got["FooResidual"], "discharged")

    def test_universe_annotated_residual_is_counted(self):
        # `def FooResidual.{u}` is the same strict residual as the bare
        # spelling; the universe suffix is not part of the name.  It used to
        # be captured as `FooResidual.`, whose last component is empty, so
        # the residual vanished from both the census and the near misses.
        got = self.statuses(
            "def FooResidual.{u} (α : Type u) : Prop := True\n\n"
            "theorem fooResidual_holds.{u} (α : Type u) : FooResidual α := trivial\n")
        self.assertEqual(got["FooResidual"], "discharged")

    def test_quoted_residual_name_is_counted(self):
        # `«BarResidual»` denotes the same name as `BarResidual`, in the
        # declaration and in a provider's result head alike.
        got = self.statuses(
            "def «BarResidual» : Prop := True\n\n"
            "theorem barResidual_holds : «BarResidual» := trivial\n")
        self.assertEqual(got["BarResidual"], "discharged")

    def test_universe_annotated_prop_class_joins_vocabulary(self):
        # A `class Gate.{u} : Prop` binder is a proof assumption whatever
        # the binder is called, so the provider stays conditional.
        got = self.statuses(
            "class Gate.{u} (α : Type u) : Prop\n"
            "def FooResidual : Prop := True\n\n"
            "theorem fooResidual_of_gate (gate : Gate Nat) : FooResidual := trivial\n")
        self.assertEqual(got["FooResidual"], "open")

    def test_equivalence_is_not_a_provider(self):
        got = self.statuses(
            "def FooResidual {k : Nat} : Prop := True\n"
            "def BarResidual {k : Nat} : Prop := True\n\n"
            "theorem fooResidual_iff_bar {k : Nat} :\n"
            "    FooResidual (k := k) ↔ BarResidual (k := k) := Iff.rfl\n")
        self.assertEqual(got["FooResidual"], "open")

    def test_top_level_connective_shape(self):
        conn = self.census.top_level_connective
        self.assertEqual(conn("FooResidual (k := k) → False"), "→")
        self.assertEqual(conn("∀ k, FooResidual (k := k) ∨ BarResidual"), "∨")
        self.assertEqual(conn("FooResidual = True"), "=")
        self.assertEqual(conn("FooResidual ∧ (A → B)"), "∧")
        self.assertIsNone(conn("FooResidual (f := fun x => x = x)"))
        self.assertIsNone(conn("FooResidual (k := k)"))
        self.assertEqual(conn("FooResidual ∧ True → False"), "→")
        self.assertEqual(conn("FooResidual ∧ True ∨ False"), "∨")
        self.assertEqual(conn("FooResidual = True ∧ True"), "=")
        self.assertEqual(conn("FooResidual ∧ ∀ n : Nat, n = n → True"), "∧")
        self.assertEqual(conn("FooResidual ∧ ∃ n, n = n → True"), "∧")
        self.assertEqual(conn("FooResidual ∧ a = b"), "∧")
        self.assertIsNone(conn("FooResidual fun x => x → x"))
        self.assertEqual(conn("∃ n : Nat, ∀ k : Nat, FooResidual (k := k) → n = n"), "→")

    def test_implication_from_residual_is_not_a_provider(self):
        got = self.statuses(
            "def FooResidual {k : Nat} : Prop := True\n\n"
            "theorem fooResidual_imp {k : Nat} : FooResidual (k := k) → True :=\n"
            "  fun _ => trivial\n")
        self.assertEqual(got["FooResidual"], "open")

    def test_disjunction_and_equation_are_not_providers(self):
        got = self.statuses(
            "def FooResidual {k : Nat} : Prop := True\n"
            "def BarResidual {k : Nat} : Prop := True\n\n"
            "theorem fooResidual_or {k : Nat} : FooResidual (k := k) ∨ True := Or.inr trivial\n"
            "theorem barResidual_eq {k : Nat} : BarResidual (k := k) = True := rfl\n")
        self.assertEqual(got["FooResidual"], "open")
        self.assertEqual(got["BarResidual"], "open")

    def test_left_conjunct_still_discharges(self):
        got = self.statuses(
            "def FooResidual {k : Nat} : Prop := True\n\n"
            "theorem fooResidual_and {k : Nat} : FooResidual (k := k) ∧ (True → True) :=\n"
            "  ⟨trivial, id⟩\n")
        self.assertEqual(got["FooResidual"], "discharged")

    def test_conjunction_under_implication_or_disjunction_is_not_a_provider(self):
        got = self.statuses(
            "def FooResidual {k : Nat} : Prop := True\n"
            "def BarResidual {k : Nat} : Prop := True\n\n"
            "theorem fooResidual_and_imp {k : Nat} : FooResidual (k := k) ∧ False → True :=\n"
            "  fun _ => trivial\n"
            "theorem barResidual_and_or {k : Nat} : BarResidual (k := k) ∧ False ∨ True :=\n"
            "  Or.inr trivial\n")
        self.assertEqual(got["FooResidual"], "open")
        self.assertEqual(got["BarResidual"], "open")

    def test_existential_result_with_implication_is_not_a_provider(self):
        got = self.statuses(
            "def FooResidual {k : Nat} : Prop := True\n\n"
            "theorem fooResidual_holds :\n"
            "    ∃ n : Nat, ∀ k : Nat, FooResidual (k := k) → n = n :=\n"
            "  ⟨0, fun _ _ => rfl⟩\n")
        self.assertEqual(got["FooResidual"], "open")

    def test_left_conjunct_with_quantified_tail_still_discharges(self):
        got = self.statuses(
            "def FooResidual {k : Nat} : Prop := True\n\n"
            "theorem fooResidual_and_forall {k : Nat} :\n"
            "    FooResidual (k := k) ∧ ∀ n : Nat, n = n → True :=\n"
            "  ⟨trivial, fun _ _ => trivial⟩\n")
        self.assertEqual(got["FooResidual"], "discharged")

    def test_prize_list_bound_is_not_discharged_by_an_implication(self):
        folder = self.root / "ArkLib" / "Data" / "CodingTheory" / "ProximityGap"
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "SubJohnsonListSupply.lean").write_text(SUPPLY)
        decls, residuals, _ = self.census.collect(self.root)
        self.census.find_providers(decls, residuals)
        got = {r["name"]: r["status"] for r in residuals}
        self.assertEqual(got["SubJohnsonListResidual"], "open")

    def test_numeral_specialisation_is_not_a_provider(self):
        # A `k := 0` provider proves one (here vacuous) instance, so the row is
        # reported `instance_only` with that regime listed, never `discharged`.
        got = self.statuses(
            "def FooResidual {k : Nat} : Prop := 0 < k → False\n\n"
            "theorem fooResidual_zero : FooResidual (k := 0) := by\n"
            "  intro h; omega\n")
        self.assertEqual(got["FooResidual"], "instance_only")

    def test_refutation_outranks_specialised_provider(self):
        got = self.statuses(
            "def FooResidual {k : Nat} : Prop := 0 < k → False\n\n"
            "theorem fooResidual_zero : FooResidual (k := 0) := by\n"
            "  intro h; omega\n\n"
            "theorem not_fooResidual : ¬ FooResidual (k := 1) := by\n"
            "  intro h; exact h (by omega)\n")
        self.assertEqual(got["FooResidual"], "refuted")

    def test_refutation_outranks_general_looking_provider(self):
        got = self.statuses(
            "def FooResidual {k : Nat} : Prop := True\n\n"
            "theorem fooResidual_holds {k : Nat} : FooResidual (k := k) := trivial\n\n"
            "theorem not_fooResidual : ¬ FooResidual (k := 1) := sorry\n")
        self.assertEqual(got["FooResidual"], "refuted")

    def test_match_arm_provider_is_uniform(self):
        # A definition written with match arms has no `:=`: the arms are the
        # body, not part of the result type.  Previously the arm text was
        # read as arguments of the residual (`#1 := |`, ...), so a uniform
        # provider was misclassified as `instance`.
        got = self.statuses(
            "def FooResidual : Prop := True\n\n"
            "def foo_provider (b : Bool) : FooResidual\n"
            "  | true => trivial\n"
            "  | false => trivial\n")
        self.assertEqual(got["FooResidual"], "discharged")

    def test_match_arm_provider_hypothesis_in_arms_is_conditional(self):
        # A section hypothesis mentioned only in the match arms must still
        # count: the arms are the body, and a definition's body decides which
        # section variables Lean includes.
        got = self.statuses(
            "variable (h : False)\n\n"
            "def FooResidual : Prop := True\n\n"
            "def foo_provider (b : Bool) : FooResidual\n"
            "  | true => absurd h trivial\n"
            "  | false => trivial\n")
        self.assertEqual(got["FooResidual"], "open")

    def test_match_arm_split_keeps_arms_out_of_result(self):
        binders, result, body = self.census.split_declaration(
            " (b : Bool) : FooResidual\n"
            "  | true => trivial\n"
            "  | false => trivial\n")
        self.assertEqual(binders, " (b : Bool) ")
        self.assertEqual(result.strip(), "FooResidual")
        self.assertTrue(body.lstrip().startswith("| true => trivial"))
        # A plain `:=` definition is unchanged.
        binders, result, body = self.census.split_declaration(
            " (b : Bool) : FooResidual := trivial\n")
        self.assertEqual(result.strip(), "FooResidual")
        self.assertEqual(body.strip(), "trivial")

    def test_match_arm_split_single_line_arms(self):
        # The single-line form from the `_signature_bounds` docstring: the
        # arms sit on the same line as the signature colon, so the arm `|`
        # is not at a line start.  It still ends the signature.
        binders, result, body = self.census.split_declaration(
            " (b : Bool) : FooResidual | true => trivial | false => trivial")
        self.assertEqual(binders, " (b : Bool) ")
        self.assertEqual(result.strip(), "FooResidual")
        self.assertTrue(body.lstrip().startswith("| true => trivial"))
        # The same-line exclusions still hold: `|>` and `||` are not arms.
        _binders, result, body = self.census.split_declaration(
            " (n : Nat) : Nat |> id := by trivial\n")
        self.assertEqual(result.strip(), "Nat |> id")
        self.assertEqual(body.strip(), "by trivial")
        _binders, result, body = self.census.split_declaration(
            " (a b : Bool) : a || b = true := by trivial\n")
        self.assertEqual(result.strip(), "a || b = true")
        self.assertEqual(body.strip(), "by trivial")

    def test_match_arm_provider_single_line_is_uniform(self):
        # Single-line match-arm provider: same misclassification as the
        # multi-line form (arms read as residual arguments, `instance`),
        # now `discharged` like its multi-line twin.
        got = self.statuses(
            "def FooResidual : Prop := True\n\n"
            "def foo_provider (b : Bool) : FooResidual | true => trivial | false => trivial\n")
        self.assertEqual(got["FooResidual"], "discharged")

    def test_match_in_result_type_is_not_an_arm(self):
        # A `match … with |` inside the result type must not end the
        # signature: the `:=` still decides where the result ends.
        _binders, result, body = self.census.split_declaration(
            " (n : Nat) : match n with | 0 => FooResidual | _ => True := by trivial\n")
        self.assertIn("match n with | 0 => FooResidual | _ => True", result)
        self.assertEqual(body.strip(), "by trivial")

    def test_public_and_meta_modifier_residuals_are_counted(self):
        # `public` (module-system visibility) and `meta` (metaprogramming) are
        # valid declaration modifiers, so a residual carrying either must be
        # inventoried exactly like a bare `def ...Residual : Prop`.
        got = self.statuses(
            "public def PubResidual : Prop := True\n\n"
            "meta def MetaResidual : Prop := True\n\n"
            "theorem pubResidual_holds : PubResidual := trivial\n\n"
            "theorem metaResidual_holds : MetaResidual := trivial\n")
        self.assertEqual(got, {"PubResidual": "discharged",
                               "MetaResidual": "discharged"})

    def test_named_local_instance_is_parsed(self):
        # `local instance` is used hundreds of times across ArkLib (e.g. the
        # `local instance ... : OracleInterface ...` clients); a named one must
        # join the declaration inventory instead of being silently dropped.
        folder = self.root / "ArkLib" / "Data"
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "A.lean").write_text(
            HEADER
            + "local instance fooInst : NeZero 2 := ⟨by decide⟩\n"
            + FOOTER,
            encoding="utf-8")
        decls, _, _ = self.census.collect(self.root)
        self.assertIn("fooInst", [d["name"] for d in decls])

    def test_public_structure_joins_prop_vocabulary(self):
        # A `public structure ... : Prop` is a proposition-valued type, so the
        # census must see it when it builds its Prop vocabulary.
        folder = self.root / "ArkLib" / "Data"
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "A.lean").write_text(
            HEADER
            + "public structure PubProp : Prop where\n"
            + "  val : True\n"
            + FOOTER,
            encoding="utf-8")
        decls, _, _ = self.census.collect(self.root)
        self.assertIn("PubProp", [d["name"] for d in decls])
        heads, _ = self.census.prop_vocabulary(decls)
        self.assertIn("PubProp", heads)


if __name__ == "__main__":
    unittest.main()
