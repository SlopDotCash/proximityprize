"""A residual under a leading ∃/Σ/let binder is not a conclusion atom.

`conclusion_atoms` split the result on depth-0 connectives before
checking for a leading binder, and `scope_limit` only stops at a
binder after position 0 (and never at Σ/Σ'/let).  So the ∧/→ inside
an ∃ body was treated as top-level:

* `∃ n : Nat, True ∧ FooResidual` emitted a plain FooResidual atom
  with no binders or premises, discharging the residual from a
  theorem that proves it only for some n;
* `∃ n : Nat, n = n → FooResidual` recorded a conditional provider
  on the premise text `∃ n : Nat, n = n`;
* Σ/Σ' and `let` bodies had the same hole, and a Σ after a conjunct
  (`FooResidual ∧ Σ n, n = n → True`) lost the FooResidual conjunct
  to the arrow split inside the Σ body.

A leading ∃/Σ/λ/fun/let now classifies the whole result as `other`
before any connective split, and `scope_limit` stops at Σ/Σ'/let
mid-result like it already did at ∀/∃/fun/λ.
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

FOO = "def FooResidual : Prop := True\n"


def atom_kinds(result):
    return [(a["kind"], a["text"]) for a in rc.conclusion_atoms(result)]


class ExistentialConclusionAtoms(unittest.TestCase):
    def test_exists_body_conjunction_is_not_split(self):
        self.assertEqual(
            atom_kinds("∃ n : Nat, True ∧ FooResidual"),
            [("other", "∃ n : Nat, True ∧ FooResidual")],
        )

    def test_exists_body_arrow_is_not_split(self):
        self.assertEqual(
            atom_kinds("∃ n : Nat, n = n → FooResidual"),
            [("other", "∃ n : Nat, n = n → FooResidual")],
        )

    def test_sigma_body_conjunction_is_not_split(self):
        self.assertEqual(
            atom_kinds("Σ n : Nat, True ∧ FooResidual"),
            [("other", "Σ n : Nat, True ∧ FooResidual")],
        )

    def test_exists_under_forall_prefix(self):
        self.assertEqual(
            atom_kinds("∀ x : Nat, ∃ y : Nat, True ∧ FooResidual"),
            [("other", "∃ y : Nat, True ∧ FooResidual")],
        )

    def test_sigma_after_conjunct_keeps_left_atom(self):
        kinds = atom_kinds("FooResidual ∧ Σ n : Nat, n = n → True")
        self.assertEqual(kinds[0], ("atom", "FooResidual"))
        self.assertEqual(kinds[1][0], "other")

    def test_plain_forall_provider_control(self):
        self.assertEqual(
            atom_kinds("∀ n : Nat, FooResidual"), [("atom", "FooResidual")]
        )

    def test_exists_tail_control(self):
        kinds = atom_kinds("FooResidual ∧ ∃ n, n = n → True")
        self.assertEqual(kinds[0], ("atom", "FooResidual"))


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


class ExistentialConclusionCensus(CensusCase):
    def test_exists_conjunction_does_not_discharge(self):
        src = FOO + (
            "theorem foo_exists : ∃ n : Nat, True ∧ FooResidual := "
            "⟨0, trivial, trivial⟩\n"
        )
        row = self.row(src)
        self.assertEqual(row["providers"], [])
        self.assertEqual(row["status"], "open")

    def test_exists_implication_is_not_a_conditional_provider(self):
        src = FOO + (
            "theorem foo_exists_imp : ∃ n : Nat, n = n → FooResidual := "
            "⟨0, fun _ => trivial⟩\n"
        )
        row = self.row(src)
        self.assertEqual(row["providers"], [])
        self.assertEqual(row["status"], "open")

    def test_sigma_conjunction_does_not_discharge(self):
        src = FOO + (
            "theorem foo_sigma : Σ n : Nat, True ∧ FooResidual := "
            "⟨0, trivial, trivial⟩\n"
        )
        row = self.row(src)
        self.assertEqual(row["providers"], [])
        self.assertEqual(row["status"], "open")

    def test_exists_under_forall_does_not_discharge(self):
        src = FOO + (
            "theorem foo_forall_exists : "
            "∀ x : Nat, ∃ y : Nat, True ∧ FooResidual := "
            "fun _ => ⟨0, trivial, trivial⟩\n"
        )
        row = self.row(src)
        self.assertEqual(row["providers"], [])
        self.assertEqual(row["status"], "open")

    def test_sigma_tail_still_discharges_left_conjunct(self):
        src = FOO + (
            "theorem foo_and_sigma : "
            "FooResidual ∧ Σ n : Nat, n = n → True := "
            "⟨trivial, 0, fun _ => trivial⟩\n"
        )
        row = self.row(src)
        self.assertEqual(len(row["providers"]), 1)
        self.assertEqual(row["providers"][0]["verdict"], "uniform")
        self.assertEqual(row["status"], "discharged")

    def test_exists_tail_control_discharges(self):
        src = FOO + (
            "theorem foo_and_exists : "
            "FooResidual ∧ ∃ n, n = n → True := "
            "⟨trivial, 0, fun _ => trivial⟩\n"
        )
        row = self.row(src)
        self.assertEqual(row["status"], "discharged")

    def test_plain_forall_control_discharges(self):
        src = FOO + (
            "theorem foo_forall : ∀ n : Nat, FooResidual := fun _ => trivial\n"
        )
        row = self.row(src)
        self.assertEqual(row["status"], "discharged")


if __name__ == "__main__":
    unittest.main()
