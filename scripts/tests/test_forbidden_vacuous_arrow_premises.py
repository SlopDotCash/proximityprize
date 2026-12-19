"""An implication premise does not save a vacuous `True` statement.

`∀ _ : Nat, True` is already rejected as a placebo because it is proved
by introducing the binders and closing with `trivial`. The same proof
closes `Nat → True` and its Pi spelling `(x : Nat) → True` whatever the
premise, and `True ∨ P` is closed by injecting the `True` side, so
those spellings are the same laundering pattern. A premise binder that
binds the name `True` (`(True : Prop) → True`) is a real proposition
about that variable and stays clean, as do statements whose body is not
vacuous (`Nat → P`, `P ∧ True`, `P ↔ True`).
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "forbidden_tokens.py"


def run_precheck(source: str) -> subprocess.CompletedProcess:
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Probe.lean"
        path.write_text(source, encoding="utf-8")
        env = {**os.environ, "PYTHONIOENCODING": "utf-8"}
        return subprocess.run([sys.executable, str(SCRIPT), str(path)],
                              capture_output=True, text=True, encoding="utf-8",
                              env=env)


class ForbiddenVacuousArrowPremises(unittest.TestCase):
    def assert_rejected(self, source: str):
        result = run_precheck(source)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def assert_clean(self, source: str):
        result = run_precheck(source)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_arrow_premise_placebos_are_rejected(self):
        self.assert_rejected(
            "theorem foo_residual : Nat → True := fun _ => trivial\n")
        self.assert_rejected(
            "theorem foo_residual : (x : Nat) → True := fun _ => trivial\n")
        self.assert_rejected(
            "theorem foo_residual : P → True := fun _ => trivial\n")
        self.assert_rejected(
            "def bar_residual : (f : Nat → Nat) → True := fun _ => trivial\n")

    def test_disjunction_with_vacuous_side_is_rejected(self):
        self.assert_rejected(
            "theorem foo_residual : True ∨ Nat := Or.inl trivial\n")
        self.assert_rejected(
            "theorem foo_residual : Nat → True ∨ P := fun _ => Or.inl trivial\n")

    def test_root_true_body_survives_a_true_binder(self):
        # The binder rebinds the bare spelling only; `_root_.True` still
        # names the builtin, so the Pi statement proves nothing.
        self.assert_rejected(
            "theorem foo_residual : (True : Prop) → _root_.True := fun _ => trivial\n")

    def test_true_binder_premise_stays_clean(self):
        self.assert_clean(
            "theorem t : (True : Prop) → True → True := fun _ h => h\n")

    def test_non_vacuous_bodies_stay_clean(self):
        self.assert_clean(
            "def P : Prop := False\n"
            "theorem t : Nat → True ∧ P → P := fun _ h => h.2\n")
        self.assert_clean(
            "def P : Prop := False\n"
            "theorem t : P → P := fun h => h\n")
        self.assert_clean(
            "def P : Prop := False\n"
            "theorem t : (True ∨ Nat) → P → P := fun _ h => h\n")


if __name__ == "__main__":
    unittest.main()
