/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.JointJetResultantDegree

/-! # All support budgets descend together

The last nonzero formal derivative removes its actual top exponent times
its weight. This applies simultaneously to every nonnegative jet weighting,
not only to total degree and affine index combinations.
-/
set_option autoImplicit false
namespace ProximityGap.SupportBudgetDescent
open MvPolynomial PolynomialDifferential JointJetResultantDegree
noncomputable section
variable {F : Type*} [Field F] {r : ℕ}

theorem iterate_weight (Q : DifferentialPolynomial F r)
    (w : JetVariable r → ℕ) (i : ℕ) :
    (jetDerivative Q (Fin.last r) i).weightedTotalDegree w ≤
      Q.weightedTotalDegree w - i * w (some (Fin.last r)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [jetDerivative_succ]
    apply (weightedTotalDegree_pderiv_le_sub w (some (Fin.last r)) _).trans
    apply (Nat.sub_le_sub_right ih _).trans
    rw [Nat.sub_sub, Nat.succ_mul]

/-- One nonzero lower equation retains every weighted budget simultaneously.
The exponent is the actual top degree, including zero. -/
theorem lower_tail (Q : DifferentialPolynomial F (r + 1)) (hQ : Q ≠ 0)
    (hcast : JetDegreeCastsNeZero Q (Fin.last (r + 1))) :
    ∃ q : DifferentialPolynomial F r, q ≠ 0 ∧
      (∀ w : ℕ → ℕ, q.weightedTotalDegree (jetWeight w) ≤
        Q.weightedTotalDegree (jetWeight w) -
          jetDegree Q (Fin.last (r + 1)) * w (r + 1)) ∧
      ∀ P, differentialSpecialization q P =
        differentialSpecialization (derivativeDescent Q (Fin.last (r + 1))) P := by
  let D := derivativeDescent Q (Fin.last (r + 1))
  obtain ⟨hn, hw, hs⟩ := inactive_coefficient D
    (derivativeDescent_ne_zero hQ _ hcast) (jetDegree_derivativeDescent_eq_zero Q _)
  refine ⟨_, hn, ?_, hs⟩
  intro w
  exact (hw w).trans (iterate_weight Q (jetWeight w) _)

/-- Every positive lower bound on the jet weights converts a support grade
into an ordinary degree cap. -/
theorem degree_le_div (Q : DifferentialPolynomial F r) (w : ℕ → ℕ)
    {u J : ℕ} (hu : 0 < u) (hw : ∀ i, u ≤ w i)
    (hJ : Q.weightedTotalDegree (jetWeight w) ≤ J) :
    jetTotalDegree Q ≤ J / u := by
  apply Finset.sup_le
  intro m hm
  apply (Nat.le_div_iff_mul_le hu).mpr
  apply le_trans _ ((le_weightedTotalDegree (jetWeight w) hm).trans hJ)
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  cases i with
  | none => simp [jetDegreeWeight, jetWeight]
  | some i =>
    simp only [jetDegreeWeight, jetWeight, mul_one]
    exact Nat.mul_le_mul_left _ (hw i)

#print axioms degree_le_div
#print axioms iterate_weight
#print axioms lower_tail
end
end ProximityGap.SupportBudgetDescent
