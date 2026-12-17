/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.LocalIncidence
import ArkLib.Data.Polynomial.Differential.TaylorChartBaseChange

/-! # Short evaluation cuts on a finite set of regular Taylor jets

A site shared by every message can be used as one of the observations in
`PinnedTaylor.eval_affine`. Only the Taylor prefix complementary to these
observations has to be cleared of separant denominators.
-/
set_option autoImplicit false
namespace ProximityGap.PinnedJetCuts
open MvPolynomial PolynomialDifferential Finset
noncomputable section
variable {F : Type*} [Field F] {r k n A ν : ℕ}

/-- Upper bound per needed Taylor coefficient, including linear equations. -/
def unitCost (ν : ℕ) : ℕ := max 1 (2 * (ν - 1))

private theorem prefix_degree (Q : DifferentialPolynomial F r)
    (hd : jetTotalDegree Q ≤ ν) {l : ℕ} (hl : 0 < l) :
    rationalTaylorCutDegreeBound Q (2 * l - 1) ≤ l * unitCost ν := by
  unfold rationalTaylorCutDegreeBound unitCost
  have hh := Nat.mul_le_mul_left (2 * l - 1) (Nat.sub_le_sub_right hd 1)
  have hm := Nat.mul_le_mul_left l (le_max_right 1 (2 * (ν - 1)))
  have hmul : (2 * l - 1) * (ν - 1) + (ν - 1) = l * (2 * (ν - 1)) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2 * l)]
    ring
  have h1 := Nat.mul_le_mul_left l (le_max_left 1 (2 * (ν - 1)))
  by_cases hv : ν ≤ 1
  · rw [Nat.sub_eq_zero_of_le hv] at hh
    simp only [mul_zero] at hh
    omega
  · omega

/-- A cleared affine form in `l` initial coefficients. -/
def cut (ξ : F) (Q : DifferentialPolynomial F r) (l : ℕ) (a : Fin l → F) (c : F) :
    MvPolynomial (Fin (r + 1)) F :=
  (∑ j : Fin l, C (a j) * commonTaylorNumerator ξ Q (2 * l - 1) j.val) +
    C c * initialJetSeparant ξ Q ^ (2 * l - 1)

theorem cut_degree (ξ : F) (Q : DifferentialPolynomial F r)
    (hd : jetTotalDegree Q ≤ ν) {l : ℕ} (hl : 0 < l) (a : Fin l → F) (c : F) :
    (cut ξ Q l a c).totalDegree ≤ l * unitCost ν := by
  apply le_trans _ (prefix_degree Q hd hl)
  unfold cut
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact totalDegree_commonTaylorNumerator_le ξ Q (by omega)
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_pow _ _).trans
    exact (Nat.mul_le_mul_left _ (totalDegree_initialJetSeparant_le ξ Q)).trans
      (Nat.le_add_left _ 1)

theorem eval_cut (ξ : F) (Q : DifferentialPolynomial F r)
    (P : Polynomial F) (hsol : differentialSpecialization Q P = 0)
    (hsep : jetEvaluation (separant Q (Fin.last r)) ξ (polynomialJet ξ P) ≠ 0)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    {l : ℕ} (hl : l ≤ k) (a : Fin l → F) (c : F) :
    aeval (polynomialJet ξ P) (cut ξ Q l a c) = 0 ↔
      (∑ j : Fin l, a j * (Polynomial.taylor ξ P).coeff j.val) + c = 0 := by
  let S := aeval (polynomialJet ξ P) (initialJetSeparant ξ Q)
  have hs : S ≠ 0 := by simpa only [S, aeval_initialJetSeparant] using hsep
  have hterm (j : Fin l) :
      aeval (polynomialJet ξ P) (C (a j) * commonTaylorNumerator ξ Q (2 * l - 1) j.val) =
        S ^ (2 * l - 1) * (a j * (Polynomial.taylor ξ P).coeff j.val) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_self_apply,
      aeval_commonTaylorNumerator ξ Q _ (by omega) hs,
      rationalTaylorCoefficient_eq_solution ξ Q P hsol hsep j.val (fun i hi hi' =>
        hbin i hi (by omega))]
    unfold S
    ring
  unfold cut
  rw [map_add, map_sum]
  simp_rw [hterm]
  rw [← mul_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply, map_pow]
  change S ^ _ * _ + c * S ^ _ = 0 ↔ _
  rw [mul_comm c, ← mul_add, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]

#print axioms cut_degree
#print axioms eval_cut
end
end ProximityGap.PinnedJetCuts
