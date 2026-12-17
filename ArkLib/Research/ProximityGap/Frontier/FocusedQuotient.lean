/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.MvPolynomial.WeightedDegree.Products
import ArkLib.ToMathlib.MvPolynomial.OptionWeightedDegree
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The quotient rank bound for the focused tests

The grid variable is `none`. A coefficient map from F[X] to K moves
it into the coefficient field before taking the span. The shift power
and the monomial box are common to a deficit level. The dimension
bound only needs divisibility of the original generators.
-/

set_option autoImplicit false

namespace ProximityGap.FocusedGradeBudget

open MvPolynomial
noncomputable section
variable {σ F K : Type*} [Field F] [Field K]

/-- Every quotient monomial respects all natural weighted degree shifts
simultaneously, including weights that vanish on the grid variable. -/
theorem quotientCuts {H Q : MvPolynomial (Option σ) F} (hH : H ≠ 0)
    (l : ℕ) {e : Option σ →₀ ℕ} (he : e ∈ Q.support) (w : Option σ → ℕ) :
    l * weightedTotalDegree w H + Finsupp.weight w e ≤
      weightedTotalDegree w (H ^ l * Q) := by
  have hQ : Q ≠ 0 := by
    intro h
    simp [h] at he
  have hp : weightedTotalDegree w (H ^ l) = l * weightedTotalDegree w H := by
    simpa using weightedTotalDegree_prod w (Finset.range l) (fun _ => H) (fun _ _ => hH)
  rw [weightedTotalDegree_mul w _ _ (pow_ne_zero l hH) hQ, hp]
  exact Nat.add_le_add_left (le_weightedTotalDegree w he) _

/-- Coefficient extension used for the deficit filtration. -/
def jets (φ : Polynomial F →+* K) :
    MvPolynomial (Option σ) F →+* MvPolynomial σ K :=
  (MvPolynomial.map φ).comp (optionEquivRight F σ).toRingHom

/-- The span is over the coefficient field, even for an infinite source. -/
def deficitSpace (φ : Polynomial F →+* K) (source : Set (MvPolynomial (Option σ) F)) :
    Submodule K (MvPolynomial σ K) :=
  Submodule.span K (jets φ '' source)

/-- The dimension of the deficit space is at most the number of projected
exponents allowed by the shifted weight inequalities. No separate bound
on the number of grid exponents is needed. -/
theorem quotientRank (φ : Polynomial F →+* K)
    {H : MvPolynomial (Option σ) F} (hH : H ≠ 0)
    {source : Set (MvPolynomial (Option σ) F)} {l : ℕ} {box : Finset (σ →₀ ℕ)}
    (divides : ∀ P ∈ source, H ^ l ∣ P)
    (cover : ∀ P ∈ source, ∀ e : Option σ →₀ ℕ,
      (∀ w : Option σ → ℕ, l * weightedTotalDegree w H + Finsupp.weight w e ≤
        weightedTotalDegree w P) → e.some ∈ box) :
    Module.finrank K (deficitSpace φ source) ≤ box.card := by
  classical
  let v : (σ →₀ ℕ) → MvPolynomial σ K :=
    fun d => jets φ (H ^ l) * monomial d 1
  let T := Submodule.span K (↑(box.image v) : Set (MvPolynomial σ K))
  have hle : deficitSpace φ source ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨Q, rfl⟩ := divides P hP
    rw [map_mul, Q.as_sum, map_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    have hmem := cover _ hP e (quotientCuts hH l he)
    have hv : v e.some ∈ T :=
      Submodule.subset_span (Finset.mem_image.mpr ⟨e.some, hmem, rfl⟩)
    have hj : jets φ (monomial e (Q.coeff e)) =
        monomial e.some (φ (Polynomial.monomial (e none) (Q.coeff e))) := by
      change MvPolynomial.map φ (optionEquivRight F σ (monomial e (Q.coeff e))) = _
      rw [optionEquivRight_monomial, map_monomial]
    rw [hj]
    have hs := T.smul_mem (φ (Polynomial.monomial (e none) (Q.coeff e))) hv
    simpa only [v, ← mul_smul_comm, MvPolynomial.smul_monomial, smul_eq_mul, mul_one] using hs
  exact (Submodule.finrank_mono hle).trans
    ((finrank_span_finset_le_card (R := K) (box.image v)).trans Finset.card_image_le)

#print axioms quotientCuts
#print axioms quotientRank

end
end ProximityGap.FocusedGradeBudget
