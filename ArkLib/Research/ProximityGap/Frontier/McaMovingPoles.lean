/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Elimination at a pair of moving poles

The normalized square of the two evaluations is a product invariant under
inversion. Its duplication rule reduces even indices to primitive indices.
After fixing the product and the constant coefficient of a monic locator,
the residual linear factor gives a quadratic equation for a challenge.
-/

set_option autoImplicit false
namespace ProximityGap.McaMovingPoles
open Finset Polynomial

variable {F I : Type*} [Field F]

/-- An inversion-invariant chord product. -/
def chord (x : F) : F := (1-x^2) * (1-(x⁻¹)^2)

theorem chord_inv (x : F) : chord x⁻¹ = chord x := by
  simp only [chord, inv_inv, mul_comm]

/-- Split the index in two before folding by inversion. -/
theorem double (i x : F) (hi : i^2 = -1) : chord (x^2) = chord x * chord (i*x) := by
  have hj : (i⁻¹)^2 = -1 := by rw [inv_pow, hi]; simp
  simp only [chord, mul_inv_rev, mul_pow, hi, hj, ← inv_pow]
  ring

/-- Only a sign remains once the chord product and the root product
are known. The two products on the left are the two pole evaluations. -/
theorem squared (S : Finset F) (hn : ∀ x ∈ S, x ≠ 0) :
    ((∏ x ∈ S, (1-x)) * ∏ x ∈ S, (-1-x))^2 =
      (-1:F)^S.card * (∏ x ∈ S, x)^2 * ∏ x ∈ S, chord x := by
  have single (x : F) (h : x ≠ 0) :
      ((1-x)*(-1-x))^2 = (-1)*x^2*chord x := by
    unfold chord
    field_simp
    ring
  calc
    _ = ∏ x ∈ S, ((1-x)*(-1-x))^2 := by rw [prod_pow, prod_mul_distrib]
    _ = ∏ x ∈ S, (-1)*x^2*chord x := prod_congr rfl fun x hx => single x (hn x hx)
    _ = _ := by rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_pow]

/-- The discrepancy is a monic locator times a linear polynomial with
leading coefficient `a` and constant coefficient `r`. -/
theorem eliminate (z a r v b c l₁ l₂ : F)
    (hv : v = -z*r) (hb : b = l₁*(a+r)) (hc : c = l₂*(-a+r)) :
    z^2*b*c = l₁*l₂*(v^2-z^2*a^2) := by
  rw [hv, hb, hc]
  ring

/-- The coefficient profiles yielding an identity in the parameter
must be counted separately. -/
theorem isolated [DecidableEq F] (T : Finset F) (A : Finset I) (p : I → F[X])
    (nonzero : ∀ i ∈ A, p i ≠ 0)
    (quadratic : ∀ i ∈ A, (p i).natDegree ≤ 2)
    (cover : ∀ t ∈ T, ∃ i ∈ A, (p i).eval t = 0) :
    T.card ≤ A.card * 2 := by
  classical
  let roots (i : I) := T.filter fun t => (p i).eval t = 0
  have hs : T ⊆ A.biUnion roots := by
    intro t ht
    obtain ⟨i, hi, he⟩ := cover t ht
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨ht, he⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro i hi
  refine le_trans ?_ (quadratic i hi)
  exact card_le_degree_of_subset_roots
    (fun x hx => (mem_roots (nonzero i hi)).mpr (mem_filter.mp hx).2)

/-- The larger of the canceled-pole and two-active-pole estimates
at 240 additional hits is strictly below the BLS budget. -/
theorem budget (isolatedCount other : ℕ)
    (hi : isolatedCount ≤ 4 * 256 * 2155615762788610795634894015020657)
    (ho : other ≤ 4194304^2 + 4 * 2155615762788610795634894015020657 *
          (4194304 / 240) + 4 ∨
      other ≤ 2 * (4 * 5^31 * 3^32 + 4 * 2^120 + 8 * 2^85 * 2^30) + 260) :
    isolatedCount + other < 154095187621958656428822154526901524485 := by
  omega

#print axioms double
#print axioms squared
#print axioms eliminate
#print axioms isolated
#print axioms budget
end ProximityGap.McaMovingPoles
