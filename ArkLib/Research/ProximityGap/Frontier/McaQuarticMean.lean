/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaLayerDiscriminant
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp

/-! # The centered quartic in the Newton comparison

Evaluating a quartic at the mean of its roots normally introduces
four powers of the leading coefficient in the denominator. The
leading term supplies one of those powers. Cancel it before
estimating the degree in the site variable. -/

set_option autoImplicit false
set_option warningAsError true
namespace ProximityGap.McaQuarticMean

open Finset Polynomial
open McaLayerDiscriminant (Fits)
noncomputable section
variable {F K : Type*} [Field F] [Field K] {D E : ℕ}

/-- The polynomial obtained after canceling the common leading coefficient. -/
def W (P : F[X][X]) : F[X] :=
  let a := P.coeff 4
  let b := P.coeff 3
  let c := P.coeff 2
  let d := P.coeff 1
  let e := P.coeff 0
  b ^ 4 - 4 * b ^ 4 + 16 * a * c * b ^ 2 - 64 * a ^ 2 * b * d + 256 * a ^ 3 * e

/-- Each of the five terms separately fits the same degree bound. -/
theorem degree_of_coeff (P : F[X][X])
    (ha : (P.coeff 4).natDegree ≤ E)
    (hb : (P.coeff 3).natDegree ≤ D + E)
    (hc : (P.coeff 2).natDegree ≤ 2 * D + E)
    (hd : (P.coeff 1).natDegree ≤ 3 * D + E)
    (he : (P.coeff 0).natDegree ≤ 4 * D + E) :
    (W P).natDegree ≤ 4 * D + 4 * E := by
  unfold W
  refine natDegree_add_le_of_degree_le ((natDegree_sub_le _ _).trans
    (max_le (natDegree_add_le_of_degree_le ((natDegree_sub_le _ _).trans
      (max_le ?_ ?_)) ?_) ?_)) ?_
  · exact (natDegree_pow_le_of_le 4 hb).trans (by omega)
  · exact (natDegree_mul_le_of_le (natDegree_ofNat 4).le
      (natDegree_pow_le_of_le 4 hb)).trans (by omega)
  · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_ofNat 16).le ha) hc)
      (natDegree_pow_le_of_le 2 hb)).trans (by omega)
  · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_ofNat 64).le (natDegree_pow_le_of_le 2 ha)) hb)
      hd).trans (by omega)
  · exact (natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_ofNat 256).le (natDegree_pow_le_of_le 3 ha))
      he).trans (by omega)

/-- The degree estimate in the weighted notation used for discriminants. -/
theorem degree {P : F[X][X]} (hw : Fits D (4 * D + E) P) :
    (W P).natDegree ≤ 4 * D + 4 * E := by
  have bound (i : ℕ) : (P.coeff i).natDegree ≤ 4 * D + E - D * i := by
    by_cases h : P.coeff i = 0
    · simp [h]
    · exact Nat.le_sub_of_add_le (hw i h)
  apply degree_of_coeff (D := D) (E := E)
  · exact (bound 4).trans (by omega)
  · exact (bound 3).trans (by omega)
  · exact (bound 2).trans (by omega)
  · exact (bound 1).trans (by omega)
  · exact (bound 0).trans (by omega)

/-- Evaluation commutes with every coefficient map preserving the
denominator. In particular this applies in a local splitting field. -/
theorem eval_mean (P : F[X][X]) (hp : P.natDegree = 4) (φ : F[X] →+* K)
    (h4 : (4 : K) ≠ 0) (ha : φ (P.coeff 4) ≠ 0) :
    φ (W P) = (4 * φ (P.coeff 4)) ^ 4 *
      (P.map φ).eval (-(φ (P.coeff 3)) / (4 * φ (P.coeff 4))) / φ (P.coeff 4) := by
  rw [eval_map, eval₂_eq_sum_range, hp]
  simp only [W, map_add, map_sub, map_mul, map_pow, map_ofNat, sum_range_succ,
    sum_range_zero, zero_add, pow_zero, mul_one]
  have h2 : (2 : K) ≠ 0 := by
    intro h
    exact h4 (by rw [show (4 : K) = 2 * 2 by ring, h, mul_zero])
  field_simp
  ring

/-- If the quartic has no rational root then its mean cannot be a root. -/
theorem ne_zero [Algebra F[X] K] [IsFractionRing F[X] K]
    (P : F[X][X]) (hp : P.natDegree = 4) (h4 : (4 : K) ≠ 0)
    (hroot : ∀ y : K, (P.map (algebraMap F[X] K)).eval y ≠ 0) :
    W P ≠ 0 := by
  have ha : algebraMap F[X] K (P.coeff 4) ≠ 0 := by
    rw [← hp, coeff_natDegree, Ne, IsFractionRing.to_map_eq_zero_iff]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  refine ne_zero_of_map (show algebraMap F[X] K (W P) ≠ 0 from ?_)
  rw [eval_mean P hp _ h4 ha]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero h4 ha)) (hroot _)) ha

/-- The floored contribution of the mean test at one site. -/
def meanCredit (D x : ℚ) : ℚ := 4 * D + (⌊D * (x - 2) / 2⌋ : ℤ)

/-- Local lower bounds on the order of W give the same global allowance
as the discriminant. Sites not using the mean estimate can take x = 0. -/
theorem credit_sum {P : F[X][X]} (hw : Fits D (4 * D + E) P)
    (sites : Finset F) (x : F → ℚ) (hD : 2 * D ≤ sites.card)
    (hx : ∀ y ∈ sites, x y ≤ ((W P).rootMultiplicity y : ℚ)) :
    ∑ y ∈ sites, meanCredit D (x y) ≤ (sites.card : ℚ) * (4 * D + E) := by
  have hs : ∑ y ∈ sites, x y ≤ 4 * (D : ℚ) + 4 * E := by
    apply (sum_le_sum hx).trans
    exact_mod_cast (sum_rootMultiplicity_le_natDegree (W := W P) sites).trans (degree hw)
  have hd : 2 * (D : ℚ) ≤ sites.card := by exact_mod_cast hD
  refine le_trans (sum_le_sum (s := sites) (fun y _ =>
    add_le_add_right (Int.floor_le ((D : ℚ) * (x y - 2) / 2)) (4 * D : ℚ))) ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← mul_sum, sum_sub_distrib]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℚ) D),
    mul_le_mul_of_nonneg_right hd (add_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg E))]

/-- The fixed four-to-one mixture in the quartic terminal test. The two
corrections are floored separately before rounding down their average. -/
def blend (D L x : ℚ) : ℚ :=
  (⌊(4 * McaNestedDiscriminants.credit D 4 (D / 3) L + meanCredit D x) / 5⌋ : ℤ)

/-- Combining the actual discriminant degree and the mean degree keeps
the original weight budget, given lower orders at each site. -/
theorem blend_sum {P : F[X][X]} (hp : P.natDegree = 4) (hw : Fits D (4 * D + E) P)
    (sites : Finset F) (L x : F → ℚ) (hD : 2 * D ≤ sites.card)
    (hL : ∀ y ∈ sites, L y ≤ (P.discr.rootMultiplicity y : ℚ))
    (hx : ∀ y ∈ sites, x y ≤ ((W P).rootMultiplicity y : ℚ)) :
    ∑ y ∈ sites, blend D (L y) (x y) ≤ (sites.card : ℚ) * (4 * D + E) := by
  have hd : 2 * (D : ℚ) ≤ sites.card := by exact_mod_cast hD
  have hl : ∑ y ∈ sites, L y ≤ (P.discr.natDegree : ℚ) := by
    apply (sum_le_sum hL).trans
    exact_mod_cast (sum_rootMultiplicity_le_natDegree (W := P.discr) sites)
  have hdg := McaLayerDiscriminant.degree hw (by omega)
  rw [hp] at hdg
  push_cast at hdg
  have h₀ := McaNestedDiscriminants.credit_sum sites D (4 * D + E) (D / 3) 4 L hd
    (by push_cast; exact le_add_of_nonneg_right (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    (by push_cast; linarith only [hd])
    (by push_cast; exact hl.trans hdg)
  have h₁ := credit_sum hw sites x hD hx
  unfold blend
  refine (sum_le_sum (s := sites) (fun y _ => Int.floor_le _)).trans ?_
  rw [← sum_div, sum_add_distrib, ← mul_sum]
  linarith only [h₀, h₁]

#print axioms degree
#print axioms eval_mean
#print axioms ne_zero
#print axioms credit_sum
#print axioms blend_sum

end
end ProximityGap.McaQuarticMean
