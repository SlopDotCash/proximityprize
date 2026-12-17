/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted hit moments from a two-scale discriminant budget

Blend the two local contact bounds and center the first multiplicity at
one half. The discriminant cost then controls the squared length of the
two centered coordinates. Only the hit weights need to be nonnegative.
-/

namespace ProximityGap.HitMomentDiscriminant

open Finset

variable {ι R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Squared length bound after projecting onto the direction (1, θ). -/
theorem centered_cost (sites : Finset ι) (b y : ι → R) {C : R} (θ : R)
    (hc : (∑ i ∈ sites, (b i * (b i - 1) + y i ^ 2)) ≤ C) :
    (∑ i ∈ sites, (b i - 1 / 2 + θ * y i) ^ 2) ≤
      (1 + θ ^ 2) * ((sites.card : R) / 4 + C) := by
  have hl (i : ι) (_ : i ∈ sites) :
      (b i - 1 / 2 + θ * y i) ^ 2 ≤
      (1 + θ ^ 2) * (1 / 4 + (b i * (b i - 1) + y i ^ 2)) := by
    linarith only [sq_nonneg (θ * (b i - 1 / 2) - y i)]
  have hs := sum_le_sum hl
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add_right hc _) (by positivity))

/-- Averaging both contact bounds leaves one scalar product. -/
theorem blend (sites : Finset ι) (p b y g : ι → R) {A r h θ : R}
    (hp : ∀ i ∈ sites, 0 ≤ p i) (ha : (∑ i ∈ sites, p i) = A)
    (hg : ∀ i ∈ sites, g i ≤ r + b i)
    (hg' : ∀ i ∈ sites, g i ≤ r - h + b i + y i)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (∑ i ∈ sites, p i * g i) - (r + 1 / 2 - θ * h) * A ≤
      ∑ i ∈ sites, p i * (b i - 1 / 2 + θ * y i) := by
  rw [← ha, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hl : g i - (r + 1 / 2 - θ * h) ≤ b i - 1 / 2 + θ * y i := by
    linarith only [mul_le_mul_of_nonneg_left (hg i hi) (sub_nonneg.mpr hθ'),
      mul_le_mul_of_nonneg_left (hg' i hi) hθ]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl (hp i hi))

/-- Division-free in the budgets. Only the positive excess above the
baseline is squared, as the contact estimates are upper bounds. -/
theorem moment_sq (sites : Finset ι) (p b y g : ι → R) {A Q C r h θ : R}
    (hp : ∀ i ∈ sites, 0 ≤ p i) (ha : (∑ i ∈ sites, p i) = A)
    (hq : (∑ i ∈ sites, p i ^ 2) ≤ Q)
    (hc : (∑ i ∈ sites, (b i * (b i - 1) + y i ^ 2)) ≤ C)
    (hg : ∀ i ∈ sites, g i ≤ r + b i)
    (hg' : ∀ i ∈ sites, g i ≤ r - h + b i + y i)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (max 0 ((∑ i ∈ sites, p i * g i) - (r + 1 / 2 - θ * h) * A)) ^ 2 ≤
      Q * (1 + θ ^ 2) * ((sites.card : R) / 4 + C) := by
  let z (i : ι) := b i - 1 / 2 + θ * y i
  have hsub : (∑ i ∈ sites, p i * g i) - (r + 1 / 2 - θ * h) * A ≤
      ∑ i ∈ sites, p i * z i := blend sites p b y g hp ha hg hg' hθ hθ'
  have hQ : 0 ≤ Q := (sum_nonneg fun _ _ => sq_nonneg _).trans hq
  calc
    _ ≤ |∑ i ∈ sites, p i * z i| ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _)
        (max_le (abs_nonneg _) (hsub.trans (le_abs_self _))) _
    _ = (∑ i ∈ sites, p i * z i) ^ 2 := sq_abs _
    _ ≤ (∑ i ∈ sites, p i ^ 2) * ∑ i ∈ sites, z i ^ 2 :=
      sum_mul_sq_le_sq_mul_sq sites p z
    _ ≤ Q * ((1 + θ ^ 2) * ((sites.card : R) / 4 + C)) :=
      mul_le_mul hq (centered_cost sites b y θ hc) (sum_nonneg fun _ _ => sq_nonneg _) hQ
    _ = _ := (mul_assoc _ _ _).symm

/-- The real square-root estimate, including a zero second moment. -/
theorem moment_bound (sites : Finset ι) (p b y g : ι → ℝ) {A Q C r h θ : ℝ}
    (hp : ∀ i ∈ sites, 0 ≤ p i) (ha : (∑ i ∈ sites, p i) = A)
    (hq : (∑ i ∈ sites, p i ^ 2) ≤ Q)
    (hc : (∑ i ∈ sites, (b i * (b i - 1) + y i ^ 2)) ≤ C)
    (hg : ∀ i ∈ sites, g i ≤ r + b i)
    (hg' : ∀ i ∈ sites, g i ≤ r - h + b i + y i)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (∑ i ∈ sites, p i * g i) ≤ (r + 1 / 2 - θ * h) * A +
      Real.sqrt (Q * (1 + θ ^ 2) * ((sites.card : ℝ) / 4 + C)) := by
  rw [add_comm, ← sub_le_iff_le_add]
  exact (le_max_right _ _).trans (Real.le_sqrt_of_sq_le
    (moment_sq sites p b y g hp ha hq hc hg hg' hθ hθ'))

/-- Young's inequality with parameter t. For positive t divide by 2t
to obtain the additive charge tQ/2 + (1+θ²)(n/4+C)/(2t). -/
theorem young_bound (sites : Finset ι) (p b y g : ι → R) {A Q C r h θ t : R}
    (hp : ∀ i ∈ sites, 0 ≤ p i) (ha : (∑ i ∈ sites, p i) = A)
    (hq : (∑ i ∈ sites, p i ^ 2) ≤ Q)
    (hc : (∑ i ∈ sites, (b i * (b i - 1) + y i ^ 2)) ≤ C)
    (hg : ∀ i ∈ sites, g i ≤ r + b i)
    (hg' : ∀ i ∈ sites, g i ≤ r - h + b i + y i)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ht : 0 ≤ t) :
    2 * t * ((∑ i ∈ sites, p i * g i) - (r + 1 / 2 - θ * h) * A) ≤
      t ^ 2 * Q + (1 + θ ^ 2) * ((sites.card : R) / 4 + C) := by
  let z (i : ι) := b i - 1 / 2 + θ * y i
  have hl (i : ι) (_ : i ∈ sites) :
      2 * t * (p i * z i) ≤ t ^ 2 * p i ^ 2 + z i ^ 2 := by
    linarith only [sq_nonneg (t * p i - z i)]
  have hs := sum_le_sum hl
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  exact (mul_le_mul_of_nonneg_left (blend sites p b y g hp ha hg hg' hθ hθ')
    (by positivity : 0 ≤ 2 * t)).trans (hs.trans (add_le_add
      (mul_le_mul_of_nonneg_left hq (sq_nonneg t)) (centered_cost sites b y θ hc)))

#print axioms centered_cost
#print axioms blend
#print axioms moment_sq
#print axioms moment_bound
#print axioms young_bound

end ProximityGap.HitMomentDiscriminant
