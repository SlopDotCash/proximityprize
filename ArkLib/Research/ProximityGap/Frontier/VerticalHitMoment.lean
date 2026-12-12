/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical contact and hit moments at quarter rate

A fixed subset of sites can receive a signed excess of hit mass. Centering
at one half makes its cost a scalar product with a vector of signs.
-/

namespace ProximityGap.VerticalHitMoment

open Finset

variable {ι : Type*}

/-- The subset can be chosen after the weights are known. -/
theorem subset_bound (sites H : Finset ι) (p : ι → ℝ) {A Q : ℝ}
    (hH : H ⊆ sites) (ha : (∑ i ∈ sites, p i) = A)
    (hq : (∑ i ∈ sites, p i ^ 2) ≤ Q) :
    (∑ i ∈ H, (2 * p i - 1)) ≤ A - (sites.card : ℝ) / 2 +
      Real.sqrt ((sites.card : ℝ) * (Q - A + (sites.card : ℝ) / 4)) := by
  classical
  let s (i : ι) : ℝ := if i ∈ H then 1 else -1
  let z (i : ι) := p i - 1 / 2
  have hs : (∑ i ∈ sites, s i ^ 2) = (sites.card : ℝ) := by
    have h (i : ι) : s i ^ 2 = 1 := by simp [s, apply_ite (· ^ 2)]
    simp [h]
  have hz : (∑ i ∈ sites, z i ^ 2) ≤ Q - A + (sites.card : ℝ) / 4 := by
    have h (i : ι) : z i ^ 2 = p i ^ 2 - p i + 1 / 4 := by unfold z; ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ha, sum_const, nsmul_eq_mul]
    linarith
  have hsign (i : ι) :
      s i * z i = (if i ∈ H then 2 * p i - 1 else 0) - z i := by
    unfold s z
    split <;> ring
  have he : (∑ i ∈ sites, s i * z i) =
      (∑ i ∈ H, (2 * p i - 1)) - (A - (sites.card : ℝ) / 2) := by
    simp only [hsign, sum_sub_distrib, ← sum_filter]
    have hf : sites.filter (· ∈ H) = H := by
      ext i
      simp only [mem_filter, and_iff_right_of_imp (show i ∈ H → i ∈ sites from fun h => hH h)]
    rw [hf]
    simp [z, sum_sub_distrib, ha, div_eq_mul_inv]
  have hcs := sum_mul_sq_le_sq_mul_sq sites s z
  rw [hs, he] at hcs
  rw [add_comm, ← sub_le_iff_le_add]
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left hz (by positivity)))

/-- At the sponsor parameters the signed excess fits the third variation allowance. -/
theorem quarter_three (sites H : Finset ι) (p : ι → ℝ) {A : ℝ}
    (hn : sites.card = 2 ^ 30) (hH : H ⊆ sites)
    (hlo : 474300000 ≤ A) (hhi : A ≤ 474345000)
    (ha : (∑ i ∈ sites, p i) = A)
    (hq : (∑ i ∈ sites, p i ^ 2) ≤ 200461 * (sites.card : ℝ) / 1000000) :
    (∑ i ∈ H, (2 * p i - 1)) < 2 * (2 ^ 28 - 1) - A - 405000 - 7 := by
  have h := subset_bound sites H p hH ha hq
  rw [hn] at h
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  apply h.trans_lt
  rw [add_comm, ← lt_sub_iff_add_lt]
  apply (Real.sqrt_lt' (by linarith : 0 < 2 * ((2:ℝ) ^ 28 - 1) - A - 405000 - 7 -
    (A - 2 ^ 30 / 2))).mpr
  linarith only [hlo, hhi, sq_nonneg (474345000 - A)]

/-- One quadratic majorant for both higher variations. The multipliers switch
at the two slopes where the maximizing contact changes. -/
theorem majorant {p g h : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : g ≤ 34)
    (hh : 0 ≤ h) (h₁ : g - 12 ≤ h) (h₂ : g - 9 ≤ 2 * h) :
    p * g ≤ 32 / 5 - 26 * p + 40 * p ^ 2 +
      3 / 5 * (p * (g - 4) + (1 - p) * h) := by
  rcases le_total (7 * p) 3 with ha | ha
  · linarith only [mul_le_mul_of_nonneg_left h₂ hp,
      mul_le_mul_of_nonneg_right ha hh, sq_nonneg (p - 2 / 5)]
  rcases le_total (5 * p) 3 with hb | hb
  · linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha),
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hb), sq_nonneg (p - 181 / 400)]
  · linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hb), sq_nonneg (p - 69 / 100)]

/-- At variation five the conversion to variation four costs only A minus D
in the contact budget. The weaker hypothesis m + r ≤ 12 suffices throughout. -/
theorem quarter_higher (sites : Finset ι) (p g h : ι → ℝ) {A e r m : ℝ}
    (hn : sites.card = 2 ^ 30) (hlo : 474300000 ≤ A)
    (ha : (∑ i ∈ sites, p i) = A)
    (hq : (∑ i ∈ sites, p i ^ 2) ≤ 200461 * (sites.card : ℝ) / 1000000)
    (he : 0 ≤ e) (hr : r = 4 ∨ r = 5) (hm : m + r ≤ 12)
    (hp : ∀ i ∈ sites, 0 ≤ p i) (hp' : ∀ i ∈ sites, p i ≤ 1)
    (hg : ∀ i ∈ sites, g i ≤ 34) (hh : ∀ i ∈ sites, 0 ≤ h i)
    (h₁ : ∀ i ∈ sites, g i - m - r ≤ h i)
    (h₂ : ∀ i ∈ sites, (g i - m - r + 3) / 2 ≤ h i)
    (hc : (∑ i ∈ sites, (p i * (g i - r) + (1 - p i) * h i)) ≤
      (23 - r) * (2 ^ 28 - 1) + e) :
    (∑ i ∈ sites, p i * g i) < 22 * (2 ^ 28 - 1) + A - 7 - 405000 + e := by
  have hs := sum_le_sum (s := sites) fun i hi =>
    majorant (hp i hi) (hp' i hi) (hg i hi) (hh i hi)
      (by linarith only [hm, h₁ i hi]) (by linarith only [hm, h₂ i hi])
  simp only [mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    sum_const, nsmul_eq_mul, ha, hn] at hs hc
  simp only [hn, Nat.cast_pow, Nat.cast_ofNat] at hq hs
  rcases hr with hr | hr <;> subst r <;> linarith only [hs, hc, hq, he, hlo]

#print axioms subset_bound
#print axioms quarter_three
#print axioms majorant
#print axioms quarter_higher

end ProximityGap.VerticalHitMoment
