/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Signed total-degree caps in a quotient width sum

The first theorem bounds the actual finite coefficient-width difference,
including truncation at zero. The second permits a fixed subset of steps
to use a degree cap and all other steps to use a width cap. The correction
is signed; it need not be nonnegative. Geometric interpolation, local ranks,
and production numerical comparisons are not formalized in this file.
-/

namespace ProximityGap.PrizeCurves

open Finset

/-- The extra coefficient dimensions when the strict cutoff grows by `gap`. -/
def coefficientBand (cut gap weight degree t : ℕ) : ℕ :=
  (cut + gap + weight - degree * t) - (cut + weight - degree * t)

/-- No monomial gains more than the cutoff increment. -/
theorem coefficientBand_le (cut gap weight degree t : ℕ) :
    coefficientBand cut gap weight degree t ≤ gap := by
  unfold coefficientBand
  omega

/-- Beyond the larger cutoff both coefficient spaces are zero. -/
theorem coefficientBand_zero (cut gap weight degree t : ℕ)
    (h : cut + gap + weight ≤ degree * t) :
    coefficientBand cut gap weight degree t = 0 := by
  unfold coefficientBand
  omega

/-- Both the total-degree cap and the width cap constrain the same sum.
`cap` can be the integer floor of the strict positive-width threshold. -/
theorem coefficient_band_sum_le (x v cap cut gap weight degree : ℕ)
    (hcut : cut + gap + weight ≤ degree * (cap + 1)) :
    ∑ t ∈ Icc x v, coefficientBand cut gap weight degree t ≤
      gap * (min v cap + 1 - x) := by
  have hs : Icc x (min v cap) ⊆ Icc x v := by
    intro t ht
    simp only [mem_Icc] at ht ⊢
    exact ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩
  have hz : ∑ t ∈ Icc x (min v cap), coefficientBand cut gap weight degree t =
      ∑ t ∈ Icc x v, coefficientBand cut gap weight degree t := by
    apply Finset.sum_subset hs
    intro t ht hn
    have ht' := (mem_Icc.mp ht)
    have hc : cap + 1 ≤ t := by
      simp only [mem_Icc] at hn
      omega
    apply coefficientBand_zero
    exact le_trans hcut (Nat.mul_le_mul_left degree hc)
  rw [← hz]
  calc
    _ ≤ ∑ _t ∈ Icc x (min v cap), gap := by
      apply Finset.sum_le_sum
      intro t _
      exact coefficientBand_le _ _ _ _ _
    _ = gap * (min v cap + 1 - x) := by
      simp [Nat.card_Icc, Nat.mul_comm]

/-- A signed cap correction keeps the sum affine on a whole parameter interval.
The selected steps are fixed in advance. No sign condition is imposed on
`width i - cap i`. The hypotheses may be supplied by the finite width count. -/
theorem signed_cap_sum {ι : Type*} (steps : Finset ι) (selected : ι → Prop)
    [DecidablePred selected] (loss count width cap : ι → ℚ) (gap : ℚ)
    (hgap : 0 ≤ gap) (hcount : ∀ i ∈ steps, 0 ≤ count i)
    (hloss : ∀ i ∈ steps, loss i ≤ gap * count i * min (width i) (cap i)) :
    ∑ i ∈ steps, loss i ≤
      (∑ i ∈ steps, gap * count i * width i) -
      ∑ i ∈ steps, if selected i then gap * count i * (width i - cap i) else 0 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hn : 0 ≤ gap * count i := mul_nonneg hgap (hcount i hi)
  by_cases h : selected i
  · simp only [if_pos h]
    calc
      loss i ≤ gap * count i * min (width i) (cap i) := hloss i hi
      _ ≤ gap * count i * cap i := mul_le_mul_of_nonneg_left (min_le_right _ _) hn
      _ = gap * count i * width i - gap * count i * (width i - cap i) := by ring
  · simp only [if_neg h, sub_zero]
    exact le_trans (hloss i hi) (mul_le_mul_of_nonneg_left (min_le_left _ _) hn)

/-- Integer conversion only; this is not a formal list-safety theorem. -/
theorem quarter_rate_error_arithmetic :
    2 ^ 30 - 474080800 = (599661024 : ℕ) ∧
    2 ^ 30 - 474080800 + 1 = (599661025 : ℕ) ∧
    599661025 - 599660971 = (54 : ℕ) := by
  norm_num

#print axioms coefficientBand_le
#print axioms coefficientBand_zero
#print axioms coefficient_band_sum_le
#print axioms signed_cap_sum
#print axioms quarter_rate_error_arithmetic

end ProximityGap.PrizeCurves
