/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two costs for a divisor-closed jet support

A single tangent bound for the average of a positive part along an
exponent chain gives both the degree cost and the omission cost.
The parameter can be chosen separately for every omitted slot.
-/

set_option autoImplicit false
namespace ProximityGap.McaJetEntropy

open Finset

private theorem chainPrefix (m : ℕ) (y t : ℝ) :
    (∑ i ∈ range m, (y - t * i)) = m * y - t * m * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Average over the first fraction of a discrete exponent chain.
The last point of the prefix can have fractional weight. -/
theorem chain {L : ℕ} (hl : 0 < L) {a t : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (ht : 0 ≤ t) (y : ℝ) :
    L * (a * y - a ^ 2 * t * ((L : ℝ) - 1) / 2) ≤
      ∑ i ∈ range L, max (y - t * i) 0 := by
  let m := ⌊a * L⌋₊
  have hl' : (0 : ℝ) < L := by exact_mod_cast hl
  have hm : (m : ℝ) ≤ a * L := Nat.floor_le (by positivity)
  have hm' : a * L < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hml : m < L := by
    have : (m : ℝ) < L := hm.trans_lt (by nlinarith)
    exact_mod_cast this
  have hml' : (m : ℝ) + 1 ≤ L := by exact_mod_cast hml
  have last : (a * L - m) * (y - t * m) ≤ max (y - t * m) 0 := by
    rcases le_total (y - t * m) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) h).trans (le_max_right _ _)
    · rw [max_eq_left h]
      nlinarith [mul_nonneg (show 0 ≤ 1 - (a * L - m) by linarith) h]
  have initial := sum_le_sum (s := range m)
    (fun i _ => le_max_left (y - t * i) (0 : ℝ))
  rw [chainPrefix] at initial
  have all := sum_le_sum_of_subset_of_nonneg (range_mono (show m + 1 ≤ L from hml))
    (fun i _ _ => le_max_right (y - t * i) (0 : ℝ))
  rw [sum_range_succ] at all
  have correction : 0 ≤ t * (((m : ℝ) - a * (L - 1 : ℝ)) ^ 2 +
      m * (1 - a) ^ 2 + a ^ 2 * ((L : ℝ) - 1 - m)) := by
    have : 0 ≤ (L : ℝ) - 1 - m := by linarith
    positivity
  linarith only [initial, last, all, correction]

/-- One linear combination of the degree cost and the forward rank.
The slack includes the omission of occupied slots in the forward test. -/
theorem balance {r c w f : ℝ} (hc : 0 ≤ c)
    (front : f ≤ r + 1 / 2000000)
    (chainCost : 707 / 1000 + (707 / 1000) * (293 / 1000) * c ≤
      707 / 1000 * w + f)
    (budget : r + w / 2 ≤ 515628 / 1000000) :
    r + c / 2 ≤ 267 / 5000 := by linarith

/-- The reverse Taylor test on the chains omitting slot j. -/
theorem omission {r c p j a : ℝ} (hj : 1 ≤ j) (hp : 0 ≤ p)
    (ha : 0 ≤ a) (ha' : a ^ 2 * (2 * j) = 1)
    (cost : a * p - a ^ 2 * j * c ≤ r)
    (price : r + c / 2 ≤ 267 / 5000) :
    175 * p ^ 2 ≤ j := by
  have he : a ^ 2 * j = 1 / 2 := by linarith
  rw [he] at cost
  have hu : a * p ≤ 267 / 5000 := by linarith
  have hv : (a * p) ^ 2 ≤ (267 / 5000 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg ha hp]
  have h := mul_le_mul_of_nonneg_right hv (show 0 ≤ 2 * j by linarith)
  linarith only [h, congrArg (fun z => z * p ^ 2) ha', hj]

/-- Conversion from the physical degree charge to the normalized mean. -/
theorem normalized {r w : ℝ} (hr : 0 ≤ r)
    (degree : 1073741824 * r + 536870911 * w ≤ 553650580) :
    r + w / 2 ≤ 515628 / 1000000 := by linarith

/-- Early-slot product check for the entropy bound. -/
theorem firstSlots : (2:ℕ)^145 * Nat.factorial 43 < 175^43 := by decide

#print axioms normalized
#print axioms firstSlots
#print axioms chain
#print axioms balance
#print axioms omission

end ProximityGap.McaJetEntropy
