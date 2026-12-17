/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

/-!
# Exact exclusions from a graded coefficient band

The interval identity includes negative grade bounds, empty intervals, and
an independent cap on the number of refunded coefficients. The second lemma
subtracts precisely the certified zero coefficients. The last lemma justifies
bracketing a grade interval with different endpoints for its global and local
terms. These are arithmetic/counting lemmas, not a formal list-safety theorem.
-/

namespace ProximityGap.PrizeSharp
open Finset

/-- Reflect `t` to `f + 1 - t`. This is the exact number of positions
above the grade bound, with the additional refund cap `v`. All four inputs
may be arbitrary integers; `toNat` supplies the positive truncation. -/
theorem excluded_coefficient_count (x f b v : ℤ) :
    ((Icc x f).filter fun t => b < t ∧ f + 1 - t ≤ v).card =
      (min v (min (f - b) (f + 1 - x))).toNat := by
  have hs : (Icc x f).filter (fun t => b < t ∧ f + 1 - t ≤ v) =
      Icc (max x (max (b + 1) (f + 1 - v))) f := by
    ext t
    simp only [mem_filter, mem_Icc]
    omega
  rw [hs, Int.card_Icc]
  congr 1
  omega

/-- Each certified exclusion is refunded once. The excluded set may have
been defined using several overlapping degree constraints. -/
theorem refund_zero_coefficients {ι : Type*} [DecidableEq ι]
    (s excluded : Finset ι) (loss : ι → ℚ) (gap : ℚ)
    (hsub : excluded ⊆ s)
    (hzero : ∀ i ∈ excluded, loss i = 0)
    (hbound : ∀ i ∈ s, loss i ≤ gap) :
    ∑ i ∈ s, loss i ≤ (s.card - excluded.card : ℕ) * gap := by
  have hz : ∑ i ∈ excluded, loss i = 0 := sum_eq_zero hzero
  calc
    ∑ i ∈ s, loss i = ∑ i ∈ s \ excluded, loss i := by
      have hh := sum_sdiff hsub (f := loss)
      rw [hz, add_zero] at hh
      exact hh.symm
    _ ≤ ∑ _i ∈ s \ excluded, gap := by
      apply sum_le_sum
      intro i hi
      exact hbound i (mem_sdiff.mp hi).1
    _ = (s.card - excluded.card : ℕ) * gap := by
      simp [card_sdiff_of_subset hsub]

/-- Global terms increase with grade, while the terminal local rank
can decrease. Different endpoints therefore give a uniform lower bound. -/
theorem grade_interval_lower_bound (n globalLo globalAt localHi localAt : ℚ)
    (hn : 0 ≤ n) (hg : globalLo ≤ globalAt) (hl : localHi ≤ localAt)
    (hpos : 0 < globalLo + n * localHi) :
    0 < globalAt + n * localAt := by
  have hm := mul_le_mul_of_nonneg_left hl hn
  linarith

#print axioms excluded_coefficient_count
#print axioms refund_zero_coefficients
#print axioms grade_interval_lower_bound

end ProximityGap.PrizeSharp
