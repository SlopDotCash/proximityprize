/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite calculations for a four-site square-class bound

The auxiliary graph has eight row labels, two central column labels and
twelve further column labels. The cluster calculations are scaled by 84.
The geometric height inequality remains an external input.
-/

namespace ProximityGap.PaleyFourOdd

/-- Removing a common neighbor with current codegree at most 78 decreases
the truncated potential by one. -/
theorem charge (n : ℕ) (hn : 0 < n) (hl : n < 79) :
    min 78 n = min 78 (n - 1) + 1 := by omega

/-- Count edges removed at low-degree columns or by low codegree charges. -/
theorem prune (m n low charged : ℝ) (hm : 0 < m) (hn : 0 ≤ n)
    (hp : 2 * n ≤ m ^ 2) (hl : low ≤ 15 * m * n)
    (hc : 3 * m * charged ≤ 39 * n ^ 2) :
    low + charged ≤ 43 / 4 * m ^ 3 := by
  apply le_of_mul_le_mul_left _ (show 0 < 3 * m by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hp hn
  have h₂ := mul_le_mul_of_nonneg_left hp (sq_nonneg m)
  linarith only [h₁, h₂, hc, mul_le_mul_of_nonneg_left hl hm.le]

/-- If no fresh pair and no two-edge path through a used label exist,
there are at most 78 common neighbors. -/
theorem fresh (z count : ℕ) (hz : z ≤ 12)
    (hc : 2 * count ≤ z * (z - 1) + 2 * z) : count < 79 := by
  have := Nat.mul_le_mul hz (show z - 1 ≤ 11 by omega)
  omega

/-- The contribution of an auxiliary column is nonnegative. For exactly
two occupied neighbors it contributes 14, whether included or not. -/
theorem correction (t z : ℤ) (ht : 0 ≤ t) (ht' : t ≤ 4)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (if t = 2 then 14 else 0) ≤ 7 * t * (t - 1) + z * (84 - 42 * t) := by
  interval_cases t <;> interval_cases z <;> decide

/-- Bound on a cluster oriented to contain at most four rows. The extra
term includes the auxiliary columns and the odd-branch bonus. -/
theorem cluster (i j extra : ℤ)
    (hi : 0 ≤ i) (hi' : i ≤ 4) (hj : 0 ≤ j) (hj' : j ≤ 2)
    (he : 0 ≤ extra) (hs : i + j ≤ 1 → 84 * (2 - i - j) ≤ extra)
    (hm : i = 1 → j = 1 → 42 ≤ extra)
    (hr : i = 2 → j = 0 → 28 ≤ extra) :
    (if 2 ≤ i + j then 12 else 0) ≤
      84 * (i + j - 2) - 8 * i * (i - 1) - 28 * i * j + 28 * j * (j - 1) + extra := by
  interval_cases i <;> interval_cases j <;> split <;> omega

/-- Clearing the two cross-ratio tests gives a quadratic in the first
auxiliary coordinate after temporarily normalizing four row labels. -/
theorem eliminate (a g t l : ℚ)
    (h : (a * t - 1) * (t - l) = g * ((a * t - l) * (t - 1))) :
    a * (1 - g) * t ^ 2 + (-a * l - 1 + g * (a + l)) * t + l * (1 - g) = 0 := by
  linarith only [h]

/-- Seven moving core coordinates and twelve auxiliary coordinates,
using the big line bundle on all moving coordinates. -/
theorem heights (core aux scale rad err : ℝ)
    (hc : 7 * scale ≤ core) (ha : aux ≤ 12 * (9 * core + err))
    (hv : core / 14 ≤ rad + (core + aux) / (28 * 109) + err) :
    scale / 4 ≤ rad + (1 + 12 / (28 * 109)) * err := by
  linarith

/-- Convert unordered pairs to ordered samples with both diagonals included. -/
theorem ordered (m E total : ℕ) (hn : E ≤ 11 * m ^ 3)
    (ht : total ≤ 4 * E + 2 * m ^ 3) : total ≤ 46 * m ^ 3 := by omega

#print axioms charge
#print axioms prune
#print axioms fresh
#print axioms correction
#print axioms cluster
#print axioms eliminate
#print axioms heights
#print axioms ordered

end ProximityGap.PaleyFourOdd
