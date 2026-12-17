/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.NormNum

/-!
# Arithmetic for the two quarter-rate contact profiles

The inputs are the two failed signed comparisons after clearing the
denominators. The rank counts, local discriminant calculation and geometric
price come from the written argument in `quarter-ninth-band.md`.
-/

namespace ProximityGap.QuarterNinthBand

private abbrev n : ℤ := 1073741824
private abbrev D : ℤ := 268435455

/-- A failed base comparison allows ten units of rounding loss. The second
comparison pays for both the vertical divisor and the degree excess. -/
theorem failed_profiles (o a b E : ℤ)
    (ho : 0 ≤ o) (ha : 0 ≤ a) (hE : 0 ≤ E)
    (base : 500 * 1700000 * o + n * E ≤ 500 * n * 33010)
    (shift : 873000 * n - 1679000 * b + 15127000 * a + 5900000 * E ≤ 33000 * n) :
    o < 21000000 ∧ E < 17000000 ∧ 2 * (D + E + a) < b := by
  unfold n at *
  unfold D
  omega

/-- If the two profiles fail, the surviving sites exceed both possible
nonlinear discriminant budgets, even after discarding all exceptional sites. -/
theorem both_excesses (o a b E : ℤ) (ha : 0 ≤ a)
    (ho : o < 21000000) (he : E < 17000000) (hE : 0 ≤ E)
    (hb : 2 * (D + E + a) < b) :
    3 * (8 * D + E) * n < 4 * D * (6 * (n - o) + b - o) ∧
    15 * (9 * D + E) * n < 8 * D * (16 * (n - o) + 3 * (b - o)) := by
  unfold n D at *
  omega

/-- For a linear factor of weighted degree δ and j sites on its rational
graph, the order saving covers the full price of losing δ marked hits. -/
theorem local_saving (j δ : ℤ) (hd : D ≤ δ) (hs : 5 * δ * n ≤ 8 * D * j) :
    33010 * n * (1000000 + 5 * 46230) + 10000 * n * δ <
      3800000 * j * (1000000 + 5 * 46230) := by
  unfold n D at *
  omega

/-- The new degree-nine interval ends just below the first integer in the tall cut. -/
theorem degree_nine_join :
    20 * (2429340867 : ℕ) < 181 * 268435455 ∧
    181 * 268435455 ≤ 20 * (2429340868 : ℕ) := by decide

/-- Charge the identity labels even in the most expensive case. -/
theorem combined_cost :
    (154092516827192147406160516429166596778 : ℕ) + 215 * 268435456 + 1073741824 +
      2670794766509022661638038947562843 = 154095187621958656428822154526901524485 := by
  decide

#print axioms failed_profiles
#print axioms both_excesses
#print axioms local_saving
#print axioms degree_nine_join
#print axioms combined_cost

end ProximityGap.QuarterNinthBand
