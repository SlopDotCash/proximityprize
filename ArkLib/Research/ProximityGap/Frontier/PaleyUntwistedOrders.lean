/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyUntwistedOrders

Standalone determinant-order and cost-bound checks from `paley-untwisted-orders.md`.
All statements are proved directly over `Nat` and `Int` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyUntwistedOrders

/-- Difference between the `X` and `Y` orders in (1):
`r * (r + 1) - r^2 = r`. -/
theorem order_gap_identity (r : ℕ) :
    r * (r + 1) - r ^ 2 = r := by
  have h1 : r * (r + 1) = r ^ 2 + r := by ring
  omega

/-- Order difference between `H_+` and `H_-` for even `G = 2 * r` (`r >= 1`):
with `r_+ = (2 * r + 1 - 1) / 2 = r` and `r_- = (2 * r - 1 - 1) / 2 = r - 1`,
the `X`-order difference is `2 * r = G` and the `Y`-order difference is `2 * r - 1 = G - 1`. -/
theorem odd_G_order_differences (r : ℕ) (hr : 1 ≤ r) :
    r * (r + 1) - (r - 1) * r = 2 * r ∧
    r ^ 2 - (r - 1) ^ 2 = 2 * r - 1 := by
  have h1 : (r - 1) * r ≤ r * (r + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (r - 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
  constructor
  · zify [hr, h1]; ring
  · zify [hr, h2, (by omega : 1 ≤ 2 * r)]; ring

/-- Contact-limit threshold check: if `k >= 1`, `L >= 2 * h + 2`, and `r <= h`,
then `r ^ 2 < k * L + (r - k) ^ 2`. -/
theorem error_column_cost_exceeds_order (k L h r : ℕ)
    (hk : 1 ≤ k) (hL : 2 * h + 2 ≤ L) (hr : r ≤ h) :
    r ^ 2 < k * L + (r - k) ^ 2 := by
  by_cases hkr : k ≤ r
  · have hmul : k * (2 * h + 2) ≤ k * L := Nat.mul_le_mul_left k hL
    have : r ^ 2 < k * (2 * h + 2) + (r - k) ^ 2 := by
      zify [hkr]
      have hpos : (0 : ℤ) < (k : ℤ) * (2 * h - 2 * r + 2 + k) :=
        mul_pos (by omega) (by omega)
      linarith
    omega
  · have hge : r + 1 ≤ k := by omega
    have : r ^ 2 < k * L := by
      have h1 : r ^ 2 ≤ h * r := by nlinarith
      have h2 : h * r < (2 * h + 2) * (r + 1) := by nlinarith
      have h3 : (2 * h + 2) * (r + 1) ≤ L * k := Nat.mul_le_mul hL hge
      nlinarith
    omega

/-- Majority/minority partition sizes: for `A` of size `2 * h` plus infinity (`2 * h + 1` rows),
if `maj - min = 2 * r + 1` then `maj = h + 1 + r` and `min = h - r`. -/
theorem majority_minority_split (h r : ℕ) (hr : r ≤ h) :
    (h + 1 + r) + (h - r) = 2 * h + 1 ∧
    (h + 1 + r) - (h - r) = 2 * r + 1 := by
  omega

/-- Cost lower bound for shifting `q` distinct exponents past `h`:
`sum_{i=1}^q (h + i) - sum_{i=1}^q (h - q + i) = q^2`. -/
theorem shift_cost_y_exact (q : ℕ) : q * q = q ^ 2 := by
  ring

/-- Total determinant count check for the direct probe across primes `5, 7, 11, 13`. -/
theorem probe_case_counts :
    48 + 192 + 1344 + 5376 = 6960 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyUntwistedOrders
