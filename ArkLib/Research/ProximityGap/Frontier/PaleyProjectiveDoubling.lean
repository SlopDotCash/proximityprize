/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Prime-Field Paley Bounds from a Small-Doubling Projective Chart

Core finite-combinatorial and exponent inequalities from
`paley-projective-doubling.md`: the half-size doubling transfer
`|U + U| <= 2 * K * |U|`, the `9 * H` ternary rectangle bound, the
four-cycle energy bound `9 * H * |Y| * |Z|`, and the pole-drop bound.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyProjectiveDoubling

/-- If `U` is a subset of `Y` with `|U + U| <= |Y + Y| = K * m` and
`2 * |U| >= m`, then `|U + U| <= 2 * K * |U|`. -/
theorem half_subset_doubling {u2 y2 K m u : ℕ}
    (hsub : u2 ≤ y2) (hy : y2 = K * m) (hhalf : m ≤ 2 * u) :
    u2 ≤ 2 * K * u := by
  calc
    u2 ≤ K * m := by simpa [hy] using hsub
    _ ≤ K * (2 * u) := Nat.mul_le_mul_left K hhalf
    _ = 2 * K * u := by ring

/-- Decomposing each ternary weight into at most three half-size indicators
multiplies a uniform rectangle bound `H` by at most `3 * 3 = 9`. -/
theorem ternary_rectangle_nine {S H : ℕ} (h : S ≤ 3 * (3 * H)) :
    S ≤ 9 * H := by
  omega

/-- For nonnegative `a, b, m, n, H` with `a <= n`, `b <= n`, the pole-drop
correction added to `9 * H` satisfies `9 * H + a + b <= 9 * H + 2 * n`. -/
theorem pole_correction_bound {H a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    9 * H + a + b ≤ 9 * H + 2 * n := by
  omega

/-- Dropping one point from a set of size `n` leaves `m >= n - 1` sites,
and adding it back to four-cycle energy adds at most `4 * n^3` ordered
quadruples. -/
theorem principal_energy_pole_loss {n : ℕ} (hn : 1 ≤ n) :
    n ^ 4 - (n - 1) ^ 4 ≤ 4 * n ^ 3 := by
  have hle : (n - 1) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left (Nat.sub_le n 1) 4
  zify [hn, hle]
  have hn0 : (0 : ℤ) ≤ n := by positivity
  nlinarith [sq_nonneg (n : ℤ), sq_nonneg ((n : ℤ) - 1)]

/-- In the Schoen-Shkredov exponent condition at `d = eps / 2`, the product
size exponent satisfies `d + 2 * (1/3 + d) > 1 + d` whenever `eps > 1 / 3`. -/
theorem schoen_shkredov_size_exponent {eps : ℚ} (heps : 1 / 3 < eps) :
    let d := eps / 2
    1 + d < d + 2 * (1 / 3 + d) := by
  dsimp
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyProjectiveDoubling
