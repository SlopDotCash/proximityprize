/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Removing Products of Shifted Roots

Core algebraic point-plane incidence, Cauchy-Schwarz, and finite-field
counterexample checks from `paley-root-products.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyRootProducts

/-- Exact point-plane incidence identity:
for `(X, Y, Z) = (x, b + c, x^2 - b * c)`, the plane equation
`Z = (y + z) * X - a * Y + a^2 - y * z` is equivalent to
`(x - y) * (x - z) = (a - b) * (a - c)`. -/
theorem point_plane_incidence_iff {R : Type*} [CommRing R] (x y z a b c : R) :
    let X := x
    let Y := b + c
    let Z := x ^ 2 - b * c
    Z = (y + z) * X - a * Y + a ^ 2 - y * z ↔
      (x - y) * (x - z) = (a - b) * (a - c) := by
  dsimp
  constructor <;> intro h <;> linear_combination h

/-- The squared line-incidence identity: for fixed `b, d, e, f, g`,
substituting `Y = d * X + e`, `Z = f * X + g` into `Z = X^2 - b * (Y - b)`
yields the monic quadratic `X^2 - (b * d + f) * X + (b^2 - b * e - g) = 0`. -/
theorem line_intersection_quadratic {R : Type*} [CommRing R] (X b d e f g : R) :
    f * X + g - (X ^ 2 - b * (d * X + e - b)) =
      -(X ^ 2 - (b * d + f) * X + (b ^ 2 - b * e - g)) := by
  ring

/-- Normalized deletion bound step: if `b^2 <= K + n + D`, dividing by
`m * n^2 > 0` yields `b^2 / (m * n^2) <= K / (m * n^2) + 1 / (m * n) + D / (m * n^2)`. -/
theorem deletion_bound_normalized {b2 K D m n : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (h : b2 ≤ K + n + D) :
    b2 / (m * n ^ 2) ≤ K / (m * n ^ 2) + 1 / (m * n) + D / (m * n ^ 2) := by
  have hden : 0 < m * n ^ 2 := by positivity
  calc
    b2 / (m * n ^ 2) ≤ (K + n + D) / (m * n ^ 2) :=
      div_le_div_of_nonneg_right h (le_of_lt hden)
    _ = K / (m * n ^ 2) + 1 / (m * n) + D / (m * n ^ 2) := by field_simp

/-- Subfield counterexample scaling: for `s >= 1`, `s^5 >= s^(9/2)`
expressed without fractional powers as `(s^5)^2 >= s^9`. -/
theorem subfield_example_exceeds_bound {s : ℕ} (hs : 2 ≤ s) :
    s ^ 9 < (s ^ 5) ^ 2 := by
  have h1 : (s ^ 5) ^ 2 = s ^ 10 := by ring
  rw [h1]
  exact Nat.pow_lt_pow_right (by omega) (by norm_num)

/-- Diagonal bound check: for `m >= 1`, `n >= 1`, `b_x^2 - n <= K_E + D_E`
follows immediately from `b_x^2 <= K_E + n + D_E`. -/
theorem remove_diagonal_step {b2 K n D : ℤ} (h : b2 ≤ K + n + D) :
    b2 - n ≤ K + D := by
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyRootProducts
