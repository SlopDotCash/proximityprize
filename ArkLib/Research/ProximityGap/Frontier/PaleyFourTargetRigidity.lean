/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyFourTargetRigidity

Standalone algebraic identities and Riemann-Hurwitz bounds from `paley-four-target-rigidity.md`.
All statements are proved directly over `Nat` and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyFourTargetRigidity

/-- Exact four-target identity: with `S = x3 + x4 - x1 - x2` and
`num = x3 * x4 - x1 * x2`, we have `num - S * x_i = (x3 - x_i) * (x4 - x_i)` for `i = 1, 2`
and `-(x_i - x1) * (x_i - x2)` for `i = 3, 4`. -/
theorem four_target_identities {R : Type*} [CommRing R] (x1 x2 x3 x4 : R) :
    let S := x3 + x4 - x1 - x2
    let num := x3 * x4 - x1 * x2
    num - S * x1 = (x3 - x1) * (x4 - x1) ∧
    num - S * x2 = (x3 - x2) * (x4 - x2) ∧
    num - S * x3 = -(x3 - x1) * (x3 - x2) ∧
    num - S * x4 = -(x4 - x1) * (x4 - x2) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Elliptic-doubling numerator identities: for `u = (b^2 - lam)^2 / den` with
`den = 4 * b * (b - 1) * (b - lam)`, we have
`(b^2 - lam)^2 - den = (b^2 - 2 * b + lam)^2` and
`(b^2 - lam)^2 - lam * den = (b^2 - 2 * lam * b + lam)^2`. -/
theorem elliptic_doubling_squares {R : Type*} [CommRing R] (b lam : R) :
    let den := 4 * b * (b - 1) * (b - lam)
    (b ^ 2 - lam) ^ 2 - den = (b ^ 2 - 2 * b + lam) ^ 2 ∧
    (b ^ 2 - lam) ^ 2 - lam * den = (b ^ 2 - 2 * lam * b + lam) ^ 2 := by
  dsimp only
  constructor <;> ring

/-- Three-target coupled affine interpolation without a common row sign:
with `num = a * (c - a) + (b - a) * (z - a)`, check `f - a`, `f - b`, `f - z` after clearing
the denominator `c - a`. -/
theorem three_target_identities {R : Type*} [CommRing R] (a b c z : R) :
    let num := a * (c - a) + (b - a) * (z - a)
    num - a * (c - a) = (b - a) * (z - a) ∧
    num - b * (c - a) = (b - a) * (z - c) ∧
    num - z * (c - a) = (z - a) * (b - c) := by
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

/-- Riemann-Hurwitz odd-preimage bound (1): if `2 * d - 2 >= (r * d - h) / 2` in cleared form
`4 * d - 4 >= r * d - h`, then `(r - 4) * d + 4 <= h`. -/
theorem riemann_hurwitz_odd_preimages (r d h : ℕ) (hr : 4 ≤ r)
    (hRH : r * d ≤ h + 4 * d - 4) (hd : 1 ≤ d) :
    (r - 4) * d + 4 ≤ h := by
  zify [hr, (by nlinarith : 4 ≤ h + 4 * d)] at hRH ⊢
  linarith

/-- One-auxiliary degree cap: for `r = 5` and `h <= 6`, `(5 - 4) * d + 4 <= h` forces `d <= 2`. -/
theorem one_auxiliary_degree_cap (d h : ℕ) (h1 : d + 4 ≤ h) (h2 : h ≤ 6) : d ≤ 2 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.PaleyFourTargetRigidity
