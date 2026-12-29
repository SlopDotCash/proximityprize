/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Brion Bands

Exact polytope coordinate identities and weight-cutoff equivalences from the
Brion-formula positive Taylor band counter
(`docs/research/proximity-gap/brion-bands.md`).

Main results:
- `bb_box_caps`: from `d <= x <= W - 2 * r - a - d` with `d = j + a + r`,
  each of `a, j, x` is bounded above by `W`.
- `bb_upper_bound_mono`: each of the three fiber upper bounds
  `U - d`, `2 * U - M - r + c - a - 2 * j`, and `(3 * U - M - r - 2 * a - 3 * j) / 2`
  is monotone nondecreasing in `U`.
- `bb_weight_identity`: with `d = j + a + r`, `z = j + 2 * a + 3 * r`,
  `x = L + i`, and `ell = L - d` (for `d <= L`), the weight equals
  `i + 2 * j + 3 * a + 4 * r = x + z - ell`.
- `bb_cutoff_equiv`: for integers `h, M, z, c, r`, `h >= 0 ∧ 4 * h >= M - z ∧
  3 * h >= M - c - z + r` holds iff `h >= max 0 (max ((M - z + 3) / 4) ((M - c - z + r + 2) / 3))`.
- `bb_weight_nonneg`: if `j, a, r <= W` and `h = x + z - y` with `y <= x + z`,
  then `y + h = x + z`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Box caps `a, j, x <= W` follow from `d <= x <= W - 2 * r - a - d` with `d = j + a + r`. -/
theorem bb_box_caps (W r a j x : ℕ)
    (h1 : j + a + r ≤ x) (h2 : x + 2 * r + a + (j + a + r) ≤ W) :
    a ≤ W ∧ j ≤ W ∧ x ≤ W := by
  omega

/-- Monotonicity of the three fiber upper bounds in `U`. -/
theorem bb_upper_bound_mono (U1 U2 d M r c a j : ℤ) (hU : U1 ≤ U2) :
    U1 - d ≤ U2 - d ∧
    2 * U1 - M - r + c - a - 2 * j ≤ 2 * U2 - M - r + c - a - 2 * j ∧
    3 * U1 - M - r - 2 * a - 3 * j ≤ 3 * U2 - M - r - 2 * a - 3 * j := by
  omega

/-- Exact weight identity `i + 2*j + 3*a + 4*r = x + z - ell`. -/
theorem bb_weight_identity (L i j a r : ℕ) (hd : j + a + r ≤ L) :
    let d : ℕ := j + a + r
    let z : ℕ := j + 2 * a + 3 * r
    let x : ℕ := L + i
    let ell : ℕ := L - d
    i + 2 * j + 3 * a + 4 * r = x + z - ell := by
  dsimp only
  omega

/-- Equivalence of the three linear cutoff inequalities with the ceiling lower bound on `h`. -/
theorem bb_cutoff_equiv (h M z c r : ℤ) :
    (0 ≤ h ∧ M - z ≤ 4 * h ∧ M - c - z + r ≤ 3 * h) ↔
    (0 ≤ h ∧ (M - z + 3) / 4 ≤ h ∧ (M - c - z + r + 2) / 3 ≤ h) := by
  omega

/-- Additive conservation `y + (x + z - y) = x + z` when `y <= x + z`. -/
theorem bb_weight_nonneg (x z y : ℕ) (hy : y ≤ x + z) :
    y + (x + z - y) = x + z := by
  omega

end ArkLib.Research.ProximityGap.Frontier
