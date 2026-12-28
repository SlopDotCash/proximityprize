/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Harmonic Quartic and Its Differential Involution at Quarter Rate

Exact binary-quartic invariant identities and parameter checks from
`quarter-list-harmonic-involution.md` at `n = 2^30`, `d = n / 4 - 1`,
`t = 2 * d - 100000`, `l = 4000001`, and `T <= 5999835`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.QuarterListHarmonicInvolution

/-- Translation invariance of the binary-quartic invariant `I` and `J`
evaluated at the normal form `Y * (Y - 1) * (Y - lam)`:
`I = lam^2 - lam + 1` and `J = (lam + 1) * (2 * lam - 1) * (lam - 2)`. -/
theorem harmonic_normal_form_invariants (lam : ℚ) :
    let b4 : ℚ := 0
    let b3 : ℚ := 1
    let b2 : ℚ := -(1 + lam)
    let b1 : ℚ := lam
    let b0 : ℚ := 0
    12 * b4 * b0 - 3 * b3 * b1 + b2 ^ 2 = lam ^ 2 - lam + 1 ∧
      72 * b4 * b2 * b0 + 9 * b3 * b2 * b1 - 27 * b4 * b1 ^ 2 -
        27 * b3 ^ 2 * b0 - 2 * b2 ^ 3 =
        (lam + 1) * (2 * lam - 1) * (lam - 2) := by
  dsimp
  constructor <;> ring

/-- At a double root moved to zero (`b0 = b1 = 0`), the invariant `J`
reduces to `-2 * b2^3`. -/
theorem double_root_J_invariant (b4 b3 b2 : ℚ) :
    72 * b4 * b2 * 0 + 9 * b3 * b2 * 0 - 27 * b4 * 0 ^ 2 -
      27 * b3 ^ 2 * 0 - 2 * b2 ^ 3 = -2 * b2 ^ 3 := by
  ring

/-- The cubic central-root identity: when `b4 = 0`, `J = 0`, and `b3 != 0`,
setting `r = -b2 / (3 * b3)` satisfies `b0 + b1 * r = 2 * b3 * r^3`. -/
theorem cubic_central_root_identity {b3 b2 b1 b0 : ℚ}
    (hb3 : b3 ≠ 0)
    (hJ : 9 * b3 * b2 * b1 - 27 * b3 ^ 2 * b0 - 2 * b2 ^ 3 = 0) :
    let r := -b2 / (3 * b3)
    b0 + b1 * r = 2 * b3 * r ^ 3 := by
  dsimp
  field_simp
  linarith

/-- Parameter check for the good-site count `G = n - (2 * T + 4 * d + 2 * l - n)`
at `n = 2^30`, `d = n / 4 - 1`, `l = 4000001`, and `T <= 5999835`. -/
theorem good_sites_lower_bound {T : ℕ} (hT : T ≤ 5999835) :
    let n := (2 : ℕ) ^ 30
    let d := n / 4 - 1
    let l := 4000001
    1053742156 ≤ n - (2 * T + (4 * d + 2 * l) - n) := by
  dsimp
  omega

/-- Reduced degree bound `u = l + 100000 + (n - G) <= 24099669` and unit-denominator
agreement count `G - (2 * d + l) >= 512871245`. -/
theorem involution_degree_and_hits :
    let n := (2 : ℕ) ^ 30
    let d := n / 4 - 1
    let l := 4000001
    let G := 1053742156
    l + 100000 + (n - G) = 24099669 ∧
      512871245 ≤ G - (2 * d + l) := by
  dsimp
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterListHarmonicInvolution
