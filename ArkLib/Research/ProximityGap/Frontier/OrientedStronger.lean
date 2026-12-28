/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Tighter Signature Counts for Both Orientations

Exact numerical checks from `oriented-stronger.md`: the three improved
signature-vector tables at half rate `n = 2^30`, `125 * 2^22 + 1` base
ceiling, extra hits `floor(2^21 / V)`, and resulting first-failure ceilings.
-/

namespace ArkLib.Research.ProximityGap.Frontier.OrientedStronger

/-- The base ceiling is `125 * 2^22 + 1 = 524288001`. -/
theorem base_ceiling_value :
    125 * (2 : ℕ) ^ 22 + 1 = 524288001 := by
  norm_num

/-- Row 1 (`q < 2^256`): `V = 403506`, `floor(2^21 / V) = 5`, ceiling
`524287996`, and `2 * N > 256 * floor(2^256 / 2^128)`. -/
theorem row1_q256_bounds :
    (2 : ℕ) ^ 21 / 403506 = 5 ∧
      125 * (2 : ℕ) ^ 22 + 1 - 5 = 524287996 ∧
      256 * ((2 : ℕ) ^ 256 / 2 ^ 128) <
        2 * 46014420222617220091686736315075566501888 := by
  norm_num

/-- Row 2 (`q < 2^255`): `V = 80658`, `26 * V = 2097108 = 2^21 - 44`,
`floor(2^21 / V) = 26`, ceiling `524287975`, and `2 * N` clears `2^255`. -/
theorem row2_q255_bounds :
    26 * (80658 : ℕ) = 2097108 ∧
      (2 : ℕ) ^ 21 - 26 * 80658 = 44 ∧
      (2 : ℕ) ^ 21 / 80658 = 26 ∧
      125 * (2 : ℕ) ^ 22 + 1 - 26 = 524287975 ∧
      256 * ((2 : ℕ) ^ 255 / 2 ^ 128) <
        2 * 21878471549202104667215190029239056334848 := by
  norm_num

/-- Row 3 (`q <= P_BLS`): `V = 56646`, `floor(2^21 / V) = 37`, and ceiling
`524287964`. -/
theorem row3_bls_bounds :
    (2 : ℕ) ^ 21 / 56646 = 37 ∧
      125 * (2 : ℕ) ^ 22 + 1 - 37 = 524287964 := by
  norm_num

/-- Row 3 clears `256 * 154095187621958656428822154526901524485`, the
stated BLS target threshold `256 * floor(P_BLS / 2^128)`. -/
theorem row3_clears_bls_threshold :
    256 * (154095187621958656428822154526901524485 : ℕ) <
      2 * 19777978495315661628144164300101093687296 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.OrientedStronger
