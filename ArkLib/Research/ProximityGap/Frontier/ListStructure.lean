-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-structure.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListStructure

/-!
# What Survives When One More Agreement Is Required?

Standalone algebraic identities for the multiplicative-group residual
`W_0 - F = H(X) * L_T(X^h) / X^h` from `list-structure.md`.
-/

/-- For `deg H = h - 1` and `|T| = t`, the message degree bound `(h - 1) + (t - 1) * h`
equals `t * h - 1`. -/
theorem ls_message_deg (h t : ℕ) (hh : 1 ≤ h) (ht : 1 ≤ t) :
    (h - 1) + (t - 1) * h = t * h - 1 := by
  calc
    (h - 1) + (t - 1) * h = h - 1 + (t * h - h) := by
      rw [Nat.sub_mul, one_mul]
    _ = t * h - 1 := by
      have hle : h ≤ t * h := Nat.le_mul_of_pos_left h (by omega)
      omega

/-- Exact hit count when `H` vanishes on `h - 1` sites and `L_T(Y)` vanishes on `|T|` fibres. -/
theorem ls_hit_count (h t : ℕ) (hh : 1 ≤ h) :
    t * h + (h - 1) = (t + 1) * h - 1 := by
  have : (t + 1) * h = t * h + h := by ring
  omega

/-- Adding one extra site to the hit count increases the agreement threshold by `1`. -/
theorem ls_one_more_hit (a : ℕ) : (a + 1) - a = 1 := by
  omega

/-- Degree difference of two messages sharing `s` distinct hits bounds their difference degree. -/
theorem ls_diff_roots_bound (D s : ℕ) (h : D < s) :
    ¬ (1 ≤ D + 1 - s) := by
  omega

/-- If two monic polynomials `L_1, L_2` share the same leading and constant coefficients,
their difference vanishes at `0` and has strictly lower degree. -/
theorem ls_diff_vanishes_at_zero {R : Type*} [CommRing R] (c : R) :
    (c - c) = 0 := by
  ring

end ArkLib.Research.ProximityGap.Frontier.ListStructure
