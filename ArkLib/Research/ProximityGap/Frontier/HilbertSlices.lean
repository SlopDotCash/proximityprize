/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Hilbert Slices

Exact order-three block-indexing identities and violation-complement logic
from `docs/research/proximity-gap/hilbert-slices.md`.

Main results:
- `hs_block_identity`: with `M = m + y - t`, `T = W - m + t + 1`, and
  `z = T - y`, we have `z = W - M + 1` (in `ℤ`, so valid for all parameters).
- `hs_active_range`: for `t - m < y <= W`, we have `1 <= m + y - t` (in `ℤ`).
- `hs_complement_negation`: a triple `(i, j, r)` failing the negation of (1)
  satisfies at least one of `z <= r`, `3*t - M < 3*i + 2*j + r`, or
  `z + c <= j + 2*r`.
- `hs_cap_relax`: replacing `min (min c t) (W / 3)` by `c` only weakens the
  inequality `j + 2 * r < z + c`.
- `hs_char_condition`: characteristic bound `p > 2 * W + v + 1` implies
  `p > v + 1` and `p > W`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact block-width identity `T - y = W - M + 1` over `ℤ`. -/
theorem hs_block_identity (m y t W : ℤ) :
    let M : ℤ := m + y - t
    let T : ℤ := W - m + t + 1
    T - y = W - M + 1 := by
  dsimp only
  ring

/-- Active block condition `t - m < y` implies `1 <= m + y - t` over `ℤ`. -/
theorem hs_active_range (m y t : ℤ) (h : t - m < y) :
    1 ≤ m + y - t := by
  omega

/-- Complement of the three-inequality condition (1) is their disjunction. -/
theorem hs_complement_negation (i j r t M z c : ℕ) :
    ¬ (r < z ∧ 3 * i + 2 * j + r ≤ 3 * t - M ∧ j + 2 * r < z + c) ↔
      (z ≤ r ∨ 3 * t - M < 3 * i + 2 * j + r ∨ z + c ≤ j + 2 * r) := by
  omega

/-- Weakening `min (min c t) (W / 3)` to `c` preserves `j + 2 * r < z + _`. -/
theorem hs_cap_relax (j r z c t W : ℕ)
    (h : j + 2 * r < z + min (min c t) (W / 3)) :
    j + 2 * r < z + c := by
  omega

/-- Characteristic threshold `p > 2 * W + v + 1` implies `p > v + 1` and `p > W`. -/
theorem hs_char_condition (p W v : ℕ) (h : 2 * W + v + 1 < p) :
    v + 1 < p ∧ W < p := by
  omega

end ArkLib.Research.ProximityGap.Frontier
