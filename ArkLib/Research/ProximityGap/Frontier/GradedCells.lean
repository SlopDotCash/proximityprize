/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Graded Cells

Exact grading identities, deformation-cap tables, and positive population
bounds for the two isolated half-rate linear cases
(`docs/research/proximity-gap/graded-cells.md`).

Main results:
- `gc_row1_params`: for `(d, w, a) = (16, 8, 4)`, `E = 15`, `G = 5`, `L = 68`,
  `J = 61`, and `3 * 16 + 2 * x <= 51` implies `x <= 1`.
- `gc_row2_params`: for `(d, w, a) = (10, 9, 2)`, `E = 9`, `G = 6`, `L = 27`,
  `J = 22`.
- `gc_j_identity`: for any `(d, w, a)` with `1 <= d` and `3 <= w`,
  `a * (d - 1) + w - a - 3 = a * ((d - 1) - 1) + (w - 3)` when `2 <= d`.
- `gc_leading_coeffs`: cross-multiplied comparisons showing both reported
  `V` values exceed `2` and `M / 6 < V`.
- `gc_operator_shift`: raising operator adds `(0, 1, 1)` and last partial
  subtracts `(1, 4, a + 4)`, sending `(d, w, L)` to `(E, w - 4, J - 1)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Row 1 parameters `(d, w, a) = (16, 8, 4)` and `x <= 1` forcing at `t = 16`. -/
theorem gc_row1_params (x : ℕ) (h : 3 * 16 + 2 * x ≤ 51) :
    let E : ℕ := 16 - 1
    let G : ℕ := 8 - 3
    let L : ℕ := 4 * E + 8
    let J : ℕ := L - 4 - 3
    E = 15 ∧ G = 5 ∧ L = 68 ∧ J = 61 ∧ x ≤ 1 := by
  omega

/-- Row 2 parameters `(d, w, a) = (10, 9, 2)`. -/
theorem gc_row2_params :
    let E : ℕ := 10 - 1
    let G : ℕ := 9 - 3
    let L : ℕ := 2 * E + 9
    let J : ℕ := L - 2 - 3
    E = 9 ∧ G = 6 ∧ L = 27 ∧ J = 22 := by
  decide

/-- General level-one cap identity `a * E + w - a - 3 = a * (E - 1) + (w - 3)`. -/
theorem gc_j_identity (a E w : ℕ) (hE : 1 ≤ E) (hw : 3 ≤ w) :
    a * E + w - a - 3 = a * (E - 1) + (w - 3) := by
  have h1 : a * (E - 1) + a = a * E := by
    calc a * (E - 1) + a = a * ((E - 1) + 1) := by ring
      _ = a * E := by rw [Nat.sub_add_cancel hE]
  omega

/-- Cross-multiplied checks on `(V, M)` for both isolated linear rows. -/
theorem gc_leading_coeffs :
    (2 * 36 < 84311 ∧ 6335 * 36 < 84311 * 12) ∧
    (2 * 6 < 13627 ∧ 11025 * 6 < 13627 * 24) := by
  decide

/-- Last-partial cap shift `(d, w, L) -> (d - 1, w - 4, L - a - 4)`. -/
theorem gc_operator_shift (d w a : ℕ) (hd : 1 ≤ d) (hw : 4 ≤ w) :
    let E : ℕ := d - 1
    let L : ℕ := a * E + w
    let J : ℕ := L - a - 3
    L - a - 4 = J - 1 := by
  dsimp only
  omega

end ArkLib.Research.ProximityGap.Frontier
