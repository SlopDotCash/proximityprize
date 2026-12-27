/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Distance from three successively transformed fibers (`successor-fiber-rotation-distance.md`)

Standalone Mathlib-only formalization of the four-step rotation distance bound
`d + 2 ≤ 3 * (5 * (u + v) + q)`, the exact `n = 2 ^ 30` thresholds (`17895696` and `17895697`),
the Sidon exponent cap `|J| * (|J| - 1) ≤ l - 1`, and the non-rotation intersection bounds from
`docs/research/proximity-gap/successor-fiber-rotation-distance.md`:

1. **`four_step_rotation_bound`:** for `d u v w q : ℕ`, if `w ≤ u + v` and
   `d + 2 ≤ 3 * (5 * (u + v) + q)`, proves
   `u + v + (w + u + v) + (q + w + u + v) ≤ 5 * (u + v) + q` and `d + 2 ≤ 15 * (u + v) + 3 * q`.
2. **`rotation_distance_thresholds`:** verifies at `n = 2 ^ 30`:
   - quarter rate (`d = n / 4 - 2`, `q = n - 4 * d = 8`):
     `d + 2 ≤ 3 * (5 * 17895696 + q)` and `3 * (5 * 17895695 + q) < d + 2`,
   - half rate (`d = n / 4 - 1`, `q = n - 4 * d = 4`):
     `d + 2 ≤ 3 * (5 * 17895697 + q)` and `3 * (5 * 17895696 + q) < d + 2`,
   - non-rotation bound: `2 * (n / 4 - 2) - 3960117 = 532910791`,
   - Sidon exponent bound: `32768 * 32767 < n`,
   - descended degree `n / 8 - 1` is odd.
3. **`sidon_line_expansion`:** over any integral domain `R`, for `a b ui uj uk um : R` with
   `a ≠ 0`, `b ≠ 0`, `ui * uj = uk * um`, and
   `(a * ui + b) * (a * uj + b) = (a * uk + b) * (a * um + b)`, proves `ui + uj = uk + um`.
4. **`order_four_matrix_entry`:** verifies the upper-right entry of
   `M(c3) * M(c2) * M(c1) * M(c0)` for `M(z) = Matrix.of ![![0, -1], ![z, 1]]` over any
   commutative ring `R` equals `c1 + c2 - 1`.

This file does NOT formalize the rational determinant vanishing bounds, the `μ_{4096}` exhaustive
ratio search (`scripts/probes/probe_successor_fiber_rotation_distance.py`), the Klein-four
anticommuting lift argument, or the odd-degree descended map existence question.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SuccessorFiberRotationDistance

/-! ### 1. Four-step rotation transition bound -/

theorem four_step_rotation_bound (d u v w q : ℕ) (hw : w ≤ u + v)
    (hdet : d + 2 ≤ 3 * (5 * (u + v) + q)) :
    (u + v + (w + u + v) + (q + w + u + v) ≤ 5 * (u + v) + q) ∧
    (d + 2 ≤ 15 * (u + v) + 3 * q) := by
  omega

/-! ### 2. Exact `n = 2 ^ 30` thresholds and checks -/

theorem rotation_distance_thresholds :
    let n : ℕ := 2 ^ 30
    let dq : ℕ := n / 4 - 2
    let dh : ℕ := n / 4 - 1
    (dq + 2 ≤ 3 * (5 * 17895696 + (n - 4 * dq)) ∧
      3 * (5 * 17895695 + (n - 4 * dq)) < dq + 2) ∧
    (dh + 2 ≤ 3 * (5 * 17895697 + (n - 4 * dh)) ∧
      3 * (5 * 17895696 + (n - 4 * dh)) < dh + 2) ∧
    2 * dq - 3960117 = 532910791 ∧
    32768 * 32767 < n ∧
    (n / 8 - 1) % 2 = 1 := by
  norm_num

/-! ### 3. Sidon expansion identity for affine-collinear root pairs -/

theorem sidon_line_expansion {R : Type*} [CommRing R] [IsDomain R]
    (a b ui uj uk um : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hprod : ui * uj = uk * um)
    (hvprod : (a * ui + b) * (a * uj + b) = (a * uk + b) * (a * um + b)) :
    ui + uj = uk + um := by
  have hdiff : a * b * ((ui + uj) - (uk + um)) = 0 := by
    linear_combination hvprod - a ^ 2 * hprod
  rcases mul_eq_zero.mp hdiff with hab | hsum
  · exact absurd hab (mul_ne_zero ha hb)
  · linear_combination hsum

/-! ### 4. Upper-right entry of `M(c3) M(c2) M(c1) M(c0)` -/

theorem order_four_matrix_entry {R : Type*} [CommRing R] (c0 c1 c2 c3 : R) :
    let m : R → Matrix (Fin 2) (Fin 2) R := fun z => Matrix.of ![![0, -1], ![z, 1]]
    (m c3 * m c2 * m c1 * m c0) 0 1 = c1 + c2 - 1 := by
  dsimp only
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  ring

end ArkLib.Research.ProximityGap.Frontier.SuccessorFiberRotationDistance
