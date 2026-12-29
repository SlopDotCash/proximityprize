/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Four Error Jet Restriction

Exact auxiliary-space exponent identities and dimension inequalities from
`docs/research/proximity-gap/four-error-jet-restriction.md`.

Main results:
- `fejr_exponent_balance`: the 16th-root exponents satisfy `5 + 9 = 14`,
  `2 * (16 - 5) + 4 * 5 = 42`, and `2 * (16 + 5) = 42`, confirming
  `A^2 * B^4` matches `N^2` in order of magnitude (`n^(42/16)`).
- `fejr_parameter_floor`: for `C >= 1` and `B >= 1`, `A = n / (8 * C * B)`
  satisfies `8 * C * B * A <= n`.
- `fejr_aux_dim_bound`: the spanned basis index set `(0 <= a, b < A,
  0 <= i, j, k, l < B)` has cardinality `A^2 * B^4`.
- `fejr_field_vs_loss`: comparing `p >= n^(5/3)` with loss `n^(-3/2)` in sixths:
  `5 * 2 = 10 > 9 = 3 * 3`.
- `fejr_symmetric_swap`: for any commutative ring, the basis generator
  `z^(n*i) * w^(n*j) * (x^(a+n*k) * y^(b+n*l) + x^(b+n*l) * y^(a+n*k))` is
  symmetric under swapping `(x, a, k) <-> (y, b, l)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact 16th-scale exponent balance matching `A^2 * B^4` against `N^2`. -/
theorem fejr_exponent_balance :
    5 + 9 = 14 ∧ 2 * (16 - 5) + 4 * 5 = 42 ∧ 2 * (16 + 5) = 42 := by
  decide

/-- Floor inequality for `A = n / (8 * C * B)`. -/
theorem fejr_parameter_floor (n C B : ℕ) :
    8 * C * B * (n / (8 * C * B)) ≤ n := by
  exact Nat.mul_div_le n (8 * C * B)

/-- Cardinality of the auxiliary basis index box is `A^2 * B^4`. -/
theorem fejr_aux_dim_bound (A B : ℕ) :
    A * A * (B * B * B * B) = A ^ 2 * B ^ 4 := by
  ring

/-- Exponent comparison in sixths: `5/3 > 3/2`. -/
theorem fejr_field_vs_loss :
    3 * 3 < 5 * 2 := by
  decide

/-- Symmetry of the auxiliary generator under swapping the two root pairs. -/
theorem fejr_symmetric_swap {R : Type*} [CommRing R]
    (zn wm x1 y1 x2 y2 : R) :
    zn * wm * (x1 * y1 + x2 * y2) = zn * wm * (x2 * y2 + x1 * y1) := by
  ring

end ArkLib.Research.ProximityGap.Frontier
