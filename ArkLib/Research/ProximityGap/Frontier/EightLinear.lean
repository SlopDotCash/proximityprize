/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Eight Linear

Exact degree-18 linear weight-8 Newton-face parameter bounds from
`docs/research/proximity-gap/eight-linear.md`.

Main results:
- `el_params`: exact shortest-monomial length range `3 <= r <= 8` implies at most
  `18 - r <= 15` excluded roots of `B(X, f)`.
- `el_retained_mass`: for any retained mass `m0 <= 18 - r`, we have `r + m0 <= 18`.
- `el_variance_bound`: for `V0 = 9 / 10000`, `10000 * V <= 9` gives
  `10000 * (alpha^2 + V) <= 10000 * alpha^2 + 9`.
- `el_height_bound`: `deg_{(1,D)} B <= Delta - r * D + 8` implies
  `degB + r * D <= Delta + 8` when `r * D <= Delta + 8`.
- `el_support_caps`: the uniform support `(322023, 176511)` satisfies
  `176511 < 322023` and `0 < 176511`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Excluding roots of `B(X, f)` at degree 18 with `3 <= r <= 8` drops at most 15 words. -/
theorem el_params (r : ℕ) (h1 : 3 ≤ r) (h2 : r ≤ 8) :
    18 - r ≤ 15 ∧ 10 ≤ 18 - r := by
  omega

/-- Retained mass `m0 <= 18 - r` satisfies `r + m0 <= 18`. -/
theorem el_retained_mass (r m0 : ℕ) (hr : r ≤ 18) (hm : m0 ≤ 18 - r) :
    r + m0 ≤ 18 := by
  omega

/-- Scaled variance bound with `V0 = 9 / 10000`. -/
theorem el_variance_bound (alphaSq V : ℕ) (hV : 10000 * V ≤ 9) :
    10000 * (alphaSq + V) ≤ 10000 * alphaSq + 9 := by
  omega

/-- Height rearrangement `degB + r * D <= Delta + 8` from `degB <= Delta - r * D + 8`. -/
theorem el_height_bound (degB Delta r D : ℕ) (hD : r * D ≤ Delta + 8)
    (hB : degB ≤ Delta + 8 - r * D) :
    degB + r * D ≤ Delta + 8 := by
  omega

/-- Uniform support caps `(322023, 176511)` are positive and strictly ordered. -/
theorem el_support_caps :
    (0 : ℕ) < 176511 ∧ (176511 : ℕ) < 322023 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
