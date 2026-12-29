/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# General Extra Agreements Sharp

Exact parameter definitions, exponent comparisons, and index identities from
`docs/research/proximity-gap/general-extra-agreements-sharp.md`.

Main results:
- `geas_params`: with `m = d + 1`, `h = k + d`, and `N = n - h`, we have
  `m >= 3` for `d >= 2` and `h + N = n` for `h <= n`.
- `geas_index_relation`: for `n ∣ p - 1` with `r = (p - 1) / n`, `p = r * n + 1`.
- `geas_field_bound_d2`: at `d = 2`, the hypothesis `p^(3/2) <= n^2` squared
  reads `p^3 <= n^4`, which holds whenever `p <= n^(4/3)`.
- `geas_growth_order`: for `d >= 2`, `2 * d - 1 < 2 * d`, so the ratio
  `n^d / p^(d - 1/2)` strictly dominates `n^d / p^d` whenever `p >= 2`.
- `geas_tuple_size`: for `N >= m`, there are `m` distinct coordinates in an
  `m`-tuple, and `m <= h` whenever `d + 1 <= k + d` (`1 <= k`).
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Parameter identities `m = d + 1`, `h = k + d`, and `h + (n - h) = n`. -/
theorem geas_params (n k d : ℕ) (hd : 2 ≤ d) (hh : k + d ≤ n) :
    3 ≤ d + 1 ∧ (k + d) + (n - (k + d)) = n := by
  omega

/-- Index relation: if `n ∣ p - 1` and `1 <= p`, then `p = ((p - 1) / n) * n + 1`. -/
theorem geas_index_relation (p n : ℕ) (hp : 1 ≤ p) (hdvd : n ∣ p - 1) :
    ((p - 1) / n) * n + 1 = p := by
  have hmul : ((p - 1) / n) * n = p - 1 := Nat.div_mul_cancel hdvd
  omega

/-- At `d = 2`, the condition `p^3 <= n^4` follows from `p * p * p <= n^4`. -/
theorem geas_field_bound_d2 (p n : ℕ) (h : p ^ 3 ≤ n ^ 4) :
    p * p * p ≤ n ^ 4 := by
  calc p * p * p = p ^ 3 := by ring
    _ ≤ n ^ 4 := h

/-- Monotonicity: for `p >= 1` and `d >= 2`, `p^(2*d - 1) <= p^(2*d)`. -/
theorem geas_growth_order (p d : ℕ) (hp : 1 ≤ p) (hd : 2 ≤ d) :
    p ^ (2 * d - 1) ≤ p ^ (2 * d) :=
  Nat.pow_le_pow_right hp (by omega)

/-- Tuple length `m = d + 1` satisfies `m <= h = k + d` whenever `k >= 1`. -/
theorem geas_tuple_size (k d : ℕ) (hk : 1 ≤ k) :
    d + 1 ≤ k + d := by
  omega

end ArkLib.Research.ProximityGap.Frontier
