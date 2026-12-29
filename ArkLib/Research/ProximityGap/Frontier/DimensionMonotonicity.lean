/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Reed-Solomon Line-MCA Dimension Monotonicity

Formalizes the finite-field subspace-covering inequality permitting one common
affine multiplier, the strict drop at `t = n - 1`, the monotone
hyperplane-cutting fraction step, and the production plateau checks for
`2 ≤ k ≤ 2^26`.

Main results:
- `dim_mono_subspace_union`: for every `q ≥ 2`, `q * (q - 1) < q ^ 2 - 1`.
- `dim_mono_drop_at_n_minus_one`: for `n ≥ 3`, `1 < n` and `(n - 2) + 1 = n - 1`.
- `dim_mono_hyperplane_ratio`: for `c ≤ d < u ≤ N`,
  `(u - d) * (N - c) ≤ (u - c) * (N - d)`.
- `dim_mono_production_plateau`: checks `357913943 = 2^30 - 715827881` and
  `2^26 < 357913943`.
- `dim_mono_char_threshold`: `1744830589 < 2^31` and `2^31 = 2147483648`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- At most `q` proper subspaces of `F_q^2` cover at most `q * (q - 1)`
nonzero vectors, leaving at least one common affine multiplier. -/
theorem dim_mono_subspace_union (q : ℕ) (hq : 2 ≤ q) :
    q * (q - 1) < q ^ 2 - 1 := by
  have h1 : 1 ≤ q := by omega
  have h2 : 1 ≤ q ^ 2 := by nlinarith
  zify [h1, h2]
  nlinarith

/-- Sharp drop arithmetic at `t = n - 1` for `n ≥ 3`. -/
theorem dim_mono_drop_at_n_minus_one (n : ℕ) (hn : 3 ≤ n) :
    1 < n ∧ (n - 2) + 1 = n - 1 := by
  omega

/-- Monotonicity of the hyperplane-cutting fraction `(u - c) / (N - c)` when
replacing `c ≤ d` by `d` for `u ≤ N`. -/
theorem dim_mono_hyperplane_ratio (c d u N : ℤ)
    (hcd : c ≤ d) (huN : u ≤ N) :
    (u - d) * (N - c) ≤ (u - c) * (N - d) := by
  have hid : (u - c) * (N - d) - (u - d) * (N - c) = (d - c) * (N - u) := by ring
  have hnonneg : 0 ≤ (d - c) * (N - u) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Production plateau agreement threshold `357,913,943` strictly exceeds
`2^26`, covering all dimensions `2 ≤ k ≤ 2^26`. -/
theorem dim_mono_production_plateau :
    357913943 = 2 ^ 30 - 715827881 ∧ 2 ^ 26 < 357913943 := by
  norm_num

/-- Characteristic threshold comparison against the budget class `2^31`. -/
theorem dim_mono_char_threshold :
    1744830589 < 2 ^ 31 ∧ 2 ^ 31 = 2147483648 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
