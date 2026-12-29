/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Hermite Agreement Coordinates for Quarter-Rate Lists

Formalizes the exact parameter identities, anchor degree-cap checks,
exceptional-set quadratic exclusion at `e = 218,000,000`, dot-product cap
`73 / K`, and Gram spectral range exclusions at `n = 2^30`.

Main results:
- `qlrj_params`: checks `r = 38`, `n - t = 536870931`, and `s = 63100037`.
- `qlrj_anchor_degree_caps`: `n - 2*s > 2*d` and
  `n - 2*s - (38 + 140000000 - 1) > 3*d`.
- `qlrj_exceptional_quad_excl`: excludes `e = 218,000,000` with `M_s = 942196`
  and `s = 63100037`.
- `qlrj_dot_product_cap`: for every `e ≥ 20,000`,
  `144 * (e + 145) ≤ 73 * (2 * e - 145)`.
- `qlrj_gram_spectral_ranges`: checks `2 * 73^2 < 20000`,
  `293 * 295^2 < 26000000 < 32000000`, and `162 * 164^2 < 4400000 < 48000000`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact parameter identities at `n = 2^30`, `d = n/4 - 1`, `j = 17`. -/
theorem qlrj_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 4 - 1
    let t : ℕ := 2 * d - 17
    let r : ℕ := n - 2 * t
    r = 38 ∧
    n - t = 536870931 ∧
    r + 63100000 - 1 = 63100037 := by
  norm_num

/-- Anchor uniqueness and loose-edge determinant degree checks. -/
theorem qlrj_anchor_degree_caps :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 4 - 1
    let s : ℕ := 63100037
    2 * d < n - 2 * s ∧
    3 * d < n - 2 * s - (38 + 140000000 - 1) := by
  norm_num

/-- Cauchy-Schwarz exclusion inequality at the upper endpoint
`e = 218,000,000`. -/
theorem qlrj_exceptional_quad_excl :
    let M_s : ℕ := 942196
    let s : ℕ := 63100037
    let e : ℕ := 218000000
    e * (e - s - (e - 4) / 2) < M_s * ((e - s) ^ 2 - e * (e - 4) / 2) := by
  norm_num

/-- For every `e ≥ 20,000`, the dot-product numerator bound implies
`144 * (e + 145) / (2 * e - 145) ≤ 73`. -/
theorem qlrj_dot_product_cap (e : ℤ) (he : 20000 ≤ e) :
    144 * (e + 145) ≤ 73 * (2 * e - 145) := by
  omega

/-- Numerical inequalities closing the three real-vector spectral ranges. -/
theorem qlrj_gram_spectral_ranges :
    2 * 73 ^ 2 < 20000 ∧
    293 * 295 ^ 2 < 26000000 ∧
    26000000 < 32000000 ∧
    162 * 164 ^ 2 < 4400000 ∧
    4400000 < 48000000 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
