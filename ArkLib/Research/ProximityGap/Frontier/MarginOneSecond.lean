/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# The Second Budget at Margin One

Core parameter and counting identities from `margin-one-second.md`:
`n = 3 * m + 2`, `t = m + d + 1`, `e = 2 * m + 1 - d`, and the exact
two-outsider obstruction `3 * d <= 2 * m + 3`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.MarginOneSecond

/-- In the margin-one parametrization `n = 3 * m + 2`, `t = m + d + 1`,
`e = 2 * m + 1 - d` with `d <= m`, we have `t + e = n`. -/
theorem margin_one_partition {m d : ℕ} (hd : d ≤ m) :
    (m + d + 1) + (2 * m + 1 - d) = 3 * m + 2 := by
  omega

/-- Constant-direction exclusion: with `|E| = m + 1 - d` and
`e = 2 * m + 1 - d`, we have `2 * |E| + 1 = e + 2 - d < e + 2` for `d >= 1`. -/
theorem constant_direction_population_bound {m d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    let E := m + 1 - d
    let e := 2 * m + 1 - d
    2 * E + 1 = e + 2 - d ∧ 2 * E + 1 < e + 2 := by
  dsimp
  omega

/-- Exact exterior hit count: `|E| + 2 * d = t`. -/
theorem exterior_hit_count_eq_t {m d : ℕ} (hdm : d ≤ m) :
    (m + 1 - d) + 2 * d = m + d + 1 := by
  omega

/-- Determinant intersection bound: if two private hit sets of size `2 * d`
inside `2 * m + 2` sites intersect in at most `d + 1` sites, then
`3 * d <= 2 * m + 3`. -/
theorem two_outsiders_force_degree_bound {m d : ℕ}
    (h : 4 * d - (2 * m + 2) ≤ d + 1) :
    3 * d ≤ 2 * m + 3 := by
  omega

/-- At quarter rate `n = 3 * m + 2`, `k = n / 4`, `d = k - 1`, we have
`3 * d - 2 * m - 3 = (n - 56) / 12`, which is positive for `n > 56`. -/
theorem quarter_rate_obstruction_positive {n : ℕ}
    (h3 : (n - 2) % 3 = 0) (h4 : n % 4 = 0) (hn : 56 < n) :
    let m := (n - 2) / 3
    let d := n / 4 - 1
    2 * m + 3 < 3 * d ∧ 12 * (3 * d - (2 * m + 3)) = n - 56 := by
  dsimp
  omega

end ArkLib.Research.ProximityGap.Frontier.MarginOneSecond
