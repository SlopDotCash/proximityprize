/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Second-Prime Three-Head Cutoff Above Rate One Sixteenth

Formalizes the exact arithmetic checks for extending the second-prime MCA
cutoff to dimension `K = 71,582,789` (`d = 71,582,788`, `e = 715,827,881`,
`t = 357,913,943`) at length `n = 2^30`.

Main results:
- `sextic_double_interp_surplus`: exact surplus `658` for the double sextic
  interpolant at `(h, v) = (25, 6)`.
- `sextic_core_lower_bound`: `C = 357913800` and `4 * C - (n + 4 * d) = 71582224`.
- `sextic_noncollinear_three_cap`: verifies the minimum population `700827860`,
  the outside-agreement cap `t - 5 < t`, and `3 * (e + 1) = 2 * n - 2`.
- `sextic_collinear_max_cap`: checks the collinear bound for `j = 3, 4, 5, 6`
  is at most `1518239425 < 2 * n`.
- `sextic_next_dim_equality`: at `K = 71582790`, `n + 5 * (K - 1) = 4 * t - 3`
  and `n - 3 * (t - 1) + 5 * (K - 1) = t`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact coefficient surplus `658` for the double sextic interpolant with
total scalar-and-value degree `25` and value degree at most `6`. -/
theorem sextic_double_interp_surplus :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 71582788
    let e : ℕ := 715827881
    let t : ℕ := n - e
    (∑ j ∈ Finset.range 7, (26 - j) * (2 * t - j * d)) - 77 * n = 658 := by
  norm_num [Finset.sum_range_succ]

/-- Core lower bound `C = 357913800` forces any four large heads to be
collinear because `4 * C - (n + 4 * d) = 71582224 > 0`. -/
theorem sextic_core_lower_bound :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 71582788
    let e : ℕ := 715827881
    let t : ℕ := n - e
    let L : ℕ := 5000000
    let C : ℕ := t - e / (L - 1)
    C = 357913800 ∧
    4 * C - (n + 4 * d) = 71582224 ∧
    n + 4 * d < 4 * C := by
  norm_num

/-- For three noncollinear large heads exceeding budget `2 * n`, each has at
least `700827860` labels, forcing core size `t - 1` and excluding any outside
witness since `n - 3 * (t - 1) + 5 * d = t - 5 < t`. -/
theorem sextic_noncollinear_three_cap :
    let n : ℤ := 2 ^ 30
    let d : ℤ := 71582788
    let e : ℤ := 715827881
    let t : ℤ := n - e
    let L : ℤ := 5000000
    2 * n + 1 - 2 * (e + 1) - 3 * L - 25 = 700827860 ∧
    n < 2 * 700827860 ∧
    n - 3 * (t - 1) + 5 * d = t - 5 ∧
    t - 5 < t ∧
    3 * (e + 1) = 2 * n - 2 := by
  norm_num

/-- Collinear head union bound for `j ∈ {3, 4, 5, 6}` is at most `1518239425`,
strictly below the budget `2 * n`. -/
theorem sextic_collinear_max_cap :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 71582788
    let C : ℕ := 357913800
    let L : ℕ := 5000000
    let bound (j : ℕ) : ℕ :=
      j * n - (j - 1) * (j * C - j.choose 2 * d) + (6 - j) * L + 25
    bound 3 ≤ 1518239425 ∧
    bound 4 ≤ 1518239425 ∧
    bound 5 ≤ 1518239425 ∧
    bound 6 ≤ 1518239425 ∧
    1518239425 < 2 * n := by
  dsimp only
  have hc3 : Nat.choose 3 2 = 3 := by decide
  have hc4 : Nat.choose 4 2 = 6 := by decide
  have hc5 : Nat.choose 5 2 = 10 := by decide
  have hc6 : Nat.choose 6 2 = 15 := by decide
  rw [hc3, hc4, hc5, hc6]
  norm_num

/-- At the next dimension `K = 71582790`, the three-head outside-agreement
bound reaches exact equality `t`. -/
theorem sextic_next_dim_equality :
    let n : ℤ := 2 ^ 30
    let e : ℤ := 715827881
    let t : ℤ := n - e
    let K : ℤ := 71582790
    n + 5 * (K - 1) = 4 * t - 3 ∧
    n - 3 * (t - 1) + 5 * (K - 1) = t := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
