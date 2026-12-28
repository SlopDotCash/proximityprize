/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Four Saturated Quarter-Rate Heads Have No Labelled Projective Involution

Exact counting, triangle-sum, and parity checks from
`quarter-saturated-symmetry.md` at `n = 2^30`, `k = n / 4`, `d = k - 1`,
and `t = n / 2 = 2 * d + 2`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.QuarterSaturatedSymmetry

/-- Four-head overrun forces `I >= 4 * (t - 1) = n + 4 * d` at
`n = 2^30`, `d = n / 4 - 1`, `t = n / 2`. -/
theorem four_head_core_sum_identity :
    let n := (2 : ℕ) ^ 30
    let d := n / 4 - 1
    let t := n / 2
    4 * (t - 1) = n + 4 * d ∧ 4 * (t - 1) = 2 * n - 4 := by
  dsimp
  norm_num

/-- Multiplicity check: for `m ∈ {1, 2, 3, 4}`, the four-triple determinant
vanishing contributions `{0, 2, 5, 8}` satisfy `c >= 2 * (m - 1)`, with
equality exactly for `m = 1, 2`. -/
theorem multiplicity_vanishing_bound :
    (0 : ℕ) = 2 * (1 - 1) ∧
      (2 : ℕ) = 2 * (2 - 1) ∧
      2 * (3 - 1) < (5 : ℕ) ∧
      2 * (4 - 1) < (8 : ℕ) := by
  norm_num

/-- Solving the four triangle-sum equations on `K_4` with constant sum `S`
forces equal opposite edge weights. -/
theorem k4_opposite_edges_equal {s12 s13 s14 s23 s24 s34 S : ℕ}
    (t1 : s12 + s13 + s23 = S)
    (t2 : s12 + s14 + s24 = S)
    (t3 : s13 + s14 + s34 = S)
    (t4 : s23 + s24 + s34 = S) :
    s12 = s34 ∧ s13 = s24 ∧ s14 = s23 := by
  omega

/-- Each vertex degree sum is `S = 2 * d` and its core size is
`t - 1 = 2 * d + 1`, leaving exactly one singleton site per head. -/
theorem vertex_singleton_count {d s12 s13 s14 : ℕ}
    (hdeg : s12 + s13 + s14 = 2 * d) :
    (2 * d + 1) - (s12 + s13 + s14) = 1 := by
  omega

/-- Opposite-pair lower bound: for `d >= 1`, when `s12, s13, s14 <= d - 1` and
`s12 + s13 + s14 = 2 * d`, every pair stratum has size at least `2`. -/
theorem pair_stratum_ge_two {d s12 s13 s14 : ℕ}
    (hd : 1 ≤ d)
    (hsum : s12 + s13 + s14 = 2 * d)
    (h12 : s12 ≤ d - 1) (h13 : s13 ≤ d - 1) (h14 : s14 ≤ d - 1) :
    2 ≤ s12 ∧ 2 ≤ s13 ∧ 2 ≤ s14 := by
  omega

/-- For `d = 2^28 - 1`, `d` is odd, so `(-1)^d = -1 != 1` (contradicting the
rotation certificate under an order-two projective involution). -/
theorem quarter_d_is_odd :
    ((2 : ℕ) ^ 28 - 1) % 2 = 1 ∧ ((-1 : ℤ) ^ ((2 : ℕ) ^ 28 - 1) = -1) := by
  constructor
  · norm_num
  · exact Odd.neg_one_pow ⟨2 ^ 27 - 1, by norm_num⟩

end ArkLib.Research.ProximityGap.Frontier.QuarterSaturatedSymmetry
