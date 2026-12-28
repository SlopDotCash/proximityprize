/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Three-Map Criterion for Four-Head Failure at the Quarter-Rate Seam

Exact algebraic reconstruction identities and fresh-label counting checks
from `quarter-three-slope-reconstruction.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.QuarterThreeSlopeReconstruction

/-- When `m1 + m2 + m3 = d`, the six signed-divisor degree bounds
`m_j + m_k` (two per complementary pair) sum to `4 * d`, and adding the
quartic hole locator `K_4` recovers `n = 4 * d + 4`. -/
theorem six_divisor_degree_sum {m1 m2 m3 d : ℕ} (hsum : m1 + m2 + m3 = d) :
    2 * ((m1 + m2) + (m1 + m3) + (m2 + m3)) = 4 * d ∧
      4 + 2 * ((m1 + m2) + (m1 + m3) + (m2 + m3)) = 4 * d + 4 := by
  omega

/-- Algebraic head-difference identity for the side joining heads `0` and `1`:
with `P_i = p_i * q_j * q_k` and `Q_i = q_i * p_j * p_k`, the difference
`(P_0 - P_1, Q_0 - Q_1)` factors through `2 * U^+_{23} * (q_1, p_1)` (here
checked as the exact polynomial identity for the signed sum `(+++) - (+--)`). -/
theorem head_diff_zero_one (p1 q1 p2 q2 p3 q3 : ℤ) :
    let P1 := p1 * q2 * q3
    let P2 := p2 * q1 * q3
    let P3 := p3 * q1 * q2
    let Q1 := q1 * p2 * p3
    let Q2 := q2 * p1 * p3
    let Q3 := q3 * p1 * p2
    let U23p := p2 * q3 + p3 * q2
    (P1 + P2 + P3) - (P1 - P2 - P3) = 2 * U23p * q1 ∧
      (Q1 + Q2 + Q3) - (Q1 - Q2 - Q3) = 2 * U23p * p1 := by
  dsimp
  constructor <;> ring

/-- Opposite-side identity for heads `2` and `3` (`(-+-) - (--+)`) factors
through `2 * U^-_{23} * (q_1, -p_1)`. -/
theorem head_diff_two_three (p1 q1 p2 q2 p3 q3 : ℤ) :
    let P1 := p1 * q2 * q3
    let P2 := p2 * q1 * q3
    let P3 := p3 * q1 * q2
    let Q1 := q1 * p2 * p3
    let Q2 := q2 * p1 * p3
    let Q3 := q3 * p1 * p2
    let U23m := p2 * q3 - p3 * q2
    (-P1 + P2 - P3) - (-P1 - P2 + P3) = 2 * U23m * q1 ∧
      (-Q1 + Q2 - Q3) - (-Q1 - Q2 + Q3) = 2 * U23m * (-p1) := by
  dsimp
  constructor <;> ring

/-- Exact fresh-label overrun threshold at `n = 4 * d + 4`: when `M = 4 * d`,
`2 * M + T > 2 * n` iff `T >= 9`; when `M = 4 * d - 1`, iff `T >= 11`. -/
theorem overrun_threshold_iff {d T : ℕ} (hd : 1 ≤ d) :
    (2 * (4 * d) + T > 2 * (4 * d + 4) ↔ 9 ≤ T) ∧
      (2 * (4 * d - 1) + T > 2 * (4 * d + 4) ↔ 11 ≤ T) := by
  omega

/-- Length-16 witness arithmetic: `n = 16`, `k = 4`, `d = 3`, `24` double
directions plus `12` singleton directions give `36 > 2 * 16`. -/
theorem length_16_witness_count :
    2 * (4 * 3) + 12 = 36 ∧ 2 * (16 : ℕ) < 36 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterThreeSlopeReconstruction
