/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Four List Thresholds on the 32nd Roots of Unity

Formalizes the partition-count deficiency inequality `d + D + Q + Z ≤ 2`, the
exact case splits at total deficiencies `2`, `1`, and `0`, the cyclotomic norm
upper exponents strictly below `118`, and the four-word agreement budget at
`16` errors.

Main results:
- `mu32_quarter_deficiency_le_two`: from `D + 2*T + 5*Q - Z = 10 - d` and
  `64 + T + 2*Q - Z ≥ 68`, deduce `d + D + Q + Z ≤ 2`.
- `mu32_quarter_def2_eq`: `17 = 21 - d_i - (4 - T_i) ↔ T_i = d_i`.
- `mu32_quarter_def1_cases`: at `d = 1`, the only nonnegative solutions to
  `D + 2*T + 5*Q - Z = 9`, `T + 2*Q - Z ≥ 4`, and `d + D + Q + Z ≤ 2` are
  `(Q, T, D, Z) ∈ {(1, 2, 0, 0), (0, 4, 1, 0), (0, 5, 0, 1)}`.
- `mu32_quarter_def0_Q1`: at `d = 0`, `Q = 1`, `D = 0`, we have `2 ≤ T ≤ 3`.
- `mu32_quarter_norm_and_witness`: checks all three norm exponents are below
  `118 * 1024` and `14 + 14 + 15 + 15 + 6 = 64`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Combining the pair-coincidence and largest-block-sum identities yields
`d + D + Q + Z ≤ 2`. -/
theorem mu32_quarter_deficiency_le_two (d D T Q Z : ℤ)
    (hpairs : D + 2 * T + 5 * Q - Z = 10 - d)
    (hblocks : 68 ≤ 64 + T + 2 * Q - Z) :
    d + D + Q + Z ≤ 2 := by
  linarith

/-- Incidence count identity at total deficiency two. -/
theorem mu32_quarter_def2_eq (di Ti : ℤ) :
    17 = 21 - di - (4 - Ti) ↔ Ti = di := by
  omega

/-- Exact classification of `(Q, T, D, Z)` at total deficiency `d = 1`. -/
theorem mu32_quarter_def1_cases (D T Q Z : ℕ)
    (hpairs : (D : ℤ) + 2 * T + 5 * Q - Z = 9)
    (hblocks : (4 : ℤ) ≤ T + 2 * Q - Z)
    (hdef : 1 + D + Q + Z ≤ 2) :
    (Q = 1 ∧ T = 2 ∧ D = 0 ∧ Z = 0) ∨
    (Q = 0 ∧ T = 4 ∧ D = 1 ∧ Z = 0) ∨
    (Q = 0 ∧ T = 5 ∧ D = 0 ∧ Z = 1) := by
  omega

/-- At zero deficiency with `Q = 1` and `D = 0`, we must have `2 ≤ T ≤ 3`. -/
theorem mu32_quarter_def0_Q1 (T Z : ℕ)
    (hpairs : 2 * (T : ℤ) + 5 - Z = 10)
    (hblocks : (4 : ℤ) ≤ T + 2 - Z)
    (hdef : 1 + Z ≤ 2) :
    2 ≤ T ∧ T ≤ 3 := by
  omega

/-- All three cyclotomic ratio norm exponents sit strictly below `118`, and
the four-word agreement counts sum with the `6` free sites to `64`. -/
theorem mu32_quarter_norm_and_witness :
    101776 < 118 * 1024 ∧
    111426 < 118 * 1024 ∧
    120222 < 118 * 1024 ∧
    14 + 14 + 15 + 15 + 6 = 64 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
