/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Counting the quadratic component at the second sixteenth-rate budget
(`sixteenth-quadratic-population.md`)

Standalone Mathlib-only formalization of the split-linear degree-two count, the weight-to-degree
implications for `v = 1, 2, 3, 4`, and the exact `820,050,000`-error parameter checks from
`docs/research/proximity-gap/sixteenth-quadratic-population.md`
(`scripts/probes/probe_sixteenth_quadratic_population.py`):

1. **`sixteenth_weight_degree_caps`:** for `B, d, D : ℕ` with `d >= 2`:
   - `v = 1`: `B * d - 1 <= D ∧ D < 10 * d - 1 → B <= 9`,
   - `v = 2`: `(d - 1) * B <= D ∧ D < 7 * (d - 1) → B <= 6`,
   - `v = 2`: `(d - 1) * B <= D ∧ D < 13 * (d - 1) → B <= 12`,
   - `v = 3, 4`: `(d - 1) * B <= D ∧ D < 5 * (d - 1) → B <= 4`.
2. **`split_linear_population_bound`:** proves the exact `ℚ` bound
   `3 * B - 2 + (2 * B - 4) * d + 2 * (n - d) / (t - d) + 2 * L + b < 1,583,769,250`
   (so integer count `<= 1,583,769,249`) at `n = 2^30`, `d = n/16 - 1`, `t = n - 820,050,000`,
   `L = n/20`, `b = 34`, `B <= 13`.
3. **`quadratic_population_params`:** verifies `n = 2^30`, `d = n/16 - 1`,
   `t = n - 820,050,000`, `P = 9 * t`, `b = (P - 1) / (d - 1) = 34`, `L = n/20`,
   `M = 2 * n + 1 - 2 * L - b = 2,040,109,433`, `L < M`, `4 * L + b <= 2 * n`,
   `820,050,001 - 819,801,883 = 248,118`, and all high-weight interval endpoints ordered below
   `P - 1`.

This file does NOT formalize scalarization, the order-9 primary / contact-order secondary quotient
tables, the normalized curve count itself, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SixteenthQuadraticPopulation

/-! ### 1. Weight-to-degree caps for `v = 1, 2, 3, 4` -/

theorem sixteenth_weight_degree_caps (B d D : ℕ) (hd : 2 ≤ d) :
    (B * d - 1 ≤ D → D < 10 * d - 1 → B ≤ 9) ∧
    ((d - 1) * B ≤ D → D < 7 * (d - 1) → B ≤ 6) ∧
    ((d - 1) * B ≤ D → D < 13 * (d - 1) → B ≤ 12) ∧
    ((d - 1) * B ≤ D → D < 5 * (d - 1) → B ≤ 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2
    have hlt : B * d < 10 * d := by omega
    have := Nat.lt_of_mul_lt_mul_right hlt; omega
  · intro h1 h2
    have hlt : (d - 1) * B < (d - 1) * 7 := by linarith
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  · intro h1 h2
    have hlt : (d - 1) * B < (d - 1) * 13 := by linarith
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  · intro h1 h2
    have hlt : (d - 1) * B < (d - 1) * 5 := by linarith
    have := Nat.lt_of_mul_lt_mul_left hlt; omega

/-! ### 2. Split-linear degree-two population bound -/

theorem split_linear_population_bound (B : ℕ) (hB : B ≤ 13) :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 16 - 1
    let t : ℕ := n - 820050000
    let L : ℕ := n / 20
    let b : ℕ := 34
    (3 * (B : ℚ) - 2 + (2 * (B : ℚ) - 4) * (d : ℚ) +
      2 * ((n : ℚ) - (d : ℚ)) / ((t : ℚ) - (d : ℚ)) + 2 * (L : ℚ) + (b : ℚ)) <
      1583769250 := by
  have hBq : (B : ℚ) ≤ 13 := by exact_mod_cast hB
  dsimp only
  norm_num
  linarith

/-! ### 3. Exact parameters at `820,050,000` safe errors -/

theorem quadratic_population_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 16 - 1
    let t : ℕ := n - 820050000
    let P : ℕ := 9 * t
    let b : ℕ := (P - 1) / (d - 1)
    let L : ℕ := n / 20
    let M : ℕ := 2 * n + 1 - 2 * L - b
    b = 34 ∧
    M = 2040109433 ∧
    L < M ∧
    4 * L + b ≤ 2 * n ∧
    820050001 - 819801883 = 248118 ∧
    7 * (d - 1) ≤ 13 * (d - 1) ∧
    13 * (d - 1) ≤ P - 1 ∧
    10 * d - 1 ≤ P - 1 ∧
    5 * (d - 1) ≤ P - 1 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SixteenthQuadraticPopulation
