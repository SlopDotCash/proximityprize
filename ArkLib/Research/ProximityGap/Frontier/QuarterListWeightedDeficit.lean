/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Two further quarter-rate errors from weighted deficit trace (`quarter-list-weighted-deficit.md`)

Standalone Mathlib-only verification of the parameter arithmetic, range exclusions, and
weighted-deficit trace inequality algebra from
`docs/research/proximity-gap/quarter-list-weighted-deficit.md`:

1. **`weighted_deficit_range_exclusions`:** verifies all integer range comparisons for the
   exceptional count `e`:
   - `n = 2^30`, `d = n / 4 - 1`, `j = 19`, `t = 2 * d - j`, `n - 2 * t = 42`,
   - `536870933 + 1 = 536870934`,
   - `e ≤ 124000000 → 1 + 3 * e / 2 < 343000000`,
   - `20000 ≤ e ≤ 500000 → 124 * (e + 161) < 343000000`,
   - `500000 ≤ e ≤ 4400000 → 85 * (e + 161) < 394000000`,
   - `4400000 ≤ e ≤ 85000000 → 325 * 327 ^ 2 < 8 * (e + 1)`,
   - `85000000 ≤ e ≤ 124000000 → (13 * (e + 162) + 4) / 5 < 323000000` and
     `212 * 214 ^ 2 < 8 * (e + 1)`,
   - `e < 20000`: `7998800 < 343000000 / 20`,
   - `1400000` tight pairs with degree `< 35000`: `35000 < 1400000`.
2. **`weighted_deficit_entry_bound`:** over `ℚ`, if `0 ≤ c`, `c < 1`, `0 ≤ μ`, `μ < 1`,
   `D4_low ≤ (c ^ 6 * T + 2 * m * c ^ 2 * (1 - c ^ 2)) / (1 - μ ^ 2)`,
   `c ^ 4 * (m - Q) ≤ D4_tot`, and `D4_tot - D4_low ≤ 2 * P`, proves the exact algebraic lower
   bound on the number of tight unordered pairs `P`.
3. **`cubic_deficit_markov_bound`:** for finite entries `D : ι → ℝ` with `0 ≤ D i`, `μ : ℝ`
   with `0 < μ < 1`, `∀ i, D i ≤ μ → 1 - μ ^ 2 ≤ 1 - D i ^ 2`, proves
   `(1 - μ ^ 2) * ∑ i ∈ S, D i ^ 4 ≤ ∑ i, D i ^ 4 * (1 - D i ^ 2)` where `S = {i | D i ≤ μ}`
   whenever `∀ i, D i ≤ 1`.

This file does NOT formalize the spectral deficit trace bound `tr W(D^3 - D)`, the Hermite
positive-kernel trace inequality, the bidegree `(16, 4)` differential Bezout bound `7,998,800`,
or `scripts/probes/probe_quarter_list_weighted_deficit.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterListWeightedDeficit

/-! ### 1. Integer parameter and range exclusions -/

theorem weighted_deficit_range_exclusions :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 4 - 1
    let j : ℕ := 19
    let t : ℕ := 2 * d - j
    n - 2 * t = 42 ∧
    536870933 + 1 = 536870934 ∧
    (∀ e : ℕ, e ≤ 124000000 → 1 + 3 * e / 2 < 343000000) ∧
    (∀ e : ℕ, 20000 ≤ e → e ≤ 500000 → 124 * (e + 161) < 343000000) ∧
    (∀ e : ℕ, 500000 ≤ e → e ≤ 4400000 → 85 * (e + 161) < 394000000) ∧
    (∀ e : ℕ, 4400000 ≤ e → e ≤ 85000000 → 325 * 327 ^ 2 < 8 * (e + 1)) ∧
    (∀ e : ℕ, 85000000 ≤ e → e ≤ 124000000 →
      (13 * (e + 162) + 4) / 5 < 323000000 ∧ 212 * 214 ^ 2 < 8 * (e + 1)) ∧
    7998800 < 343000000 / 20 ∧
    35000 < 1400000 := by
  refine ⟨by norm_num, by norm_num,
    fun e he => by omega,
    fun e _ he => by omega,
    fun e _ he => by omega,
    fun e h1 _ => by omega,
    fun e h1 h2 => ⟨by omega, by omega⟩,
    by norm_num, by norm_num⟩

/-! ### 2. Tight-pair lower bound algebra -/

theorem weighted_deficit_entry_bound (c μ T m Q D4_low D4_tot P : ℚ)
    (hlow : D4_low ≤ (c ^ 6 * T + 2 * m * c ^ 2 * (1 - c ^ 2)) / (1 - μ ^ 2))
    (htot : c ^ 4 * (m - Q) ≤ D4_tot)
    (hP : D4_tot - D4_low ≤ 2 * P) :
    (c ^ 4 * (m - Q) - (c ^ 6 * T + 2 * m * c ^ 2 * (1 - c ^ 2)) / (1 - μ ^ 2)) / 2 ≤ P := by
  linarith

/-! ### 3. Markov bound for entries `≤ μ` -/

theorem cubic_deficit_markov_bound {ι : Type*} [Fintype ι]
    (D : ι → ℝ) (μ : ℝ) (hD0 : ∀ i, 0 ≤ D i) (hD1 : ∀ i, D i ≤ 1) :
    let S : Finset ι := open scoped Classical in Finset.univ.filter fun i => D i ≤ μ
    (1 - μ ^ 2) * ∑ i ∈ S, D i ^ 4 ≤ ∑ i : ι, D i ^ 4 * (1 - D i ^ 2) := by
  classical
  dsimp only
  calc (1 - μ ^ 2) * ∑ i ∈ Finset.univ.filter (fun i => D i ≤ μ), D i ^ 4
      = ∑ i ∈ Finset.univ.filter (fun i => D i ≤ μ), D i ^ 4 * (1 - μ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => D i ≤ μ), D i ^ 4 * (1 - D i ^ 2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle : D i ≤ μ := (Finset.mem_filter.mp hi).2
          have hsq : D i ^ 2 ≤ μ ^ 2 := by nlinarith [hD0 i]
          exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (hD0 i) 4)
    _ ≤ ∑ i : ι, D i ^ 4 * (1 - D i ^ 2) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
          have hsq : D i ^ 2 ≤ 1 := by nlinarith [hD0 i, hD1 i]
          exact mul_nonneg (pow_nonneg (hD0 i) 4) (by linarith)

end ArkLib.Research.ProximityGap.Frontier.QuarterListWeightedDeficit
