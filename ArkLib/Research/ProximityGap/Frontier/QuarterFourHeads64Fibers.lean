/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# On 64 quotient sites, beating the first-prime quarter MCA attack requires only three heads
(`quarter-four-heads-64-fibers.md`)

Standalone Mathlib-only formalization of the `J0 + eta * C` pricing inequality, the two-triangle
involution-multiplier descent lemma, the `Delta <= 2` full-edge pigeonhole, and the exact
`n = 2^30` parameters on `mu_64` from
`docs/research/proximity-gap/quarter-four-heads-64-fibers.md`
(`scripts/probes/probe_quarter_four_heads_mu64.py`):

1. **`price_lower_bound_mu64`:** over `ℚ`, for `0 <= eta <= 5`, `0 <= u`, `n + 1 + 5 u <= J0`,
   and `4 (t - 1) - u <= C`, proves `n + 1 + 4 eta (t - 1) <= J0 + eta C`.
2. **`two_triangle_multiplier_descent`:** over any field `K`, if two triangles `012`
   and `013` sharing nonzero edge `f1 - f0` transform under an involution `(f_i ↦ f_i')` by
   multipliers `rho1` and `rho2`, proves `rho1 = rho2`, all six differences (including the sixth
   edge `f3 - f2`) transform by `rho1`, and `rho1^2 = 1 → (rho1 = 1 ∨ rho1 = -1)` (with
   `g1 - g0 = f1 - f0 → rho1 = 1`).
3. **`triangle_full_edge_and_mu64_params`:** proves that whenever `delta_01 + ... + delta_23 <= 2`,
   every one of the four triangles has at least one edge with deficit `0`, and verifies
   `Nat.choose 31 4 = 31,465`, `s = 2^24`, `n = 64 s = 2^30`, `D = n/4 - 2`, `e = 480,946,858`,
   `t = n - e`, `64 + 4 h1 + 2047 < n`, and `3 n + 3 D + 37 s - 6 (t - 1) = n - 4 + s > n`.

This file does NOT formalize the seven-center signed-kernel census (`probe_mu64_seven_centers.cpp`),
the 11-shape / 80-distribution enumeration, the order-64 transfer lemma, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterFourHeads64Fibers

/-! ### 1. Combined incidence-core price lower bound -/

theorem price_lower_bound_mu64 (n t J0 C u eta : ℚ)
    (he0 : 0 ≤ eta) (he5 : eta ≤ 5) (hu : 0 ≤ u)
    (hJ : n + 1 + 5 * u ≤ J0) (hC : 4 * (t - 1) - u ≤ C) :
    n + 1 + 4 * eta * (t - 1) ≤ J0 + eta * C := by
  nlinarith

/-! ### 2. Two-triangle involution-multiplier descent -/

theorem two_triangle_multiplier_descent {K : Type*} [Field K]
    (f0 f1 f2 f3 g0 g1 g2 g3 rho1 rho2 : K)
    (h01 : f1 - f0 ≠ 0)
    (ht1a : g1 - g0 = rho1 * (f1 - f0))
    (ht1b : g2 - g0 = rho1 * (f2 - f0))
    (ht2a : g1 - g0 = rho2 * (f1 - f0))
    (ht2b : g3 - g0 = rho2 * (f3 - f0)) :
    rho1 = rho2 ∧
    g2 - g1 = rho1 * (f2 - f1) ∧
    g3 - g1 = rho1 * (f3 - f1) ∧
    g3 - g2 = rho1 * (f3 - f2) ∧
    (rho1 ^ 2 = 1 → rho1 = 1 ∨ rho1 = -1) ∧
    (g1 - g0 = f1 - f0 → rho1 = 1) := by
  have hrho : rho1 = rho2 := mul_right_cancel₀ h01 (ht1a.symm.trans ht2a)
  subst hrho
  refine ⟨rfl, ?_, ?_, ?_, fun hsq => sq_eq_one_iff.mp hsq, fun hfix => ?_⟩
  · linear_combination ht1b - ht1a
  · linear_combination ht2b - ht1a
  · linear_combination ht2b - ht1b
  · exact mul_right_cancel₀ h01 ((ht1a.symm.trans hfix).trans (one_mul _).symm)

/-! ### 3. Full-edge pigeonhole and exact `mu_64` parameters -/

theorem triangle_full_edge_and_mu64_params (d01 d02 d03 d12 d13 d23 : ℕ)
    (hsum : d01 + d02 + d03 + d12 + d13 + d23 ≤ 2) :
    (d01 = 0 ∨ d02 = 0 ∨ d12 = 0) ∧
    (d01 = 0 ∨ d03 = 0 ∨ d13 = 0) ∧
    (d02 = 0 ∨ d03 = 0 ∨ d23 = 0) ∧
    (d12 = 0 ∨ d13 = 0 ∨ d23 = 0) ∧
    let s : ℕ := 2 ^ 24
    let n : ℕ := 64 * s
    let d : ℕ := n / 4 - 1
    let D : ℕ := n / 4 - 2
    let e : ℕ := 480946858
    let t : ℕ := n - e
    let C0 : ℕ := t - e / 2047
    let h1 : ℕ := n + 3 * d - 3 * C0
    Nat.choose 31 4 = 31465 ∧
    n = 2 ^ 30 ∧
    64 + 4 * h1 + 2047 < n ∧
    3 * n + 3 * D + 37 * s - 6 * (t - 1) = n - 4 + s ∧
    n < n - 4 + s := by
  refine ⟨by omega, by omega, by omega, by omega, by decide, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end ArkLib.Research.ProximityGap.Frontier.QuarterFourHeads64Fibers
