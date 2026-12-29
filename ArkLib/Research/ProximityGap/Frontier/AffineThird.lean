/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Affine Third

Exact arithmetic margin and parameter relations for equations affine in the
third derivative at `A = 722,236,260` agreements
(`docs/research/proximity-gap/affine-third.md`).

Main results:
- `af3_params`: exact half-rate constants `n = 2^30`, `k = 2^29`, `D = k - 1`,
  `L = k + 4`, and `A = 722236260`.
- `af3_residual_margin`: exact gap between the residual requirement `R` and
  the proven population ceiling is `551755612707855025082072293340 > 0`.
- `af3_degree_range`: valid jet degree `22 <= d <= 35` satisfies `22 <= d` and
  `d < 36`.
- `af3_excess_nonneg`: discounted degree excess `e = delta + 11 - d * D` is
  nonnegative when `d * D <= delta + 11`.
- `af3_affine_last_partial`: for `H = 24 * B * Y4 - C1 * s - C0` over any
  commutative ring, the difference of two solutions with the same `(y, v, h, s)`
  satisfies `24 * B * (Y4 - Y4') = 0`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate parameter identities for the affine-third exclusion. -/
theorem af3_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let L : ℕ := k + 4
    let A : ℕ := 722236260
    n = 2 * k ∧ D = 536870911 ∧ L = 536870916 ∧ D < A ∧ A < n := by
  norm_num

/-- Exact margin below the residual requirement `R`. -/
theorem af3_residual_margin :
    let cap : ℕ := 146759943001874977602744680389609468896
    let R : ℕ := 146759943553630590310599705471681762236
    let margin : ℕ := 551755612707855025082072293340
    cap + margin = R ∧ 0 < margin := by
  norm_num

/-- Valid jet degree range `22 <= d <= 35` implies strict bounds `21 < d < 36`. -/
theorem af3_degree_range (d : ℕ) (h1 : 22 ≤ d) (h2 : d ≤ 35) :
    21 < d ∧ d < 36 := by
  omega

/-- Discounted degree excess `e = delta + 11 - d * D` satisfies `d * D + e = delta + 11`. -/
theorem af3_excess_nonneg (delta d D : ℕ) (h : d * D ≤ delta + 11) :
    d * D + (delta + 11 - d * D) = delta + 11 := by
  omega

/-- Uniqueness of the `Y4` root for an equation affine in `Y4` once `24 * B` is nonzero. -/
theorem af3_affine_last_partial {K : Type*} [CommRing K] [IsDomain K]
    (B C1 C0 s y1 y2 : K) (hB : (24 : K) * B ≠ 0)
    (h1 : 24 * B * y1 - C1 * s - C0 = 0)
    (h2 : 24 * B * y2 - C1 * s - C0 = 0) :
    y1 = y2 := by
  have hdiff : (24 * B) * (y1 - y2) = 0 := by
    calc (24 * B) * (y1 - y2)
        = (24 * B * y1 - C1 * s - C0) - (24 * B * y2 - C1 * s - C0) := by ring
      _ = 0 - 0 := by rw [h1, h2]
      _ = 0 := sub_self 0
  have hz := mul_eq_zero.mp hdiff
  rcases hz with hB0 | hsub
  · exact absurd hB0 hB
  · exact sub_eq_zero.mp hsub

end ArkLib.Research.ProximityGap.Frontier
