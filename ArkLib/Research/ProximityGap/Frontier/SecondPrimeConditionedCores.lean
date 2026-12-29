/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Conditioned Cores at the Second Rate-Sixteenth Prime

Formalizes the cubic tangent identity and inequality for
`f(v) = v * (v - 1) * (v - 2)` plus the exact incidence and core-size
arithmetic for both the unconditional floor `647,627,101` and the final
predecessor `715,827,881` at `n = 2^30`, `d = 2^26 - 1`.

Main results:
- `cond_core_tangent_identity`: exact factorization
  `f(y) - f(v) - f'(v) * (y - v) = (y - v)^2 * (y + 2*v - 3)`.
- `cond_core_tangent_le`: for `0 ≤ y` and `2 ≤ v`,
  `f(v) + f'(v) * (y - v) ≤ f(y)`.
- `cond_core_floor_params`: checks `m_1 = 852229447`, line cap `3`,
  `m = 204602343`, `n + 6*d < t + 3*z`, and `3*(e + 1) < 2*n + 1`.
- `cond_core_final_predecessor`: checks `z = 354044604`, `315806421`,
  `n + 10*d < 5*Z`, `9*d < 2*(4*Z - n)`, and `n - 3*Z + 5*d < t`.
- `cond_core_uncovered_counts`: checks `2*n + 1 - 2*(e + 1) = 715827885` and
  `2*n + 1 - (e + 1) = 1431655767`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact cubic tangent remainder identity for `f(v) = v * (v - 1) * (v - 2)`. -/
theorem cond_core_tangent_identity {R : Type*} [CommRing R] (y v : R) :
    let f (x : R) : R := x * (x - 1) * (x - 2)
    let fp (x : R) : R := 3 * x ^ 2 - 6 * x + 2
    f y - f v - fp v * (y - v) = (y - v) ^ 2 * (y + 2 * v - 3) := by
  dsimp only
  ring

/-- The tangent to `f(v) = v * (v - 1) * (v - 2)` at any `v ≥ 2` lies below
`f(y)` for every `y ≥ 0`. -/
theorem cond_core_tangent_le (y v : ℝ) (hy : 0 ≤ y) (hv : 2 ≤ v) :
    let f (x : ℝ) : ℝ := x * (x - 1) * (x - 2)
    let fp (x : ℝ) : ℝ := 3 * x ^ 2 - 6 * x + 2
    f v + fp v * (y - v) ≤ f y := by
  have hid := cond_core_tangent_identity y v
  have hnonneg : 0 ≤ (y - v) ^ 2 * (y + 2 * v - 3) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- Exact parameter checks for the unconditional floor `e = 647,627,101` at
`n = 2^30`, `d = 2^26 - 1`. -/
theorem cond_core_floor_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    let e : ℕ := 647627101
    let t : ℕ := n - e
    let s : ℕ := 172000000
    let z : ℕ := 350093427
    ((2 * n + 1) * t + n - 1) / n = 852229447 ∧
    1 + e / (t - s + 1) = 3 ∧
    2 * n + 1 - 3 * (e + 1) = 204602343 ∧
    n + 6 * d < t + 3 * z ∧
    3 * (e + 1) < 2 * n + 1 := by
  norm_num

/-- Exact core-size and exclusion checks at the final predecessor
`e = 715,827,881`. -/
theorem cond_core_final_predecessor :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    let e : ℕ := 715827881
    let t : ℕ := n - e
    let Z : ℕ := 350457399
    t - e / 185 = 354044604 ∧
    t - e / 17 = 315806421 ∧
    n + 10 * d < 5 * Z ∧
    9 * d < 2 * (4 * Z - n) ∧
    n + 5 * d < t + 3 * Z := by
  norm_num

/-- Remaining uncovered label counts after removing one or two large heads at
the final predecessor `e = 715,827,881`. -/
theorem cond_core_uncovered_counts :
    let n : ℕ := 2 ^ 30
    let e : ℕ := 715827881
    2 * n + 1 - 2 * (e + 1) = 715827885 ∧
    2 * n + 1 - (e + 1) = 1431655767 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
