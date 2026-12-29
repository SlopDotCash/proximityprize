/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Half-Rate Unrestricted Jet Safety Arithmetic

Formalizes the multiplicity-three interpolation dimension, the local jet
codimension affine upper bounds, the resultant-degree checks for `b = 2, 3, 4`,
positivity of all six endpoint bounds, and the final population cover below
the second-prime budget `2^31`.

Main results:
- `hruj_interp_dim`: verifies `(m + 1)*(h + 10 - 15*a) - 14*h + 30*a - 30 =
  42906080` at `h = 2^28`, `t = 791228368`, `m = 58`.
- `hruj_local_codim_bounds`: for all integers `i, b, mu` with `i ≤ b`,
  `(6*b - 5)*i - 3*b*(b - 1) ≤ i*(3*i - 2)` and
  `2*mu*i - i*(i - 1) ≤ 2*(mu - b + 1)*i + b*(b - 1)`.
- `hruj_resultant_degrees`: verifies `J = 2523` and `b*s + m*J ≤ 2*h*b` for
  `b = 2, 3, 4` at `mu = 1712`, `s = 536797744`.
- `hruj_endpoint_positivity`: all six table endpoint bounds are positive.
- `hruj_population_cover`: `58 + 4 * 536869650 = 2147478658 < 2^31`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact multiplicity-three interpolation dimension `42,906,080` at
`h = 2^28`, `t = 791,228,368`, `m = 58`. -/
theorem hruj_interp_dim :
    let h : ℤ := 2 ^ 28
    let n : ℤ := 4 * h
    let t : ℤ := 791228368
    let e : ℤ := n - t
    let a : ℤ := e - h
    let m : ℤ := 58
    a = 14078000 ∧
    (m + 1) * (h + 10 - 15 * a) - 14 * h + 30 * a - 30 = 42906080 := by
  norm_num

/-- Both affine local-codimension bounds follow directly from
`(b - i) * (b - i - 1) ≥ 0` for integers `i ≤ b`. -/
theorem hruj_local_codim_bounds (i b mu : ℤ) (hib : i ≤ b) :
    (6 * b - 5) * i - 3 * b * (b - 1) ≤ i * (3 * i - 2) ∧
    2 * mu * i - i * (i - 1) ≤ 2 * (mu - b + 1) * i + b * (b - 1) := by
  have hnonneg : 0 ≤ (b - i) * (b - i - 1) := by
    by_cases h : i = b
    · subst h; norm_num
    · have : 1 ≤ b - i := by omega
      nlinarith
  constructor <;> linarith

/-- Exact `J = 2523` and resultant-degree bounds `b*s + m*J ≤ 2*h*b` for
`b = 2, 3, 4`. -/
theorem hruj_resultant_degrees :
    let h : ℕ := 2 ^ 28
    let d : ℕ := 2 * h - 1
    let t : ℕ := 791228368
    let m : ℕ := 58
    let mu : ℕ := 1712
    let s : ℕ := 536797744
    let J : ℕ := (mu * t - 1) / d
    J = 2523 ∧
    2 * s + m * J ≤ 2 * h * 2 ∧
    3 * s + m * J ≤ 2 * h * 3 ∧
    4 * s + m * J ≤ 2 * h * 4 := by
  norm_num

/-- Positivity of all six integer-part endpoint bounds across `b = 2, 3, 4`. -/
theorem hruj_endpoint_positivity :
    0 < 44475670712101201886 ∧
    0 < 97565269241703132580 ∧
    0 < 17958281884818634333 ∧
    0 < 188044412403737204942 ∧
    0 < 2449811335392357 ∧
    0 < 65621072574830083068 := by
  norm_num

/-- Final factor-population cover stays `4,990` labels below the second-prime
budget `2^31`. -/
theorem hruj_population_cover :
    58 + 4 * 536869650 = 2147478658 ∧
    2147478658 < 2 ^ 31 ∧
    2 ^ 31 - 2147478658 = 4990 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
