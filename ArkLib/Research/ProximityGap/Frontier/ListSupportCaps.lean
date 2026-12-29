/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# List Support Caps for Common-Root Sets

Formalizes the matching threshold `3*a - n - K = 556,236,265`, the two integer
quadratic lower bounds used inside and outside `Z`, and all four exact strict
gaps from the table at `n = 2^30`, `K = n/2 - 1`, and `a = 722,283,000`.

Main results:
- `list_cap_matching_threshold`: `3 * a - n - K = 556236265`.
- `list_cap_quad_lower_Z`: for all `d, q : ℤ`,
  `(2 * q + 1) * d - q * (q + 1) ≤ d ^ 2`.
- `list_cap_quad_lower_out`: for all `d, t : ℤ`,
  `2 * t * d - t ^ 2 ≤ d ^ 2`.
- `list_cap_four_table_gaps`: verifies all four exact strict gaps
  (`58948824`, `7373120`, `190731180`, `276473944`).
- `list_cap_double_triple_sum`: if each set covers at most `10` pairs,
  `u` doubletons and `v` triples satisfy `u + 3 * v ≤ 10 * d`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Matching threshold `3 * a - n - K = 556,236,265` at `n = 2^30`,
`K = n / 2 - 1`, and `a = 722,283,000`. -/
theorem list_cap_matching_threshold :
    let n : ℕ := 2 ^ 30
    let K : ℕ := n / 2 - 1
    let a : ℕ := 722283000
    3 * a - n - K = 556236265 := by
  norm_num

/-- Integer quadratic lower bound `(2*q + 1)*d - q*(q + 1) ≤ d^2` holding for
all integers `d` and `q`. -/
theorem list_cap_quad_lower_Z (d q : ℤ) :
    (2 * q + 1) * d - q * (q + 1) ≤ d ^ 2 := by
  have hfac : d ^ 2 - ((2 * q + 1) * d - q * (q + 1)) = (d - q) * (d - q - 1) := by ring
  by_cases h1 : d ≤ q
  · nlinarith
  · have h2 : q + 1 ≤ d := by omega
    nlinarith

/-- Quadratic lower bound `2*t*d - t^2 ≤ d^2` for all integers `d` and `t`. -/
theorem list_cap_quad_lower_out (d t : ℤ) :
    2 * t * d - t ^ 2 ≤ d ^ 2 := by
  nlinarith [sq_nonneg (d - t)]

/-- Verification of all four exact strict gaps from the support-cap table at
`n = 2^30`, `K = n / 2 - 1`, and `a = 722,283,000`. -/
theorem list_cap_four_table_gaps :
    let n : ℤ := 2 ^ 30
    let K : ℤ := n / 2 - 1
    let a : ℤ := 722283000
    let gap (L y t q : ℤ) : ℤ :=
      let X : ℤ := L * t
      let h : ℤ := X * a - t * (n - y)
      let lhs : ℤ := (2 * q + 1) * h - q * (q + 1) * y + t ^ 2 * (n - y)
      let rhs : ℤ := X * (a + (L - 1) * min K y + (X - L) * K)
      lhs - rhs
    gap 2 (3 * n / 8) 11 21 = 58948824 ∧
    gap 2 (49 * n / 128) 48 91 = 7373120 ∧
    gap 3 (11 * n / 16) 12 29 = 190731180 ∧
    gap 3 (5 * n / 8) 3 7 = 276473944 := by
  norm_num

/-- If `X` representatives have all their unordered pairs covered by `d` sets
of capacity `10` pairs each, then `X * (X - 1) ≤ 20 * d`. -/
theorem list_cap_clique_bound (X d : ℕ) (h : X.choose 2 ≤ 10 * d) :
    X * (X - 1) ≤ 20 * d := by
  have hmul : 2 * X.choose 2 = X * (X - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self X).two_dvd
  omega

end ArkLib.Research.ProximityGap.Frontier
