/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Normalized Differential Curve List Budgets

Formalizes the arithmetic and superadditivity identities underlying the
first-order differential curve list bound
`2*b*v - v^2 + b + d*(4*b*v - 2*b - 2*v^2) + v*(n - d)/(t - d)`
and checks all eight exact finite budget comparisons at `n = 2^30`.

Main results:
- `first_order_singular_charge_superadd`: superadditivity of `2*B*s - s^2` on
  `0 ≤ s ≤ B`.
- `first_order_pole_inc_superadd`: exact cross-term identity and
  superadditivity of `4*B*s - 2*B - 2*s^2` on `0 ≤ s ≤ B`.
- `first_order_riemann_hurwitz_arith`: exact arithmetic form of the plane
  ramification bound `R ≤ (s - 1) * (2 * B - s)`.
- `first_order_four_primary_budgets`: checks all four primary budgets
  `(81n, 53n, 32n, 20n)` at `n = 2^30`.
- `first_order_four_existing_budgets`: checks all four existing field budgets
  `(89n, 59n, 35n, 22n)` at `n = 2^30`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- The singular solution jet bound `2*B*s - s^2` is superadditive on the cone
`0 ≤ s ≤ B`. -/
theorem first_order_singular_charge_superadd (B1 s1 B2 s2 : ℤ)
    (h1 : s1 ≤ B1) (h2 : s2 ≤ B2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) :
    (2 * B1 * s1 - s1 ^ 2) + (2 * B2 * s2 - s2 ^ 2) ≤
      2 * (B1 + B2) * (s1 + s2) - (s1 + s2) ^ 2 := by
  have hcross : 0 ≤ 2 * (B1 * s2 + B2 * s1 - s1 * s2) := by
    nlinarith
  linarith

/-- The per-derivative pole increase bound `4*B*s - 2*B - 2*s^2` has exact
cross term `4*(B1*s2 + B2*s1 - s1*s2)` and is superadditive on `0 ≤ s ≤ B`. -/
theorem first_order_pole_inc_superadd (B1 s1 B2 s2 : ℤ)
    (h1 : s1 ≤ B1) (h2 : s2 ≤ B2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) :
    (4 * (B1 + B2) * (s1 + s2) - 2 * (B1 + B2) - 2 * (s1 + s2) ^ 2) -
      (4 * B1 * s1 - 2 * B1 - 2 * s1 ^ 2) -
      (4 * B2 * s2 - 2 * B2 - 2 * s2 ^ 2) =
      4 * (B1 * s2 + B2 * s1 - s1 * s2) ∧
    (4 * B1 * s1 - 2 * B1 - 2 * s1 ^ 2) + (4 * B2 * s2 - 2 * B2 - 2 * s2 ^ 2) ≤
      4 * (B1 + B2) * (s1 + s2) - 2 * (B1 + B2) - 2 * (s1 + s2) ^ 2 := by
  constructor
  · ring
  · nlinarith

/-- Exact algebraic form of the Riemann-Hurwitz ramification bound after
subtracting the multiplicity contribution `(B - s) * (B - s - 1) / 2` at
`[0 : 1 : 0]` from the plane arithmetic genus `(B - 1) * (B - 2) / 2`. -/
theorem first_order_riemann_hurwitz_arith (B s : ℤ) :
    ((B - 1) * (B - 2) - (B - s) * (B - s - 1)) + 2 * (s - 1) =
      (s - 1) * (2 * B - s) := by
  ring

/-- Cleared-denominator verification of the normalized-curve list bound for the
four primary budgets `(81n, 53n, 32n, 20n)` at `n = 2^30`. -/
theorem first_order_four_primary_budgets :
    let n : ℕ := 2 ^ 30
    let ok (c e b v k : ℕ) : Prop :=
      let d : ℕ := k - 1
      let t : ℕ := n - e
      (2 * b * v + b + d * (4 * b * v) - v ^ 2 - d * (2 * b + 2 * v ^ 2)) * (t - d) +
        v * (n - d) ≤ c * n * (t - d)
    ok 81 318582739 18 3 (n / 2) ∧
    ok 53 547807172 23 3 (n / 4) ∧
    ok 32 706542381 27 3 (n / 8) ∧
    ok 20 816890638 25 4 (n / 16) := by
  norm_num

/-- Cleared-denominator verification of the normalized-curve list bound for the
four existing field budgets `(89n, 59n, 35n, 22n)` at `n = 2^30`. -/
theorem first_order_four_existing_budgets :
    let n : ℕ := 2 ^ 30
    let ok (c e b v k : ℕ) : Prop :=
      let d : ℕ := k - 1
      let t : ℕ := n - e
      (2 * b * v + b + d * (4 * b * v) - v ^ 2 - d * (2 * b + 2 * v ^ 2)) * (t - d) +
        v * (n - d) ≤ c * n * (t - d)
    ok 89 319220543 19 3 (n / 2) ∧
    ok 59 548801377 19 4 (n / 4) ∧
    ok 35 708016270 22 4 (n / 8) ∧
    ok 22 818211920 27 4 (n / 16) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
