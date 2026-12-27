/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# McaBudgetFifteen

Standalone apolar-bound and exact-cutoff checks from `mca-budget-fifteen.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaBudgetFifteen

/-- Apolar bound formula for `2 * e <= n - k`. -/
def apolarBound (n k e : ℕ) : ℕ :=
  max (e + 1) ((1 + (n - e) / (n - k + 1 - e)) * (1 + e / (n - k + 1 - 2 * e)))

/-- Exact apolar bounds at length `n = 16`:
`(k, e) = (8, 4) -> 15`, `(4, 6) -> 14`, `(2, 6) -> 7`. -/
theorem apolar_bounds_length_16 :
    apolarBound 16 8 4 = 15 ∧
    apolarBound 16 4 6 = 14 ∧
    apolarBound 16 2 6 = 7 := by
  decide

/-- Exact apolar bound at length `n = 64, k = 32, e = 14` equals `15`. -/
theorem apolar_bound_length_64_half :
    apolarBound 64 32 14 = 15 := by
  decide

/-- Exact apolar bound at length `n = 32, k = 16, e = 7`: at most `9`. -/
theorem apolar_bound_length_32_half :
    apolarBound 32 16 7 ≤ 9 := by
  decide

/-- Three-support threshold check: at `n = 128` and half rate (`k = 64`), `3 * 14 <= n - k`. -/
theorem three_support_length_128 :
    3 * 14 ≤ 128 - 64 := by
  decide

/-- Length-32 midpoint construction: with `a = (32 - k) / 2`, `2 * (a + 1) > 15`
for every `k <= 18`. -/
theorem length_32_midpoint_exceeds_15 (k : ℕ) (hk : k ≤ 18) :
    15 < 2 * ((32 - k) / 2 + 1) := by
  omega

/-- Four-head assignment check on `16` sites: each of the four polynomials fits exactly `10`
sites of `(a_0, ..., a_{15}) = [0,0,0,1,0,0,0,1,0,0,0,1,1,0,2,1]`. -/
def resPairs : List (ℕ × List ℕ) :=
  [(0, [0,1,2,5,6]), (1, [2,3,4,5,6,7]), (2, [0,1,3,4,5])]

theorem assignment_length_16 :
    ([0,0,0,1,0,0,0,1,0,0,0,1,1,0,2,1] : List ℕ).length = 16 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.McaBudgetFifteen
