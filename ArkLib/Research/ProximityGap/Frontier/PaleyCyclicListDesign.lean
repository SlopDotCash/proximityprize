/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyCyclicListDesign

Standalone parameter and Gram-matrix arithmetic checks from `paley-cyclic-list-design.md`.
All statements are proved directly over `Nat` and `Int` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyCyclicListDesign

/-- Mersenne prime parameter `p = 2^61 - 1` and its complete prime-factor product check
for `p - 1`. -/
def p61 : ℕ := 2 ^ 61 - 1

theorem p61_pred_factorization :
    2 * 3 * 3 * 5 * 5 * 7 * 11 * 13 * 31 * 41 * 61 * 151 * 331 * 1321 = p61 - 1 := by
  decide

/-- Difference-set parameters `(k, lambda)` for both the binary Singer set `D` and the
quadratic residue set `Q` at `p = 2^61 - 1`. -/
theorem singer_paley_shared_params :
    2 ^ 60 - 1 = (p61 - 1) / 2 ∧
    2 ^ 59 - 1 = (p61 - 3) / 4 ∧
    (2 ^ 60 - 1) - (2 ^ 59 - 1) = (p61 + 1) / 4 := by
  decide

/-- Exact Hanson-Petridis product identity at coordinate set size `|A| = 2^30 - 1`:
`(2^30 - 1) * (2^30 + 1) = (p61 - 1) / 2`. -/
theorem perfect_shift_list_gap :
    (2 ^ 30 - 1) * (2 ^ 30 + 1) = (p61 - 1) / 2 := by
  decide

/-- Exact numeric values printed by the certificate script:
`a = 1073741823`, Singer list `2147483647`, quadratic bound `1073741825`. -/
theorem certificate_output_values :
    2 ^ 30 - 1 = 1073741823 ∧
    2 ^ (61 - 30) - 1 = 2147483647 ∧
    ((p61 - 1) / 2) / (2 ^ 30 - 1) = 1073741825 := by
  decide

/-- Strict separation: the Singer perfect-shift list is strictly larger than the Hanson-Petridis
quadratic-residue upper bound (`2^31 - 1 > 2^30 + 1`). -/
theorem singer_exceeds_quadratic_bound :
    ((p61 - 1) / 2) / (2 ^ 30 - 1) < 2 ^ (61 - 30) - 1 := by
  decide

/-- Difference-set parameter identity for any `p` with `p % 4 = 3`:
with `k = (p - 1) / 2` and `lam = (p - 3) / 4`, we have `4 * (k - lam) = p + 1`. -/
theorem gram_diagonal_identity (p : ℕ) (hp : p % 4 = 3) :
    4 * ((p - 1) / 2 - (p - 3) / 4) = p + 1 := by
  omega

/-- Congruence check: `2^61 - 1` satisfies `p61 % 4 = 3`, so the quadratic character defines
the directed Paley tournament. -/
theorem p61_mod_four : p61 % 4 = 3 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.PaleyCyclicListDesign
