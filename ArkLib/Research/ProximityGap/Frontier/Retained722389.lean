/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Retained722389

Standalone arithmetic and exact-margin checks from `retained-722389.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Retained722389

/-- Half-rate parameters `n = 2^30`, `D = 2^29 - 1`, `A = 722389251`, `gamma = A - D + 4`. -/
def n : ℕ := 2 ^ 30
def D : ℕ := 2 ^ 29 - 1
def A : ℕ := 722389251
def gamma : ℕ := A - D + 4

/-- Exact values of `gamma = 185518344` and first failing error count `n - A = 351352573`
(so strictly above `A` starts at `351352574` errors when `n - A + 1 = 351352574`). -/
theorem parameter_identities :
    gamma = 185518344 ∧ n - A = 351352573 ∧ n - A + 1 = 351352574 := by
  decide

/-- Both slope ratios `a/b = 1/3` and `a/b = 19/55` satisfy `a * D <= b * gamma`. -/
theorem slope_ratio_checks :
    1 * D ≤ 3 * gamma ∧ 19 * D ≤ 55 * gamma := by
  decide

/-- Exact row-four margin check: `Ssub / M = 88` with strictly positive remainder,
so `ceil(Ssub / M) = 89`. -/
theorem row_four_exact_margin :
    let M : ℕ := 1662665492365923585366842603840254328847
    let Ssub : ℕ := 146711844411551663366547809740243084543682
    Ssub / M = 88 ∧ 0 < Ssub % M := by
  dsimp only
  constructor <;> norm_num

/-- Population contradiction check: the maximum cofactor charge across all 10 primary tests
is strictly less than the required regular population `R`. -/
theorem cofactor_charge_below_R :
    139117813912270834627378140436787655112 <
    146759943553630590310599705471681762236 := by
  norm_num

/-- Triple charge contradiction check: the largest charge over all 55 triples (at `(1, 9, 24)`)
is strictly less than `R`. -/
theorem max_triple_charge_below_R :
    7757159263955670273527207422825267248 <
    146759943553630590310599705471681762236 := by
  norm_num

/-- Doubled support cost at `(q, w, d) = (1, 10, 26)` is strictly below the largest affine
charge. -/
theorem doubled_support_below_affine_charge :
    189615994407571476870283031803854848 <
    220449009986438626617427683402137600 := by
  norm_num

/-- Weight-nine/ten surplus delta: `722389251 - 722000000 = 389251`. -/
theorem agreement_delta_from_722m : A - 722000000 = 389251 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.Retained722389
