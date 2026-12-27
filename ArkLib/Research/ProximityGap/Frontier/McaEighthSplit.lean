/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# McaEighthSplit

Standalone arithmetic and exact-budget checks from `mca-eighth-split.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaEighthSplit

/-- Eighth-rate parameters: `n = 2^30`, `k = 2^27`, `D = k - 1`, `A = 321,700,000`. -/
def n : ℕ := 2 ^ 30
def k : ℕ := 2 ^ 27
def D : ℕ := k - 1
def A : ℕ := 321700000

/-- Safe error count and first failure lower bound: `n - A = 752,041,824`. -/
theorem safe_errors_and_first_failure :
    n - A = 752041824 ∧ n - A + 1 = 752041825 := by
  decide

/-- Singleton contact-excess bound: for any `delta` with `4 * D <= delta < 8 * D`,
`(delta - 4 * D) / 3 <= 4 * D / 3 < A - D`. -/
theorem singleton_excess_caps (delta : ℕ) (hhi : delta < 8 * D) :
    (delta - 4 * D) / 3 ≤ 4 * D / 3 ∧ 4 * D / 3 < A - D := by
  constructor
  · omega
  · have : 4 * D / 3 = 178956969 := by decide
    have : A - D = 187482273 := by decide
    omega

/-- Range-one cap check: for `delta < 7 * D`, `(delta - 4 * D) / 3 <= D`. -/
theorem range_one_excess_cap (delta : ℕ) (hhi : delta < 7 * D) :
    (delta - 4 * D) / 3 ≤ D := by
  omega

/-- Exact budget and spare check from the verifier output. -/
theorem largest_total_and_spare :
    let B := 154095187621958656428822154526901524485
    let total := 154092132459570859908778611442956330681
    let spare := 3055162387796520043543083945193804
    total + spare = B ∧ total < B := by
  norm_num

/-- Unreserved prefix plus additional pair cost is strictly below the largest total. -/
theorem prefix_plus_pair_below_total :
    11426309011413364717286486349859778449 +
    126874437900016307300944448469058662912 <
    154092132459570859908778611442956330681 := by
  norm_num

/-- Direct + interval singleton shape count sum: `101,983 + 81,845 = 183,828`. -/
theorem singleton_shape_total :
    101983 + 81845 = 183828 := by
  norm_num

/-- Characteristic guard check: `25 * D < 2^32`. -/
theorem characteristic_guard_small :
    25 * D < 2 ^ 32 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.McaEighthSplit
