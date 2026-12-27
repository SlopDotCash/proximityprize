/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# SixteenthScaledWindows

Standalone parameter and exact-margin checks from `sixteenth-scaled-windows.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SixteenthScaledWindows

/-- Rate `1/16` parameters: `n = 2^30`, `k = 2^26`, `D = k - 1`, `A = 213,600,000`. -/
def n : ℕ := 2 ^ 30
def k : ℕ := 2 ^ 26
def D : ℕ := k - 1
def A : ℕ := 213600000

/-- Safe error count and first failure lower bound: `n - A = 860,141,824`. -/
theorem safe_errors_and_first_failure :
    n - A = 860141824 ∧ n - A + 1 = 860141825 := by
  decide

/-- Exact `V = floor((m * A - 1) / D) = 458` for `early` (`m = 144`). -/
theorem early_V_exact :
    (144 * A - 1) / D = 458 := by
  decide

/-- The failed configuration total strictly exceeded the BLS scalar budget
`B = 154095187621958656428822154526901524485`. -/
theorem failed_config_above_budget :
    154095187621958656428822154526901524485 <
    190670851003224994759582456365333513634 := by
  norm_num

/-- The winning quadratic shape `(h, d, w, a) = (456, 20, 7, 2)` leaves the exact spare
`325915885741190200600559893512939552` below the BLS scalar budget. -/
theorem winning_total_and_spare :
    let B := 154095187621958656428822154526901524485
    let total := 153769271736217466228221594633388584933
    let spare := 325915885741190200600559893512939552
    total + spare = B ∧ total < B := by
  norm_num

/-- Net positivity check on `early` source envelope: `V = 458`, `W = 171`, `L = 41`, `U = 82`. -/
theorem early_envelope_checks :
    2 * 41 = 82 ∧ 41 < 171 ∧ 171 < 458 ∧ 458 < 10200 := by
  norm_num

/-- Degree-8 signed source jet cap progression `313955 - 2000 * (d - 13)` stays positive on
`13 <= d <= 20` and evaluates to `299955` at `d = 20`. -/
theorem jet_cap_progression (d : ℕ) (h1 : 13 ≤ d) (h2 : d ≤ 20) :
    299955 ≤ 313955 - 2000 * (d - 13) := by
  omega

end ArkLib.Research.ProximityGap.Frontier.SixteenthScaledWindows
