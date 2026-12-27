/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# NamedPoleTransport

Standalone exact-count and agreement checks from `named-pole-transport.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.NamedPoleTransport

/-- Slice size `h = 2^23 = 8388608` at `n = 2^30`. -/
def h : ℕ := 2 ^ 23

/-- Budget check on the second named prime: `2,147,508,716` exceeds `2^31` by `25,068`. -/
theorem second_prime_budget_excess :
    2 ^ 31 + 25068 = 2147508716 ∧ 2 ^ 31 < 2147508716 := by
  decide

/-- Disjoint site allocation above `-1`: `10237 * 819 = 8384103 <= 8388608 = h`. -/
theorem opposite_site_allocation :
    10237 * 819 = 8384103 ∧ 8384103 ≤ h := by
  decide

/-- Total agreements per message: `68 * h + (h - 1) + 819 = 578,814,770`, leaving
at most `n - 578814770 = 494,927,054` errors. -/
theorem agreement_and_error_count :
    68 * h + (h - 1) + 819 = 578814770 ∧
    2 ^ 30 - 578814770 = 494927054 := by
  decide

/-- Degree bound check: `deg Q_T <= 63` and `deg H = h - 1` give `deg P_T <= 64 * h - 1`. -/
theorem degree_bound : (h - 1) + 63 * h = 64 * h - 1 := by
  decide

/-- Half-phase weight function `w_i` for heights `1 <= i <= 6`. -/
def wHalf : ℕ → ℕ
  | 1 => 0
  | 2 => 1
  | 3 => 32
  | 4 => 4
  | 5 => 32
  | 6 => 16
  | _ => 0

theorem wHalf_values :
    wHalf 1 = 0 ∧ wHalf 2 = 1 ∧ wHalf 3 = 32 ∧
    wHalf 4 = 4 ∧ wHalf 5 = 32 ∧ wHalf 6 = 16 := by
  decide

/-- Phase check at height `i = 6`: `(2^(8 - 6) - 1) = 3` matches the root recurrence
`e_L = (a - b) * 16 + 3 * e_R - 32 (mod 64)`. -/
theorem root_phase_multiplier :
    2 ^ (8 - 6) - 1 = 3 ∧ wHalf 6 = 16 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.NamedPoleTransport
