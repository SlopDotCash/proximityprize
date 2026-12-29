/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Rate-Sixteenth MCA Threshold Curve Arithmetic

Formalizes the exact jump endpoints, packing-cap step, two-core margin
`3*t - n - 3*d - 2*c ≥ 24,376`, upper moment cap `d + 351 = 67,109,214`, and
exact construction count identity `2*(t - 1) + 2*(n - 2*t + 2) = 2*(n - t) + 2`.

Main results:
- `rs16_packing_cap`: `z + L * max 1 (t - z) ≤ n` implies `L ≤ n - z`.
- `rs16_jump_and_margin`: verifies `e_0 = 503316480`, `2*e_0 + 2 = 1006632962`,
  and `3*t - n - 3*d - 2*c ≥ 24,376` at `E = 647626307, c = 1626881`.
- `rs16_upper_moment_cap`: `d + 660 * 570425344 / n ≤ d + 351 = 67109214`.
- `rs16_budget_endpoints`: checks the adjacent regime boundaries of the
  threshold table.
- `rs16_packing_identity`: `2*(t - 1) + 2*(n - 2*t + 2) = 2*(n - t) + 2`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Since `max 1 (t - z) ≥ 1`, the core-packing inequality gives `L ≤ n - z`. -/
theorem rs16_packing_cap (z L t n : ℕ)
    (hpack : z + L * max 1 (t - z) ≤ n) :
    L ≤ n - z := by
  have h1 : L ≤ L * max 1 (t - z) := by
    calc L = L * 1 := by ring
      _ ≤ L * max 1 (t - z) := Nat.mul_le_mul_left L (le_max_left _ _)
  omega

/-- Exact jump point `e_0 = 503,316,480`, plateau ceiling `1,006,632,962`,
and two-core outsider exclusion margin `≥ 24,376` at `E = 647,626,307`. -/
theorem rs16_jump_and_margin :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 26
    let d : ℕ := k - 1
    let e0 : ℕ := (n - k) / 2
    let E : ℕ := 647626307
    let t : ℕ := n - E
    let c : ℕ := 1626881
    e0 = 503316480 ∧
    2 * e0 + 2 = 1006632962 ∧
    n + 3 * d + 2 * c + 24376 ≤ 3 * t := by
  norm_num

/-- Upper triple-moment bound `d + 660 * 570425344 / n ≤ d + 351 = 67109214`. -/
theorem rs16_upper_moment_cap :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    d + 660 * 570425344 / n ≤ d + 351 ∧
    d + 351 = 67109214 := by
  norm_num

/-- Adjacent boundary checks for the three branches of the threshold curve. -/
theorem rs16_budget_endpoints :
    503316479 + 1 = 503316480 ∧
    1006632961 + 1 = 1006632962 ∧
    1295252617 = 2 * 647626308 + 1 ∧
    647626307 + 1 = 647626308 := by
  norm_num

/-- Exact label-count identity for the two-disjoint-core packing construction
above `n / 2`. -/
theorem rs16_packing_identity (n t : ℤ) :
    2 * (t - 1) + 2 * (n - 2 * t + 2) = 2 * (n - t) + 2 := by
  ring

end ArkLib.Research.ProximityGap.Frontier
