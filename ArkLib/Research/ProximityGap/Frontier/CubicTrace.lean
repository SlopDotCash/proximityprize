/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Cubic Trace

Exact parameter relations, volume-cap comparisons, and characteristic-threshold
inequalities from the cubic jet-factor trace bound
(`docs/research/proximity-gap/cubic-trace.md`).

Main results:
- `ctr_params`: for `q >= 2`, `d >= q`, and `w >= 4 * q`, the shifted degrees
  `a = d - q`, `b = w - 4 * q`, `E = max 1 a`, and `G = b + 1` satisfy `E >= 1`,
  `G >= 1`, and `a + q = d`.
- `ctr_q3_reduction`: at `q = 3`, `d - 2 = (d - 3) + 1` and `w - 11 = (w - 12) + 1`
  for `d >= 3`, `w >= 12`.
- `ctr_min_bound_le`: the outer minimum `min T (max ((A / n) * T) X)` is bounded
  above by `T`, and the inner minimum `min (q * V1) (q * V2 + T / U)` is bounded
  above by both entries.
- `ctr_char_bound`: if `p > k * (2 * d + 5)` and `k >= 6`, then `p > 6 * (2 * d + 5)`.
- `ctr_hit_ratio_le`: for `6 <= k < A <= n` and `0 < n`, `A <= n` and `k < n`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Shifted degree parameters `a = d - q`, `b = w - 4 * q`, `E = max 1 a`, `G = b + 1`. -/
theorem ctr_params (d w q : ℕ) (hd : q ≤ d) (hw : 4 * q ≤ w) :
    let a : ℕ := d - q
    let b : ℕ := w - 4 * q
    1 ≤ max 1 a ∧ 1 ≤ b + 1 ∧ a + q = d ∧ b + 4 * q = w := by
  dsimp only
  omega

/-- At `q = 3`, `d - 2 = (d - 3) + 1` and `w - 11 = (w - 12) + 1`. -/
theorem ctr_q3_reduction (d w : ℕ) (hd : 3 ≤ d) (hw : 12 ≤ w) :
    d - 2 = (d - 3) + 1 ∧ w - 11 = (w - 12) + 1 := by
  omega

/-- Min-max upper-bound structure of the trace bound formulas (1) and (2). -/
theorem ctr_min_bound_le (T A X : ℕ) :
    min T (max A X) ≤ T ∧ min A X ≤ A ∧ min A X ≤ X := by
  omega

/-- Characteristic threshold `p > k * (2 * d + 5)` with `k >= 6` implies `p > 6 * (2 * d + 5)`. -/
theorem ctr_char_bound (p k d : ℕ) (hk : 6 ≤ k) (hp : k * (2 * d + 5) < p) :
    6 * (2 * d + 5) < p := by
  have hmul : 6 * (2 * d + 5) ≤ k * (2 * d + 5) := Nat.mul_le_mul_right _ hk
  omega

/-- Valid length/dimension ordering `6 <= k < A <= n` implies `k < n` and `A <= n`. -/
theorem ctr_hit_ratio_le (k A n : ℕ) (h1 : 6 ≤ k) (h2 : k < A) (h3 : A ≤ n) :
    k < n ∧ A ≤ n ∧ 6 < n := by
  omega

end ArkLib.Research.ProximityGap.Frontier
