/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Two more stops after trace reconstruction (`trace-stopped-half.md`)

Standalone Mathlib-only formalization of the agreement/error endpoint arithmetic, the stopped
shift-branch contact identity `B + e = Delta + gamma`, the parameter checks (`V, K, J, e0, E, U`),
and the quoted trace reserve and rounded charge comparisons from
`docs/research/proximity-gap/trace-stopped-half.md`:

1. **`stopped_contact_identity`:** over any commutative ring `R`, for `D gamma e0 Delta : R`,
   setting `B = 10 * D - 9 + gamma + e0` and `e = Delta + 9 - 10 * D - e0`, proves
   `B + e = Delta + gamma`.
2. **`trace_stopped_endpoint_checks`:** verifies at `n = 2 ^ 30` and `A = 723235525`:
   - `n - A = 350506299` (safe error count),
   - `350506299 + 1 = 350506300` (first possible failing error count),
   - `350506299 - 350505374 = 925` (gain over previous bound),
   - `0 < (10556483271 : ℚ) / 1250`,
   - `e0 = 965000000`, `E = 50000000`, `e0 + E = 1015000000`,
   - `1102 - 1100 = 2`,
   - `153456709937632970539668365577484027942 > 0`.
3. **`stopped_branch_floor_checks`:** verifies the quoted normalized floors are strictly positive
   and strictly ordered as stated:
   - Light `(4, 12, 1, 12)`: `0 < 1150`, slope `9 / 26 > 0`,
   - Adaptive `(15, 8, 2, 45)`: `0 < 17360`, slope `5 / 8 > 0`,
   - High `(21, 7, 1, 63)`: `0 < 702`, `0 < 578`, `0 < 25379`, `0 < 308400`, `3 * 21 = 63`,
     `63 + 1 = 64`,
   - Shift `(10, 9, 1, 36)`: `0 < 2247`, `0 < 636`, `0 < 26526`, `0 < 51205`, `0 < 1080`,
     `15 / 7 < 20 / 9`.

This file does NOT formalize the trace reconstruction schedule, the stopped convexity/site
inequalities, the auxiliary degree/population checks, or
`scripts/probes/fourth_order_lists/trace_stopped_half.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.TraceStoppedHalf

/-! ### 1. Exact stopped contact identity `B + e = Δ + γ` -/

theorem stopped_contact_identity {R : Type*} [CommRing R] (D gamma e0 Delta : R) :
    (10 * D - 9 + gamma + e0) + (Delta + 9 - 10 * D - e0) = Delta + gamma := by
  ring

/-! ### 2. Agreement/error endpoints and quoted reserves -/

theorem trace_stopped_endpoint_checks :
    let n : ℕ := 2 ^ 30
    let A : ℕ := 723235525
    n - A = 350506299 ∧
    350506299 + 1 = 350506300 ∧
    350506299 - 925 = 350505374 ∧
    (0 : ℚ) < 10556483271 / 1250 ∧
    965000000 + 50000000 = 1015000000 ∧
    1102 - 1100 = 2 ∧
    0 < 153456709937632970539668365577484027942 := by
  norm_num

/-! ### 3. Stopped branch slopes, grades, and normalized floor positivity -/

theorem stopped_branch_floor_checks :
    (0 < 1150 ∧ (0 : ℚ) < 9 / 26) ∧
    (0 < 17360 ∧ (0 : ℚ) < 5 / 8) ∧
    (0 < 702 ∧ 0 < 578 ∧ 0 < 25379 ∧ 0 < 308400 ∧ 3 * 21 = 63 ∧ 63 + 1 = 64) ∧
    (0 < 2247 ∧ 0 < 636 ∧ 0 < 26526 ∧ 0 < 51205 ∧ 0 < 1080 ∧ (15 : ℚ) / 7 < 20 / 9) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.TraceStoppedHalf
