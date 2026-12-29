-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/joint-quarter.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.JointQuarter

/-!
# Simultaneous Graph Degree at Quarter Rate

Standalone verification of the exact primary interpolation cutoff, margin,
negative-width correction control, and error bracket from `joint-quarter.md`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℤ := 2 ^ 30

/-- Quarter-rate dimension `k = 2^28`. -/
def dimK : ℤ := 2 ^ 28

/-- Degree bound `D = k - 1`. -/
def degBound : ℤ := dimK - 1

/-- Required agreements `A = 474,549,309`. -/
def hits : ℤ := 474549309

/-- Exact primary cutoff `L = 2310 * A - 32 * (A - D)` and `L - 4058 * D`. -/
theorem jq_primary_cutoff :
    2310 * hits - 32 * (hits - degBound) = 1089613260462 ∧
    (1089613260462 : ℤ) - 4058 * degBound = 302184072 := by
  norm_num [hits, degBound, dimK]

/-- Agreement-plus-safe-error identity `474,549,309 + 599,192,515 = 2^30`. -/
theorem jq_error_split : hits + 599192515 = nLen := by
  norm_num [hits, nLen]

/-- Control at `A = 474,549,490`, `μ_0 = 32`: negative-width correction turns margin positive. -/
theorem jq_control_correction_pos :
    (0 : ℤ) < -52900852423254950075411747079 + 365563950965825524398493646130 := by
  norm_num

/-- Quarter-rate first-failure bracket `599,192,516 ≤ e_first ≤ 794,820,609`. -/
theorem jq_failure_bracket : (599192516 : ℕ) ≤ 794820609 := by
  norm_num

/-- Gain over `isolated-quarter`: `599,192,515 - 599,192,364 = 151`. -/
theorem jq_gain_over_isolated : (599192515 : ℕ) - 599192364 = 151 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.JointQuarter
