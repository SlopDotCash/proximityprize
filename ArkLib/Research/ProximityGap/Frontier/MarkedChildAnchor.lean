-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/marked-child-anchor.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.MarkedChildAnchor

/-!
# More Anchor Slots by Reserving One Child

Standalone verification of the four field-size rows, pattern counts,
extra-agreement improvements, and `Q_8` ratio from `marked-child-anchor.md`.
-/

/-- Field threshold `Q_8`. -/
def q8 : ℕ :=
  115329186453127370978067218414388072386099214289843153627003818597064151924735

/-- `Q_8` is strictly between `99.60%` and `99.61%` of `2^256`. -/
theorem mca_q8_fraction :
    9960 * 2 ^ 256 < 10000 * q8 ∧ 10000 * q8 < 9961 * 2 ^ 256 := by
  norm_num [q8]

/-- Each row satisfies `extra_agreements + failure_at_or_before = 520,093,697`. -/
theorem mca_row_sum_constant :
    7 + 520093690 = 520093697 ∧
    8 + 520093689 = 520093697 ∧
    41 + 520093656 = 520093697 ∧
    53 + 520093644 = 520093697 := by
  norm_num

/-- Extra agreements gain `+2` over the earlier top reservation on the 3rd and 4th rows. -/
theorem mca_gains_over_top_res :
    41 - 39 = 2 ∧ 53 - 51 = 2 := by
  norm_num

/-- Pattern counts decrease strictly as field size drops. -/
theorem mca_patterns_strict_dec :
    (264194 : ℕ) > 262144 ∧
    (262144 : ℕ) > 50419 ∧
    (50419 : ℕ) > 39285 := by
  norm_num

/-- Smooth subgroup partition: `254` tree sites + `2` reserved anchors = `256`,
with `256 * 2^22 = 2^30`. -/
theorem mca_tree_partition :
    254 + 2 = 256 ∧ 256 * 2 ^ 22 = 2 ^ 30 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.MarkedChildAnchor
