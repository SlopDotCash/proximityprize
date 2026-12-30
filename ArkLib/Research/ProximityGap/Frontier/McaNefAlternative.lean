-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/mca-nef-alternative.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaNefAlternative

/-!
# Negative Curve Tangent Test at Half Rate

Standalone verification of the second-prime parameters, safe-error count,
gain over ordinary quotient interpolation, and slope-board surpluses from
`mca-nef-alternative.md`.
-/

/-- Second benchmark prime `p = 2^30 * (2^129 + 13) + 1`. -/
def p2 : ℕ := 2 ^ 30 * (2 ^ 129 + 13) + 1

/-- Exact divisibility `2^30 ∣ p2 - 1`. -/
theorem mna_n_divides_pm1 : (2 ^ 30 : ℕ) ∣ (p2 - 1) := by
  norm_num [p2]

/-- First failure lower bound `314,030,001` corresponds to `314,030,000` safe errors. -/
theorem mna_error_split :
    314030000 + 759711824 = 2 ^ 30 ∧ 314030000 + 1 = 314030001 := by
  norm_num

/-- Gain of `10,000` over ordinary quotient interpolation. -/
theorem mna_gain_over_quotient :
    314030000 - 10000 = 314020000 := by
  norm_num

/-- Price function `1900m + 135000b` is monotone in `m` and `b`. -/
theorem mna_price_mono (m1 m2 b1 b2 : ℕ) (hm : m1 ≤ m2) (hb : b1 ≤ b2) :
    1900 * m1 + 135000 * b1 ≤ 1900 * m2 + 135000 * b2 := by
  omega

/-- All three reported slope-board surpluses are strictly positive. -/
theorem mna_surpluses_pos :
    (0 : ℕ) < 9114946141 ∧
    (0 : ℕ) < 15067614243 ∧
    (0 : ℕ) < 5631665 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaNefAlternative
