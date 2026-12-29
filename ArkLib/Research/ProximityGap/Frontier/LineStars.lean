-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/line-stars.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LineStars

/-!
# Eliminating Four Disjoint `K_{1,3}` Stars on Sixteen Sites

Standalone combinatorial and algebraic verification of the counting identities
and cross-ratio product elimination from `line-stars.md`.
-/

/-- Total unordered pairs on `16` sites is `C(16, 2) = 120`. -/
theorem ls_pairs_16 : Nat.choose 16 2 = 120 := by
  decide

/-- Four disjoint `K_{1,3}` stars use `12` edges, leaving `(120 - 12)/3 = 36` triples. -/
theorem ls_triple_count :
    4 * 3 = 12 ∧ (120 - 12) / 3 = 36 ∧ 3 * 36 + 12 = 120 := by
  norm_num

/-- Removing `{a, b, c, h}` leaves `12` sites partitioned into `6 + 6`. -/
theorem ls_bipartition_size :
    16 - 4 = 12 ∧ 6 + 6 = 12 := by
  norm_num

/-- Number of unordered bipartitions fixing one element is `C(11, 5) = 462`. -/
theorem ls_bipartition_count : Nat.choose 11 5 = 462 := by
  decide

/-- Eliminating equal nonzero ordinate ratios `yU/yV = xUa/xVa = xUb/xVb`
yields `xUa/xUb = xVa/xVb`. -/
theorem ls_eliminate_ordinates {K : Type*} [Field K]
    (yU yV xUa xVa xUb xVb : K)
    (hxVa : xVa ≠ 0) (hxVb : xVb ≠ 0) (hxUb : xUb ≠ 0)
    (ha : yU / yV = xUa / xVa) (hb : yU / yV = xUb / xVb) :
    xUa / xUb = xVa / xVb := by
  have heq : xUa / xVa = xUb / xVb := ha.symm.trans hb
  field_simp [hxVa, hxVb, hxUb] at heq ⊢
  exact heq

end ArkLib.Research.ProximityGap.Frontier.LineStars
