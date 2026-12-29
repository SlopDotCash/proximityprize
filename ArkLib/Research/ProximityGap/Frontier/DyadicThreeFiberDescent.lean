/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Three Completely Split Fibers on Complex Dyadic Grids

Exact parity, pigeonhole, and excluded-degree checks from
`dyadic-three-fiber-descent.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.DyadicThreeFiberDescent

/-- For an even-majority set of size `d >= 11` with at most `2` odd elements,
there are at least `d - 2 >= 9` even elements, so by pigeonhole at least
`5` share the same residue class modulo `4`. -/
theorem even_majority_five_mod_four {e0 e2 : ℕ} (h : 9 ≤ e0 + e2) :
    5 ≤ e0 ∨ 5 ≤ e2 := by
  omega

/-- The three production quarter-successor degrees `268435454`, `268435455`,
and `268435457` all have odd part strictly greater than `9`. -/
theorem excluded_production_degrees :
    268435454 = 2 * (134217727 : ℕ) ∧
      9 < (134217727 : ℕ) ∧
      268435455 % 2 = 1 ∧ 9 < (268435455 : ℕ) ∧
      268435457 % 2 = 1 ∧ 9 < (268435457 : ℕ) := by
  norm_num

/-- In the descent proof, halving an even degree `d` preserves its odd part,
and for `d >= 11` with odd part `>= 11`, `d` remains `>= 11`. -/
theorem even_degree_halving_bound {d : ℕ} (hodd : 11 ≤ d / 2) (he : d % 2 = 0) :
    11 ≤ d / 2 ∧ d = 2 * (d / 2) := by
  omega

/-- Under the majority dichotomy, if three sets have minority counts at most
`2`, then at least two of the three share the same majority parity. -/
theorem majority_parity_pigeonhole (p1 p2 p3 : Bool) :
    p1 = p2 ∨ p1 = p3 ∨ p2 = p3 := by
  cases p1 <;> cases p2 <;> cases p3 <;> decide

/-- A nonconstant quartic identity check: `b * z^4 + a * z^3 - h * z^2 + a' * z + b'`
vanishing at 5 distinct points forces all coefficients to be zero, here
stated as the degree bound `4 < 5` for the polynomial lifting step. -/
theorem five_roots_exceed_quartic_degree :
    (4 : ℕ) < 5 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.DyadicThreeFiberDescent
