/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Testing norm-one elliptic supports at the second named prime (`septic-elliptic-lift.md`)

Standalone Mathlib-only formalization of the elliptic family histogram checks, the `K_4`
four-saturated-edge lemma, the odd-cardinality antipodal exclusion, and the repeated-support
waste bound from `docs/research/proximity-gap/septic-elliptic-lift.md`:

1. **`elliptic_family_histogram_checks`:** verifies:
   - `5 + 5 + 16 + 10 + 10 = 46` (quoted counts of elliptic maps with `6, 7, 8, 9, 10` full
     fibers),
   - `63 * 127 = 8001` (projective relabelings `x ↦ u*x + v` with `1 ≤ u ≤ 63`, `0 ≤ v < 127`),
   - `128 - 14 = 114` (remaining sites outside two disjoint `7`-element supports),
   - `Nat.Prime 127` and `127 % 4 = 3`.
2. **`septic_quartet_two_adjacent_full_edges`:** for six edge root counts `e01..e23 ≤ 7` with
   `40 ≤ e01 + e02 + e03 + e12 + e13 + e23` (hence at least `4` edges equal `7`), proves that
   two distinct full (`= 7`) edges share a vertex (forming a triangle whose third edge has at least
   `5` roots).
3. **`repeated_full_support_waste_bound`:** if two distinct edges share a `7`-element full support
   (costing at least `7` wasted pair coincidences), the useful coincidence count is at most
   `42 - 7 = 35 < 40`.
4. **`seven_cannot_be_antipodal_on_both_parities`:** for `a b : ℕ` with `a + b = 7`, proves
   `¬(Even a ∧ Even b)` (so a `7`-element set cannot be closed under antipodal shifts on both
   exponent parities).

This file does NOT formalize the smooth Weierstrass curve enumeration over `F_127`, the
order-seven quotient abscissa formula, the `8,001` projective relabelings, the `1,599` surviving
pairs check over the named prime, or `scripts/probes/probe_septic_elliptic_lift.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SepticEllipticLift

/-! ### 1. Quoted counts and `F_127` relabeling parameters -/

theorem elliptic_family_histogram_checks :
    5 + 5 + 16 + 10 + 10 = 46 ∧
    63 * 127 = 8001 ∧
    128 - 14 = 114 ∧
    Nat.Prime 127 ∧
    127 % 4 = 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 2. `40` useful coincidences force two adjacent full edges with third edge `>= 5` -/

theorem septic_quartet_two_adjacent_full_edges (e01 e02 e03 e12 e13 e23 : ℕ)
    (h01 : e01 ≤ 7) (h02 : e02 ≤ 7) (h03 : e03 ≤ 7)
    (h12 : e12 ≤ 7) (h13 : e13 ≤ 7) (h23 : e23 ≤ 7)
    (hsum : 40 ≤ e01 + e02 + e03 + e12 + e13 + e23) :
    (e01 = 7 ∧ e02 = 7 ∧ 5 ≤ e12) ∨
    (e01 = 7 ∧ e03 = 7 ∧ 5 ≤ e13) ∨
    (e02 = 7 ∧ e03 = 7 ∧ 5 ≤ e23) ∨
    (e01 = 7 ∧ e12 = 7 ∧ 5 ≤ e02) ∨
    (e01 = 7 ∧ e13 = 7 ∧ 5 ≤ e03) ∨
    (e02 = 7 ∧ e12 = 7 ∧ 5 ≤ e01) ∨
    (e02 = 7 ∧ e23 = 7 ∧ 5 ≤ e03) ∨
    (e03 = 7 ∧ e13 = 7 ∧ 5 ≤ e01) ∨
    (e03 = 7 ∧ e23 = 7 ∧ 5 ≤ e02) ∨
    (e12 = 7 ∧ e13 = 7 ∧ 5 ≤ e23) ∨
    (e12 = 7 ∧ e23 = 7 ∧ 5 ≤ e13) ∨
    (e13 = 7 ∧ e23 = 7 ∧ 5 ≤ e12) := by
  omega

/-! ### 3. Repeated full support waste and odd-size antipodal obstruction -/

theorem repeated_full_support_waste_bound (C W : ℕ) (hCW : C + W ≤ 42) (hW : 7 ≤ W) :
    C ≤ 35 ∧ C < 40 := by
  omega

theorem seven_cannot_be_antipodal_on_both_parities (a b : ℕ) (h : a + b = 7) :
    ¬(Even a ∧ Even b) := by
  rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
  omega

end ArkLib.Research.ProximityGap.Frontier.SepticEllipticLift
