/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reusing high-order contacts in the quarter-rate discriminant sum

Arithmetic implications used by `quarter-high-tail.md`. The two inequalities
in `Failed` are hypotheses from the finite comparison, not MCA axioms.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterHighTail

/-- The counts correspond to orders at most three, at most five, at least
seven and at least eight respectively. The last variable is the excess. -/
structure Failed (a u b c E : ℚ) : Prop where
  ha : 0 ≤ a
  hu : 0 ≤ u
  hc : 0 ≤ c
  he : 0 ≤ E
  base : 1700000 * (u + c) + 1073741824 * E / 500 ≤ 70000 * 1073741824
  tilt : 1882000 * 1073741824 - 3622000 * b - 2472000 * c +
      5300000 * u + 14000000 * a + 10240000 * E ≤ 70000 * 1073741824

variable {a u b c E : ℚ}

theorem Failed.away (h : Failed a u b c E) : u + c < 45000000 ∧ E ≤ 35000000 := by
  constructor
  · linarith [h.he, h.base]
  · linarith [h.hu, h.hc, h.base]

/-- The lower-contact bonus covers the loss of those sites in both order sums. -/
theorem Failed.high (h : Failed a u b c E) :
    37 / 20 * 268435455 + 27 / 10 * E + 2 * u < b := by
  linarith [h.away.1, h.tilt, h.hu, h.he, h.ha]

/-- The fourth-power branch also controls the leading coefficient. -/
theorem Failed.fourth (h : Failed a u b c E) (hc : c ≤ E + a) :
    2 * (268435455 + E + a) < b := by
  linarith [h.tilt, h.hu, h.he, h.ha]

theorem Failed.second (h : Failed a u b c E) :
    3 * (8 * 268435455 + E) * 1073741824 <
      4 * 268435455 * (6 * (1073741824 - u) + b) := by
  linarith [h.high, h.away.1, h.hc, h.he, h.away.2]

theorem Failed.third (h : Failed a u b c E) :
    15 * (9 * 268435455 + E) * 1073741824 <
      8 * 268435455 * (16 * (1073741824 - u) + 3 * b) := by
  linarith [h.high, h.away.1, h.hc, h.he]

/-- A graph point above order seven keeps its Base contribution. Only
orders six and seven receive a reduction in the local cutoff. -/
theorem point_charge (g : ℕ) (onGraph : Prop) [Decidable onGraph]
    (h : onGraph → 6 ≤ g) :
    (if onGraph then (3800000 : ℚ) else 0) - (if 8 ≤ g then 2100000 else 0) ≤
      (if onGraph ∧ g ≤ 7 then 3800000 else 0) + (if 8 ≤ g then 1700000 else 0) ∧
    (onGraph ∧ g ≤ 7 → g = 6 ∨ g = 7) := by
  constructor
  · by_cases ht : 8 ≤ g
    · have hn : ¬g ≤ 7 := by omega
      by_cases hg : onGraph <;> norm_num [ht, hn, hg]
    · have hl : g ≤ 7 := by omega
      simp [ht, hl]
  · rintro ⟨hg, hl⟩
    have := h hg
    omega

/-- Sum the charge over an arbitrary finite labelled domain. -/
theorem graph_charge {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (J : ι → Prop) [DecidablePred J] (h : ∀ x ∈ s, J x → 6 ≤ g x) :
    (∑ x ∈ s, if J x then (3800000 : ℚ) else 0) -
      (∑ x ∈ s, if 8 ≤ g x then 2100000 else 0) ≤
    (∑ x ∈ s, if J x ∧ g x ≤ 7 then 3800000 else 0) +
      (∑ x ∈ s, if 8 ≤ g x then 1700000 else 0) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x hx => (point_charge (g x) (J x) (h x hx)).1

/-- Even the worst admissible loss pays for the decreased orders on each witness. -/
theorem Failed.net (h : Failed a u b c E) (r j : ℚ) (hr : 1 ≤ r)
    (hj : 5 / 8 * r * 1073741824 < j) :
    70000 * 1073741824 + 10000 * r * 268435455 * 1073741824 / 1231150 <
      3800000 * j - 2100000 * c := by
  linarith [h.away.1, h.hu]

theorem budget :
    (154079295661146410198550423276220002270 : ℕ) + 214 * 2 ^ 28 + 2 ^ 30 <
      154095187621958656428822154526901524485 := by
  norm_num

#print axioms Failed.away
#print axioms Failed.high
#print axioms Failed.fourth
#print axioms Failed.second
#print axioms Failed.third
#print axioms point_charge
#print axioms graph_charge
#print axioms Failed.net
#print axioms budget

end ProximityGap.QuarterHighTail
