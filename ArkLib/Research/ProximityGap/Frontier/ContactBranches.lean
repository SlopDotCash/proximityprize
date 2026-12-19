/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Local intersection prices for repeated factors in a quadratic differential equation

The normalization and tangent-cone facts in `contact-branches.md` supply the hypotheses.
For a branch with parameters `u,S`, write `m = min (ord u) (ord S)` and
`z = min m (ord u - m)`. Their sums are the ordinary order and the increase in
vertical order. The results below turn branch and monomial estimates into the
two global charges without assuming smooth branches.
-/

set_option autoImplicit false
namespace ProximityGap.ContactBranches

/-- At degree `o - 2`, a vertical branch forces at least `2m - 1` powers of `u`
by the tangent cone and at least two by the vertical order. -/
theorem lowestTerm {m z i : ℕ} (hm : 0 < m) (hz : 0 < z)
    (hi : 2 ≤ i) (ht : 2 * m ≤ i + 1) :
    m + z ≤ i * z := by
  by_cases h : m = 1
  · subst m
    nlinarith
  · have : 2 ≤ m := by omega
    nlinarith [Nat.mul_le_mul_right z ht, Nat.mul_le_mul ((show 1 ≤ m - 1 by omega))
      (show 1 ≤ z by omega), Nat.mul_le_mul_right m (show 1 ≤ z by omega)]

/-- A monomial `u^i S^j` in the corrected coefficient on a vertical branch.
The hypotheses are ordinary order, vertical order and the extra divisibility
only for the lowest possible homogeneous degree. -/
theorem verticalTerm {o m z i j : ℕ} (ho : 0 < o) (hm : 0 < m)
    (hz : 0 < z) (hz' : z ≤ m) (hdeg : o ≤ i + j + 2) (hv : o ≤ 2 * i + j)
    (ht : o = i + j + 2 → 2 * m ≤ i + 1) :
    (o - 1) * m + z ≤ i * (m + z) + j * m := by
  by_cases h : o = i + j + 2
  · have low := lowestTerm hm hz (show 2 ≤ i by omega) (ht h)
    nlinarith [Nat.mul_le_mul_right m (show o - 1 ≤ i + j + 1 by omega)]
  by_cases hi : 0 < i
  · nlinarith [Nat.mul_le_mul_right z hi, Nat.mul_le_mul_right m
      (show o - 1 ≤ i + j by omega)]
  · nlinarith [Nat.mul_le_mul_right m (show o - 1 + 1 ≤ i + j by omega)]

variable {ι : Type*} {s : Finset ι} {m z A B : ι → ℕ} {o p : ℕ}

/-- Sum the two lower estimates on the shared piece. Where `z = m`, division
by `u²` need not help, so the ordinary order supplies the second estimate. -/
theorem shared (hp : o ≤ p + 2)
    (ha : ∀ x ∈ s, p * m x ≤ A x)
    (hc : ∀ x ∈ s, z x < m x → (o + 2) * m x ≤ A x + 2 * (m x + z x)) :
    max (p * ∑ x ∈ s, m x) (o * (∑ x ∈ s, m x) - 2 * ∑ x ∈ s, z x)
      ≤ ∑ x ∈ s, A x := by
  refine max_le ?_ (Nat.sub_le_iff_le_add.mpr ?_)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum ha
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  by_cases h : z x < m x
  · nlinarith [hc x hx h]
  · nlinarith [ha x hx, Nat.mul_le_mul_right (m x) hp]

/-- On the coprime piece, `horizontal` follows from the first radial relation.
For the vertical branches it suffices to bound one monomial of the corrected
coefficient whose order is no greater than that of the restriction. -/
theorem coprime (hm : ∀ x ∈ s, 0 < m x) (hz : ∀ x ∈ s, z x ≤ m x)
    (horizontal : ∀ x ∈ s, z x = 0 → (o - 1) * m x ≤ B x)
    (vertical : ∀ x ∈ s, 0 < o → 0 < z x → ∃ i j : ℕ,
      o ≤ i + j + 2 ∧ o ≤ 2 * i + j ∧ (o = i + j + 2 → 2 * m x ≤ i + 1) ∧
      i * (m x + z x) + j * m x ≤ B x) :
    (o - 1) * (∑ x ∈ s, m x) + (if 0 < o then ∑ x ∈ s, z x else 0)
      ≤ ∑ x ∈ s, B x := by
  by_cases ho : 0 < o
  · rw [ite_eq_left ho, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    by_cases h : z x = 0
    · simpa [h] using horizontal x hx h
    obtain ⟨i, j, hd, hv, ht, hb⟩ := vertical x hx ho (Nat.pos_of_ne_zero h)
    exact (verticalTerm ho (hm x hx) (Nat.pos_of_ne_zero h) (hz x hx) hd hv ht).trans hb
  · simp [show o = 0 by omega]

#print axioms shared
#print axioms coprime

end ProximityGap.ContactBranches
