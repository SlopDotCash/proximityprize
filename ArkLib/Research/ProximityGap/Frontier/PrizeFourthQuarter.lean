/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Two adjacent root multiplicities determine a common rational value

A root of multiplicity at least r+1 kills a quadratic expression in the
top three coefficients. If enough fibres have such a root, the expression
vanishes everywhere. Its restriction to a fibre with an r-fold root is a
square, including when the leading coefficient vanishes. The application
uses r = 6 before removing a vertical factor and r = 2 after removing it.

The Taylor argument yielding these multiplicities, the interpolation
ranks, and the production label count are separate written arguments.
-/

namespace ProximityGap.PrizeFourthQuarter
open Polynomial

variable {F : Type*} [Field F]

/-- A fibre modelled by (Y - u)^r (a Y + b) has this quadratic invariant.
Here the third coefficient is doubled to avoid division by two. -/
theorem square_identity (a b r u : F) :
    (r + 1) * a * (r * (r - 1) * a * u ^ 2 - 2 * r * u * b) -
      r * (b - r * u * a) ^ 2 = -r * (b + u * a) ^ 2 := by
  ring

/-- Two adjacent multiplicity strata suffice for alignment. At each high
site the top coefficients are those of a pure power. At the target site
only the one-lower multiplicity is assumed. -/
theorem alignment (a b c : F[X]) (r : F) (hr : r ≠ 0) (d e : ℕ)
    (ha : a.natDegree ≤ e) (hb : b.natDegree ≤ e + d)
    (hc : c.natDegree ≤ e + 2 * d) (high : Finset F)
    (hsize : 2 * (d + e) < high.card)
    (pure : ∀ x ∈ high, ∃ u : F, b.eval x = -(r + 1) * u * a.eval x ∧
      c.eval x = (r + 1) * r * u ^ 2 * a.eval x)
    (x u y : F) (h1 : b.eval x = y - r * u * a.eval x)
    (h2 : c.eval x = r * (r - 1) * a.eval x * u ^ 2 - 2 * r * u * y) :
    (r + 1) * a.eval x * u + b.eval x = 0 := by
  let v := C (r + 1) * a * c - C r * b ^ 2
  have hv : v.natDegree ≤ 2 * (d + e) := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · have hh := natDegree_mul_le (p := C (r + 1) * a) (q := c)
      have h' := natDegree_mul_le (p := C (r + 1)) (q := a)
      rw [natDegree_C] at h'
      omega
    · have hh := natDegree_mul_le (p := C r) (q := b ^ 2)
      rw [natDegree_C, natDegree_pow] at hh
      omega
  have hz : v = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' v high _ (hv.trans_lt hsize)
    intro t ht
    obtain ⟨w, h3, h4⟩ := pure t ht
    simp only [v, eval_sub, eval_mul, eval_C, eval_pow, h3, h4]
    ring
  have hx : v.eval x = 0 := by rw [hz, eval_zero]
  simp only [v, eval_sub, eval_mul, eval_C, eval_pow, h1, h2, square_identity] at hx
  have hsq := (mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr hr)
  have hlin := sq_eq_zero_iff.mp hsq
  rw [h1]
  convert hlin using 1
  ring

/-- A polynomial witness hitting enough of the aligned sites satisfies a
single polynomial identity, even at exceptional roots of its denominator. -/
theorem rational_witness (a b P : F[X]) (r : F) (d e : ℕ)
    (ha : a.natDegree ≤ e) (hb : b.natDegree ≤ e + d) (hp : P.natDegree ≤ d)
    (hits : Finset F) (hcard : d + e < hits.card)
    (hit : ∀ x ∈ hits, (r + 1) * a.eval x * P.eval x + b.eval x = 0) :
    C (r + 1) * a * P + b = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ hits
  · intro x hx
    simpa only [eval_add, eval_mul, eval_C] using hit x hx
  · apply lt_of_le_of_lt _ hcard
    apply (natDegree_add_le _ _).trans
    apply max_le
    · have h := natDegree_mul_le (p := C (r + 1) * a) (q := P)
      have h' := natDegree_mul_le (p := C (r + 1)) (q := a)
      rw [natDegree_C] at h'
      omega
    · omega

/-- The numerical alternatives forced by two failed aggregate comparisons.
The inputs are the inequalities obtained from the checked rank floors. -/
theorem counts (outside high extra : ℕ)
    (h1 : 1700000 * outside ≤ 4382 * 1073741824)
    (h2 : 468000 * 1073741824 ≤
      4382 * 1073741824 + 899000 * high + 87000 * outside)
    (h3 : extra ≤ 500 * 4382) :
    outside < 3000000 ∧ 547670910 < high ∧ extra < 2400000 ∧
      2 * (268435455 + extra + outside) < high ∧
      268435455 + extra + outside < 485638820 - outside := by
  omega

#print axioms square_identity
#print axioms alignment
#print axioms rational_witness
#print axioms counts
end ProximityGap.PrizeFourthQuarter
