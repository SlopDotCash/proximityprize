/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Arithmetic for the nonconstant spare-graph component exclusion

The curve geometry, symmetry argument and Wronskian invocation are written in
`docs/research/proximity-gap/apolar-spare-normalization.md`.
This module verifies their arithmetic consequences; it is not an end-to-end
MCA safety theorem. No production threshold is determined here.
-/

set_option autoImplicit false

namespace ProximityGap.ApolarSpareNormalization

/-- The dependent unit-square branch costs at least one full coordinate height,
so the desired two-thirds-height-plus-Euler bound is automatic there. -/
theorem dependent_square_bound (height points chi : ℚ)
    (hheight : 0 ≤ height) (hpoints : points ≤ height) (hchi : height ≤ chi) :
    points ≤ (2 / 3 : ℚ) * height + chi := by
  linarith

/-- Simplification of the ramification and boundary envelope. -/
theorem euler_envelope_identity (u : ℚ) :
    -2 * (3*u) * (3*u-1) + (6*u-3) * (2*u*(3*u-1)) +
      4*u*(3*u-1) = 4*u*(3*u-1)*(3*u-2) := by
  ring

/-- The normalized Wronskian comparison, after cancellation of positive `u`. -/
theorem component_comparison (n m u q chi : ℚ) (hu : 0 < u)
    (hpoints : 3*m*(u*(3*u-q)) ≤ (2/3 : ℚ)*n*(u*(3*u-q)) + chi)
    (hchi : chi ≤ 4*u*(3*u-1)*(3*u-2)) :
    (9*m-2*n)*(3*u-q) ≤ 12*(3*u-1)*(3*u-2) := by
  have h : u*((9*m-2*n)*(3*u-q)) ≤ u*(12*(3*u-1)*(3*u-2)) := by
    nlinarith
  by_contra hn
  push_neg at hn
  have hp := mul_pos hu (sub_pos.mpr hn)
  nlinarith

/-- Orders one and two already imply the production component floor. -/
theorem production_small_symmetry (u q : ℤ) (hu : 1 ≤ u) (hq : q ≤ 2)
    (h : 268435465*(3*u-q) ≤ 12*(3*u-1)*(3*u-2)) :
    7456542 ≤ u := by
  have hbase : 268435465*(3*u-2) ≤ 12*(3*u-1)*(3*u-2) := by
    nlinarith
  have hpos : 0 < 3*u-2 := by omega
  have hcancel : 268435465 ≤ 12*(3*u-1) := by
    by_contra hn
    push_neg at hn
    have hp := mul_pos (sub_pos.mpr hn) hpos
    nlinarith
  omega

/-- Order four divides the component degree. The parity/divisibility condition
removes the last integer which the unrestricted quadratic comparison allows. -/
theorem production_order_four (u : ℤ) (hu : 4 ≤ u) (hdiv : 4 ∣ u)
    (h : 268435465*(3*u-4) ≤ 12*(3*u-1)*(3*u-2)) :
    7456542 ≤ u := by
  by_contra hn
  obtain ⟨v, hv⟩ := hdiv
  have hupper : u ≤ 7456540 := by omega
  have hprod : 0 ≤ (u-4)*(7456540-u) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

/-- All dyadic symmetry orders permitted by t=1,...,6. -/
theorem production_component_floor (u q : ℤ) (hu : 1 ≤ u)
    (hq : q = 1 ∨ q = 2 ∨ q = 4) (hdiv : q ∣ u)
    (h : 268435465*(3*u-q) ≤ 12*(3*u-1)*(3*u-2)) :
    7456542 ≤ u := by
  rcases hq with hq | hq | hq
  · exact production_small_symmetry u q hu (by omega) h
  · exact production_small_symmetry u q hu (by omega) h
  · subst q
    have hfour : 4 ≤ u := by
      obtain ⟨v, hv⟩ := hdiv
      omega
    exact production_order_four u hfour hdiv h

/-- The original parameter degree allows at most eleven geometric components. -/
theorem at_most_eleven_components {ι : Type*} (s : Finset ι) (u : ι → ℕ)
    (hfloor : ∀ i ∈ s, 7456542 ≤ u i)
    (hsum : ∑ i ∈ s, u i = 89478485) : s.card ≤ 11 := by
  have h := Finset.sum_le_sum hfloor
  have hcount : s.card * 7456542 ≤ 89478485 := by
    simpa [hsum] using h
  omega

/-- Sufficient characteristic for every excluded normalized component. -/
theorem characteristic_certificate :
    2 * (2^30 : ℕ) * (7456542*(3*7456542-1)) < 2^79 := by
  norm_num

/-- The first allowed degree really satisfies the comparison with q=1.
The method does not exclude it. -/
theorem boundary_remains_allowed :
    (268435465 : ℤ)*(3*7456542-1) ≤
      12*(3*7456542-1)*(3*7456542-2) := by
  norm_num

#print axioms dependent_square_bound
#print axioms euler_envelope_identity
#print axioms component_comparison
#print axioms production_component_floor
#print axioms at_most_eleven_components
#print axioms characteristic_certificate
#print axioms boundary_remains_allowed

end ProximityGap.ApolarSpareNormalization
