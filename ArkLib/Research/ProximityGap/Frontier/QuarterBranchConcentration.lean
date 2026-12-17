/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ramification outside the heaviest branch fibers

The curve and Wronskian argument in
[the accompanying proof](../../../../docs/research/proximity-gap/quarter-branch-concentration.md)
supplies the upper collision budget. Here we convert it to lower bounds
on the remaining ramification, with all cycle counts unrestricted.
-/

set_option autoImplicit false
open Finset
namespace ArkLib.ProximityGap.Frontier.QuarterBranchConcentration

/-- Local linear estimate for one cycle length. Scale the squared error by
a positive integer clearing the denominator in the truncated range. -/
theorem local_charge (l k q t b : ℤ) (hl : 1 ≤ l) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hclear : l < q → l * b ≥ t^2 * (q-l)^2) :
    2*t*((q-l)*k) ≤ l*k^2 + b := by
  by_cases h : l < q
  · apply le_of_mul_le_mul_left _ (show 0 < l by omega)
    nlinarith only [hclear h, sq_nonneg (l*k - t*(q-l))]
  · have hz := mul_nonneg (show 0 ≤ 2*t by omega)
      (mul_nonneg (show 0 ≤ l-q by omega) hk)
    nlinarith only [hz, hb, mul_nonneg (show 0 ≤ l by omega) (sq_nonneg k)]

/-- The linear certificate sums over arbitrary finite collections of cycles,
indexed by branch and length. -/
theorem sum_charge {ι : Type*} (s : Finset ι) (l k b : ι → ℤ) (q t : ℤ)
    (ht : 0 ≤ t)
    (hl : ∀ i ∈ s, 1 ≤ l i) (hk : ∀ i ∈ s, 0 ≤ k i)
    (hb : ∀ i ∈ s, 0 ≤ b i)
    (hclear : ∀ i ∈ s, l i < q → l i * b i ≥ t^2 * (q-l i)^2) :
    2*t*(q * (∑ i ∈ s, k i) - ∑ i ∈ s, l i*k i) ≤
      (∑ i ∈ s, l i*(k i)^2) + ∑ i ∈ s, b i := by
  rw [mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← sub_mul]
  exact local_charge _ _ _ _ _ (hl i hi) (hk i hi) ht (hb i hi) (hclear i hi)

/-- Cancellation of the genus term. The Wronskian upper and lower bounds
are expressed with signed integers since the Euler term can be negative. -/
theorem cancel_genus (r m a n s L G places equal cost : ℤ)
    (hh : n = 4*s*m+8)
    (hr : G ≤ (r-2)*m*a - places + 2*a*L)
    (hw : 9*s*m*a + 2*a*((r-2)*m+2+L) - 3*places + equal - 2*n*a - 12*a ≤ cost)
    (hd : cost = 3*G) :
    equal ≤ (r-2-s)*m*a + (24+4*L)*a := by
  subst n
  linarith only [hr, hw, hd]

/-- Three chosen target values of the full production pencil. -/
theorem outside_three (L collision : ℤ)
    (hu : collision ≤ (24+4*L)*268435454 + 2*(268435454+2+L))
    (hl : 4290*(2*2920968*(14*(268435454+2+L) - 3*268435454)) ≤
      4290*collision + 4508441*2920968^2) :
    8350693 ≤ L := by omega

/-- Four chosen targets of a degree-134217727 inner map with six full fibers. -/
theorem outside_four (L collision : ℤ)
    (hu : collision ≤ (24+4*L)*134217727 + 2*(2*134217727+2+L))
    (hl : 5*(2*6418779*(7*(2*134217727+2+L) - 4*134217727)) ≤
      5*collision + 1141*6418779^2) :
    17512595 ≤ L := by omega

#print axioms local_charge
#print axioms sum_charge
#print axioms cancel_genus
#print axioms outside_three
#print axioms outside_four

end ArkLib.ProximityGap.Frontier.QuarterBranchConcentration
