/- Copyright (c) 2026 Proximity Prize Contributors.
SPDX-License-Identifier: MIT OR Apache-2.0 -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Charging contact defects and weighted excess to one determinant budget

These are general rational inequalities used by the E3/E2d/E6/Q2 coefficient
sections. Local coefficient identities, completeness of the factorization
census, the determinant hypothesis and the operational geometry are verified
separately or proved on paper. This module does not assert an MCA threshold.
-/
set_option autoImplicit false
namespace ProximityGap.JointContactBudget

/-- Two nonnegative quantities share one allowance. Pricing each separately
and adding the resulting bounds loses the coupling. -/
theorem shared_budget {x e f b t l c : ℚ}
    (hx : 0 ≤ x) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hbudget : f*x+b*e ≤ t)
    (hpriceX : 1 ≤ c*f) (hpriceE : l ≤ c*b) :
    x+l*e ≤ c*t := by
  have hx' : x ≤ c*f*x := by nlinarith
  have he' : l*e ≤ c*b*e := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hbudget hc
  nlinarith

/-- A global coefficient-site bound and the failed determinant cannot both
hold if their shared-budget price is strictly below the grid size. -/
theorem coefficient_exclusion {n good outside e base f b t l c : ℚ}
    (ho : 0 ≤ outside) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hcover : n ≤ good+outside)
    (hcoefficient : good ≤ base+l*e)
    (hbudget : f*outside+b*e ≤ t)
    (hpriceO : 1 ≤ c*f) (hpriceE : l ≤ c*b)
    (hstrict : base+c*t < n) : False := by
  have h := shared_budget ho he hc hbudget hpriceO hpriceE
  linarith

/-- The alternative ordinary coefficient uses hit deficiencies and the same
excess. It must vanish on a witness if the root comparison is strict. -/
theorem ordinary_exclusion {roots deficit e cap f b t c : ℚ}
    (hd : 0 ≤ deficit) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hroot : roots-deficit ≤ cap+e)
    (hbudget : f*deficit+b*e ≤ t)
    (hpriceD : 1 ≤ c*f) (hpriceE : 1 ≤ c*b)
    (hstrict : cap+c*t < roots) : False := by
  have h := shared_budget hd he hc hbudget hpriceD hpriceE
  linarith

/-- Keep a positive baseline margin before pricing the exceptional sites.
This is used with alpha=9000 in Q2. -/
theorem summed_margin {ι : Type*} (s : Finset ι)
    (margin defect : ι → ℚ) {alpha f b e t : ℚ}
    (hlocal : ∀ i ∈ s, alpha+f*defect i ≤ margin i)
    (hfail : (∑ i ∈ s, margin i)+b*e ≤ (s.card : ℚ)*t) :
    f*(∑ i ∈ s, defect i)+b*e ≤ (s.card : ℚ)*(t-alpha) := by
  have h := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at h
  linarith

end ProximityGap.JointContactBudget
