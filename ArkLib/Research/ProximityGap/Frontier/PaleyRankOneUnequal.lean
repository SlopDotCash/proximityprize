/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the unequal-side rank-one bound

The Laurent coefficient and the determinant at a centered source root
are used in different parts of the argument. Here we check the range of
the first numerator and the polynomial certificate for the second one.
The degree bounds for the rational forms are separate inputs.
-/

namespace ProximityGap.PaleyRankOneUnequal

/-- With positive slack the source pole has a nonzero numerator at the
boundary or beyond. The integer on the right is the characteristic. -/
theorem numerator (r m n s : ℤ) (hr : 2 ≤ r) (hm : 3 ≤ m) (hs : 1 ≤ s)
    (hn : 2*m+2*s-3 ≤ n) :
    0 < 2*r*m*(m+1)-(3*m+2)*(r+1) ∧
    2*r*m*(m+1)-(3*m+2)*(r+1) < r*(m*n+s+1)+1 := by
  have h₁ : 0 ≤ r-2 := by omega
  have h₂ : 0 ≤ m-3 := by omega
  have h₃ : 0 ≤ s-1 := by omega
  have h₄ : 0 ≤ n-(2*m+2*s-3) := by omega
  have hm' : 0 < m := by omega
  have hr' : 0 < r := by omega
  constructor
  · rw [show 2*r*m*(m+1)-(3*m+2)*(r+1) =
        2*(m-3)^2*(r-2)+4*(m-3)^2+11*(m-3)*(r-2)+19*(m-3)+13*(r-2)+15 by ring]
    positivity
  · apply sub_pos.mp
    rw [show r*(m*n+s+1)+1-(2*r*m*(m+1)-(3*m+2)*(r+1)) =
        2*(s-1)*m*r+s*r+m*r*(n-(2*m+2*s-3))+3*m+3*r+3 by ring]
    have hs' : 0 < s := by omega
    positivity

/-- The two alternatives correspond to a nonzero quadratic differential
and an identically zero one. In the second case every source is residual. -/
theorem side_bound (m n s : ℕ) (hm : 3 ≤ m)
    (poles : n+1+4 ≤ 2*(m+1+s) ∨ (m+1 ≤ s ∧ n+1+6 ≤ 3*(m+1))) :
    n+3 ≤ 2*m+2*s := by omega

/-- At equality a singular source system forces the smaller size to be
three in the field, with no need to invert the quadratic leading term. -/
theorem center {K : Type*} [Field K] (m h : K)
    (h₀ : m ≠ 0) (h₂ : m+2 ≠ 0) (h₃ : m+3 ≠ 0) (h₄ : 2*m+1 ≠ 0)
    (eqn : (4*m^2+7*m+3)*h^2-(6*m^3+13*m^2+2*m-3)*h+2*m^4+5*m^3-3*m = 0)
    (sing : 3*h*(m+1)-2*m^2-m+3 = 0) :
    m = 3 := by
  have e : m*(m-3)*(m+2)*(m+3)*(2*m+1) = 0 := by
    calc
      _ = (12*h*m^2+21*h*m+9*h-10*m^3-29*m^2-15*m)*(3*h*(m+1)-2*m^2-m+3) -
          9*(m+1)*((4*m^2+7*m+3)*h^2-(6*m^3+13*m^2+2*m-3)*h+2*m^4+5*m^3-3*m) := by
            ring
      _ = 0 := by rw [eqn, sing, mul_zero, mul_zero, sub_zero]
  by_contra hne
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ (sub_ne_zero.mpr hne))
    h₂) h₃) h₄ e

#print axioms numerator
#print axioms side_bound
#print axioms center

end ProximityGap.PaleyRankOneUnequal
