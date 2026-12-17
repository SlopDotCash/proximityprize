/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic.Ring

/-!
# Third-order equation for a rank-one quadratic rectangle with linear residuals

These are the two local elimination identities at opposite types of root.
The formulas already substitute 2mn = -5 and clear the denominators.
No auxiliary determinant is inverted.
-/

namespace ProximityGap.PaleyRankOneSlack

variable {F : Type*} [Field F]

/-- At a target root the first two Taylor comparisons suffice. -/
theorem target (m r s f g : F)
    (first : m*(m+1)*f + 3*r = 0)
    (second : 4*m*(m+1)*(m+2)*g + 3*m*(m-1)*(m+1)*(m+2)*f^2 -
      90*r^2 + 45*s = 0) :
    4*m*(m+1)*(m+2)*g + 3*(7*m*(m+1)+6)*r*f + 45*s = 0 := by
  calc
    _ = 4*m*(m+1)*(m+2)*g + 3*m*(m-1)*(m+1)*(m+2)*f^2 - 90*r^2 + 45*s +
        (-3*(m-1)*(m+2)*f + 30*r)*(m*(m+1)*f + 3*r) := by ring
    _ = 0 := by rw [first, second, mul_zero, add_zero]

/-- At a source root the differentiated second-order equation supplies
one more relation. Here t is the inverse source label. -/
theorem source (m r s f g t : F) (hm : 4*m ≠ 0)
    (first : -5*(2*m-5)*f + 12*m^2*r + 4*m*(2*m-5)*t = 0)
    (second : -40*m*(2*m-5)*(4*m-5)*g + 15*(2*m+5)*(2*m-5)*(4*m-5)*f^2 -
      120*m*(2*m-5)*(4*m-5)*t*f - 1440*m^4*r^2 + 720*m^4*s = 0)
    (diff : 4*m^2*(m*(m+1)+3)*s + (12*m^2-5*(2*m-5))*f*r - 5*(2*m-5)*g +
      4*m*(2*m-5)*t*(f+r) - 4*m*(2*m-5)*t^2 = 0) :
    12*m^3*(7*m*(m+1)+6)*s + 180*m^3*f*r - 5*(2*m-5)*(13*m+10)*g +
      60*m*(m+1)*(2*m-5)*(t*f-t^2) = 0 := by
  apply mul_left_cancel₀ hm
  rw [mul_zero]
  calc
    _ = 84*m^2*(4*m^2*(m*(m+1)+3)*s + (12*m^2-5*(2*m-5))*f*r - 5*(2*m-5)*g +
          4*m*(2*m-5)*t*(f+r) - 4*m*(2*m-5)*t^2) -
        (-40*m*(2*m-5)*(4*m-5)*g + 15*(2*m+5)*(2*m-5)*(4*m-5)*f^2 -
          120*m*(2*m-5)*(4*m-5)*t*f - 1440*m^4*r^2 + 720*m^4*s) -
        3*((8*m^2+10*m-25)*f + 40*m^2*r - 4*m*(2*m-5)*t)*
          (-5*(2*m-5)*f + 12*m^2*r + 4*m*(2*m-5)*t) := by ring
    _ = 0 := by rw [first, second, diff, mul_zero, mul_zero, sub_zero, sub_zero]

#print axioms target
#print axioms source

end ProximityGap.PaleyRankOneSlack
