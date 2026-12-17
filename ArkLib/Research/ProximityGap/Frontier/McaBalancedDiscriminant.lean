/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Init

/-! # Comparing the chords for half-rate MCA

In equation (5) of the separant discriminant argument, write the excess
as x/y with y positive. The last penalty vanishes precisely when
(2j+1) C ≤ 4j D. The second inequality clears the other denominators.
No inference from witness geometry or interpolation is assumed here.
-/
set_option autoImplicit false

namespace ProximityGap.McaBalancedDiscriminant

/-- The lower bound is in units of one ten-thousandth. -/
def Chord (r j C eta x y : Nat) : Prop :=
  (2*j+1)*C ≤ 4*j*536870911 ∧
  C*(10000*((r-1)*(r*y + 2*x) + (2*j*(j+1)-2)*y) + 4*j*eta*y) ≤
    4*j*10000*536870911*(r*y+x)

/-- The quartic comparison changes slope at one third. -/
theorem quartic (x y : Nat) :
    Chord 4 (if 3*x ≤ y then 2 else 3) 734711000 1664 x y := by
  split <;> unfold Chord <;> constructor <;> omega

/-- Compare the tensor and signed scales for every nonnegative excess. -/
theorem remaining (x y : Nat) :
    Chord 5 3 734711000 1536 x y ∧
    Chord 6 4 734711000 1343 x y ∧
    Chord 6 4 731365200 1380 x y ∧
    Chord 7 5 731365200 1380 x y := by
  unfold Chord
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals omega

def prefixCost : Nat := 32005625444037569338053116934857153086
def finalCost : Nat := 51076397289608051660189252786275274304
def bls : Nat :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

/-- Numeric implication of any of the four geometric payment bounds. -/
theorem pay {M p z : Nat} (hp : bls ≤ p) (hm : M ≤ prefixCost + z)
    (hz : z ≤ 22311341978952603116739313389118124928 ∨
      z ≤ 4705164912147826150048852400050310400 ∨
      z ≤ 2249673604716837484837977880830681600 ∨ z ≤ finalCost) :
    2^128 * M < p := by
  have h : z ≤ finalCost := by unfold finalCost at *; omega
  have ht := Nat.mul_le_mul_left (2^128) (Nat.le_trans hm (Nat.add_le_add (Nat.le_refl prefixCost) h))
  have he : 2^128 * (prefixCost + finalCost) < bls := by decide
  exact Nat.lt_of_le_of_lt ht (Nat.lt_of_lt_of_le he hp)

#print axioms quartic
#print axioms remaining
#print axioms pay
end ProximityGap.McaBalancedDiscriminant
