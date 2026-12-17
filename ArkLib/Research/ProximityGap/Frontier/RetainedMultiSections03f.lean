/- Copyright (c) 2026 Proximity Prize Contributors. SPDX-License-Identifier: MIT OR Apache-2.0 -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Retained-cap layer algebra and the literal index-ten section fee.
The proper-intersection geometry remains a written theorem. -/
set_option autoImplicit false
namespace ProximityGap.RetainedMultiSections03f

/-- Removing two supports also removes both already-paid last powers. -/
theorem tail_two (v r e g a u b : ℚ) :
    v-g-u-(r-a-b)*e = (v-r*e)-(g-a*e)-(u-b*e) := by ring

/-- The corresponding identity for three successive divisors. -/
theorem tail_three (v r e g a u b q c : ℚ) :
    v-g-u-q-(r-a-b-c)*e = (v-r*e)-(g-a*e)-(u-b*e)-(q-c*e) := by ring

/-- The retained nef cone is closed under sums of divisor data. -/
theorem cone_add (H V W l H' V' W' l' : ℚ)
    (h : H ≥ V ∧ V ≥ W ∧ W ≥ 3*l ∧ l ≥ 0)
    (h' : H' ≥ V' ∧ V' ≥ W' ∧ W' ≥ 3*l' ∧ l' ≥ 0) :
    H+H' ≥ V+V' ∧ V+V' ≥ W+W' ∧ W+W' ≥ 3*(l+l') ∧ l+l' ≥ 0 := by
  rcases h with ⟨h1,h2,h3,h4⟩
  rcases h' with ⟨h1',h2',h3',h4'⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Tail data remain in the ordinary three-cap cone. -/
theorem cone_tail (H V W l : ℚ)
    (h : H ≥ V ∧ V ≥ W ∧ W ≥ 3*l ∧ l ≥ 0) :
    H-l ≥ V-l ∧ V-l ≥ W-3*l ∧ W-3*l ≥ 0 := by
  rcases h with ⟨h1,h2,h3,h4⟩
  constructor
  · linarith
  constructor <;> linarith

/-- Splitting the degree at infinity pays the actual lower degree only once. -/
theorem shared_degree_floor (K M i theta delta qdegree floor credit : ℚ)
    (hC : 0 ≤ theta*M) (hR : 0 ≤ K-(i+theta)*M)
    (hfloor : floor ≤ delta) (hcredit : credit ≤ delta-qdegree) :
    theta*M*credit+(K-(i+theta)*M)*floor ≤
      K*delta-i*M*delta-theta*M*qdegree := by
  have h1 := mul_le_mul_of_nonneg_left hcredit hC
  have h2 := mul_le_mul_of_nonneg_left hfloor hR
  nlinarith

/-- Numerator of D_g D_u P5, where P5 has denominator 216. -/
def mixedRaw (a b c x y z r s t : ℤ) : ℤ :=
    c^3 * (720*(x*s+r*y-y*s)-330*(x*t+r*z)+170*z*t) +
    3*c^2 * (t*((720*b-330*c)*x+720*(a-b)*y+(170*c-330*a)*z) +
      z*((720*b-330*c)*r+720*(a-b)*s+(170*c-330*a)*t)) +
    6*c*z*t*(360*(2*a*b-b*b)-330*a*c+85*c*c)

def tenRaw : ℤ :=
    mixedRaw 1349 41 8 1350 42 10 8000000000 611085 221488 -
    mixedRaw 1348 40 5 1349 41 7 7999944832 555917 55984

def tenFee : ℤ := 27209357571882023862441946293266618256

/-- Both strict lower and weak upper inequalities certify the exact ceiling. -/
theorem ten_ceiling :
    (tenFee-1)*4320 < (67108864+2)^3*tenRaw ∧
    (67108864+2)^3*tenRaw ≤ tenFee*4320 := by
  norm_num [tenFee, tenRaw, mixedRaw]

/-- This is a regular component fee, strictly below the previous graph fee. -/
theorem ten_saving :
    tenFee < 71039562669063874602455972829025330445 := by norm_num [tenFee]

#print axioms tail_two
#print axioms tail_three
#print axioms cone_add
#print axioms cone_tail
#print axioms shared_degree_floor
#print axioms ten_ceiling
#print axioms ten_saving
end ProximityGap.RetainedMultiSections03f
