/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Partial subgroup fibers and branch counts

Arithmetic consequences of the sheet count and Wronskian estimates in
[the accompanying proof](../../../../docs/research/proximity-gap/quarter-partial-concentration.md).
The geometric inputs and the reduction to a high root score are written.
-/

set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.QuarterPartialConcentration

/-- The score deficit on the initial interval of undecided counts. -/
theorem initial_interval (e m s k x y : ℤ)
    (he : e ≤ 449088962) (hscore : 3489660929 - 6*e ≤ 2*k - 3*s*m)
    (hx : x = 268435456 - s*m) (hy : y = 3*s*m - k) :
    3*x + 2*y ≤ 10179211 := by
  linarith only [he, hscore, hx, hy]

/-- Every remaining component has large bidegree, including for partial
marked fibers with arbitrary ramification. -/
theorem component_floor (m s b x y : ℤ) (hb : 0 < b)
    (hx : x = 268435456 - s*m) (hd : 3*x + 2*y ≤ 10179211)
    (hw : 3*b*(3*s*m - 2*y) ≤ 2*1073741824*b + 12*b + 3*(2*b^2-4*b)) :
    39649638 ≤ b := by
  have hb' : 268435456 - 3*(3*x+2*y) ≤ 6*b := by
    apply le_of_mul_le_mul_left _ hb
    rw [hx]
    linarith only [hw]
  omega

/-- There can be at most six components counted with outer-degree weight. -/
theorem component_limit (m s b : ℤ) (hs : 0 ≤ s)
    (hm : s*m < 268435456) (hb : 39649638*b ≤ m) :
    s*b ≤ 6 := by
  have h : 39649638*(s*b) < 268435456 := by
    linarith only [hm, mul_le_mul_of_nonneg_left hb hs]
  omega

/-- The bound after cancellation holds with any number of chosen targets. -/
theorem collision_upper (m s r x y L δ G places equal collision : ℤ)
    (hm : 0 ≤ m) (hs : 0 ≤ s) (hy : 0 ≤ y) (hL : 0 ≤ L)
    (hδ : 0 ≤ δ) (hδx : δ ≤ x) (hx : x = 268435456 - s*m)
    (hr : G ≤ (r-2)*m*(m-δ) - places + 2*(m-δ)*L)
    (hw : 3*(m-δ)*(3*s*m - 2*y) + 2*(m-δ)*((r-2)*m+2+L) -
      3*places + equal - 2*1073741824*(m-δ) - 12*(m-δ) ≤ 3*G)
    (he : collision = equal + δ*((r-2)*m+2+L)) :
    collision ≤ (r-2-s)*m^2 + ((8+s)*x + 6*y + 8 + 4*L)*m := by
  have h₁ := mul_le_mul_of_nonneg_right hδx (mul_nonneg hs hm)
  have h₂ := mul_nonneg hδ (show 0 ≤ 8*x + 6*y + 6 + 3*L by omega)
  have h₃ : (m-δ)*x = (m-δ)*(268435456-s*m) := by rw [hx]
  linarith only [hr, hw, he, h₁, h₂, h₃]

/-- Linear form of the branch inequality. The fraction u/v is the
Cauchy lower bound on cycle collisions divided by the degree squared. -/
theorem outside_bound (m s r x y L collision u v : ℤ)
    (hm : 0 < m) (hs : 1 ≤ s) (hy : 0 ≤ y)
    (hx : x = 268435456 - s*m) (hd : 3*x + 2*y ≤ 10179211)
    (hv : 0 < v) (hc : 0 ≤ u - v*(r-2-s))
    (hlo : u*m^2 ≤ v*collision)
    (hup : collision ≤ (r-2-s)*m^2 + ((8+s)*x + 6*y + 8 + 4*L)*m) :
    (u-v*(r-2-s))*(3*268435456-10179211) ≤
      s*v*((8+s)*10179211 + 24 + 12*L) := by
  have h₁ : (u-v*(r-2-s))*m ≤ v*((8+s)*x + 6*y + 8 + 4*L) := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [hlo, mul_le_mul_of_nonneg_left hup hv.le]
  have h₂ : 3*268435456-10179211 ≤ 3*s*m := by linarith only [hx, hd, hy]
  have h₃ : 3*((8+s)*x+6*y+8+4*L) ≤ (8+s)*10179211 + 24 + 12*L := by
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 8+s by omega),
      mul_nonneg (show 0 ≤ s-1 by omega) hy]
  linarith only [mul_le_mul_of_nonneg_left h₂ hc,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3*s by omega),
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg (show 0 ≤ s by omega) hv.le)]

/-- Outer degree 1, with 3 chosen target values. -/
theorem outer_1 (L : ℤ)
    (h : (384384-3336145*(3-2-1))*(3*268435456-10179211) ≤
      1*3336145*((8+1)*10179211 + 24 + 12*L)) :
    5 ≤ L := by omega

/-- Outer degree 2, with 4 chosen target values. -/
theorem outer_2 (L : ℤ)
    (h : (105-239*(4-2-2))*(3*268435456-10179211) ≤
      2*239*((8+2)*10179211 + 24 + 12*L)) :
    6072475 ≤ L := by omega

/-- Outer degree 3, with 6 chosen target values. -/
theorem outer_3 (L : ℤ)
    (h : (392-265*(6-2-3))*(3*268435456-10179211) ≤
      3*265*((8+3)*10179211 + 24 + 12*L)) :
    1254081 ≤ L := by omega

/-- Outer degree 4, with 8 chosen target values. -/
theorem outer_4 (L : ℤ)
    (h : (48-17*(8-2-4))*(3*268435456-10179211) ≤
      4*17*((8+4)*10179211 + 24 + 12*L)) :
    3462675 ≤ L := by omega

/-- Outer degree 5, with 13 chosen target values. -/
theorem outer_5 (L : ℤ)
    (h : (800-117*(13-2-5))*(3*268435456-10179211) ≤
      5*117*((8+5)*10179211 + 24 + 12*L)) :
    72586 ≤ L := by omega

/-- Outer degree 6, with 18 chosen target values. -/
theorem outer_6 (L : ℤ)
    (h : (100-9*(18-2-6))*(3*268435456-10179211) ≤
      6*9*((8+6)*10179211 + 24 + 12*L)) :
    394733 ≤ L := by omega

#print axioms initial_interval
#print axioms component_floor
#print axioms component_limit
#print axioms collision_upper
#print axioms outside_bound
#print axioms outer_1
#print axioms outer_2
#print axioms outer_3
#print axioms outer_4
#print axioms outer_5
#print axioms outer_6

end ArkLib.ProximityGap.Frontier.QuarterPartialConcentration
