/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! # Differential and arithmetic certificates for a saturated apolar locator

The geometric proof is in `docs/research/proximity-gap/apolar-saturated-wronskian.md`.
This file proves the universal determinant expansion and the numerical consequences
of the written ramification inequality. It does not assume or claim an end-to-end
formalization of the locator, curve, or MCA argument.
-/

set_option autoImplicit false
namespace ProximityGap.ApolarSaturatedWronskian

/-- The determinant of f, g, fg and their first two derivative rows.
The symbols f₁, g₁, f₂, g₂ stand for derivatives; only the ring identity is needed. -/
theorem residual_wronskian {R : Type*} [CommRing R]
    (f g f₁ g₁ f₂ g₂ : R) :
    f * (g₁ * (f₂*g+2*f₁*g₁+f*g₂) - (f₁*g+f*g₁)*g₂) -
      g * (f₁ * (f₂*g+2*f₁*g₁+f*g₂) - (f₁*g+f*g₁)*f₂) +
      f*g * (f₁*g₂-g₁*f₂) =
      f*g*(g₁*f₂-f₁*g₂) + 2*f₁*g₁*(f*g₁-g*f₁) := by ring

/-- Exact expansion of Riemann--Hurwitz after removing the toric graphs. -/
theorem ramification_expansion {R : Type*} [CommRing R] (a d g : R) :
    -2*(3*a)*(3*a-d)+(6*a-d-2)*(2*g+6*a-2)+4*a*(3*a-d) =
      (12*a-2*d-4)*g+30*a^2-(24+4*d)*a+2*d+4 := by ring

/-- The order divides both the dyadic dihedral order and the active cardinality.
Freeness of the action, needed for the second divisibility, is proved in prose. -/
theorem deck_order (d : ℕ) (hd : 0 < d)
    (hgroup : d ∣ 2147483648) (hactive : d ∣ 805306374) : d = 1 ∨ d = 2 := by
  have hg := Nat.dvd_gcd hgroup hactive
  norm_num at hg
  have hb : d ≤ 2 := Nat.le_of_dvd (by norm_num) hg
  omega

/-- Exact cleared factor in the involution case. -/
theorem involution_factor {R : Type*} [CommRing R] (a g : R) :
    4*(3*((12*a-8)*g+30*a^2-32*a+8)-268435474*a*(3*a-2)) =
      (12*a-8)*(12*g-268435444*a-12) := by ring

/-- Exact cleared factor in the trivial deck-group case. -/
theorem trivial_factor {R : Type*} [CommRing R] (a g : R) :
    4*(3*((12*a-6)*g+30*a^2-28*a+6)-268435474*a*(3*a-1)) =
      (12*a-6)*(12*g-268435444*a)-536871104*a+72 := by ring

/-- Genus consequence of the written inequality for a two-element deck group. -/
theorem involution_genus (a g : ℤ) (ha : 1 ≤ a)
    (hw : 268435474*a*(3*a-2) ≤ 3*((12*a-8)*g+30*a^2-32*a+8)) :
    268435444*a+12 ≤ 12*g := by
  by_contra hn
  have hq : 12*g-268435444*a ≤ 11 := by omega
  have hp : 0 ≤ (12*a-8)*(11-(12*g-268435444*a)) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

/-- The stronger integer saving when no nontrivial toric deck graph exists. -/
theorem trivial_genus (a g : ℤ) (ha : 1 ≤ a)
    (hw : 268435474*a*(3*a-1) ≤ 3*((12*a-6)*g+30*a^2-28*a+6)) :
    268435444*a+44739259 ≤ 12*g := by
  by_contra hn
  have hq : 12*g-268435444*a ≤ 44739258 := by omega
  have hp : 0 ≤ (12*a-6)*(44739258-(12*g-268435444*a)) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

/-- Common genus bound from either allowed deck order and the ramification input. -/
theorem component_genus (a d g : ℤ) (ha : 1 ≤ a) (hd : d = 1 ∨ d = 2)
    (hw : 268435474*a*(3*a-d) ≤
      3*((12*a-2*d-4)*g+30*a^2-(24+4*d)*a+2*d+4)) :
    268435444*a+12 ≤ 12*g := by
  rcases hd with rfl | rfl
  · have h := trivial_genus a g ha (by nlinarith only [hw])
    omega
  · exact involution_genus a g ha (by nlinarith only [hw])

/-- No geometric bidegree below the stated floor can pay both genus inequalities. -/
theorem component_degree (a g : ℤ) (ha : 1 ≤ a)
    (hl : 268435444*a+12 ≤ 12*g) (hu : g ≤ (a-1)*(3*a-1)) :
    7456542 ≤ a := by
  by_contra hn
  have hb : a ≤ 7456541 := by omega
  have hp : 0 ≤ a*(7456541-a) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- Component-count consequence after summing their degree lower bounds. -/
theorem component_count (c : ℕ) (h : c*7456542 ≤ 89478485) : c ≤ 11 := by omega

/-- The sum of the degrees is odd, so the written proof supplies at least
one trivial-group component and hence the stronger total-genus input here. -/
theorem total_genus (G : ℤ) (h : 268435444*89478485+44739259 ≤ 12*G) :
    2001599741180134 ≤ G := by omega

/-- Literal production constants and the sufficient characteristic threshold.
No primality claim is made by this arithmetic theorem. -/
theorem production_constants :
    (2 : ℕ)^30 = 1073741824 ∧
    3*89478485 = 268435455 ∧
    3*268435458 = 805306374 ∧
    1073741824-805306374 = 268435450 ∧
    2*1073741824*89478485*(3*89478485-1) = 51580834393763427249029120 ∧
    51580834393763427249029120 <
      91343853062927602073649116268957764822404956161 := by norm_num

/-- The same differential estimate on the normalized coordinate image. -/
theorem coordinate_image_degree (b g : ℤ) (hb : 1 ≤ b)
    (hl : 268435462*b+6 ≤ 6*g) (hu : g ≤ (b-1)^2) :
    44739246 ≤ b := by
  by_contra hn
  have hb' : b ≤ 44739245 := by omega
  have hp : 0 ≤ b*(44739245-b) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- Two components admitting a non-toric parameter deck map cannot fit. -/
theorem one_large_symmetry_component (a b : ℤ)
    (ha : 44739246 ≤ a) (hb : 44739246 ≤ b) (hs : a+b ≤ 89478485) : False := by
  omega

/-- The two written Kummer stabilizer bounds eliminate their unknown degree. -/
theorem power_image_square (n b c H : ℚ) (hn : 0 < n) (hb : 0 < b)
    (hH : 0 < H) (hdeg : c*H=n*b) (hk : c ≤ 2*n) (ht : c ≤ b^2) :
    n ≤ 2*H^2 := by
  have h₁ : b ≤ 2*H := by
    apply le_of_mul_le_mul_left _ hn
    nlinarith [mul_le_mul_of_nonneg_right hk hH.le]
  have h₂ : n ≤ b*H := by
    apply le_of_mul_le_mul_right _ hb
    nlinarith [mul_le_mul_of_nonneg_right ht hH.le]
  nlinarith [mul_le_mul_of_nonneg_right h₁ hH.le]

/-- The power-image degree is large even when the Kummer stabilizer is large. -/
theorem power_image_degree (H : ℤ) (hH : 0 ≤ H) (hs : 1073741824 ≤ 2*H^2) :
    23171 ≤ H := by
  by_contra hn
  have hb : H ≤ 23170 := by omega
  nlinarith [mul_nonneg (show 0 ≤ 23170-H by omega) (show 0 ≤ 23170+H by omega)]

end ProximityGap.ApolarSaturatedWronskian

#print axioms ProximityGap.ApolarSaturatedWronskian.residual_wronskian
#print axioms ProximityGap.ApolarSaturatedWronskian.ramification_expansion
#print axioms ProximityGap.ApolarSaturatedWronskian.deck_order
#print axioms ProximityGap.ApolarSaturatedWronskian.involution_factor
#print axioms ProximityGap.ApolarSaturatedWronskian.trivial_factor
#print axioms ProximityGap.ApolarSaturatedWronskian.involution_genus
#print axioms ProximityGap.ApolarSaturatedWronskian.trivial_genus
#print axioms ProximityGap.ApolarSaturatedWronskian.component_genus
#print axioms ProximityGap.ApolarSaturatedWronskian.component_degree
#print axioms ProximityGap.ApolarSaturatedWronskian.component_count
#print axioms ProximityGap.ApolarSaturatedWronskian.total_genus
#print axioms ProximityGap.ApolarSaturatedWronskian.production_constants

#print axioms ProximityGap.ApolarSaturatedWronskian.coordinate_image_degree
#print axioms ProximityGap.ApolarSaturatedWronskian.one_large_symmetry_component
#print axioms ProximityGap.ApolarSaturatedWronskian.power_image_square
#print axioms ProximityGap.ApolarSaturatedWronskian.power_image_degree
