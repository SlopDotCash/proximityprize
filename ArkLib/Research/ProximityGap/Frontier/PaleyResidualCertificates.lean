/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Exclusion certificates for the pole equations of a clique residual

The hypotheses are explicit cleared Taylor equations and the nonvanishing of two
integers in the coefficient field. The interpolation producing these equations is
in the companion note on residual jets.
-/

namespace ProximityGap.PaleyResidualCertificates

variable {K : Type*} [Field K]

/-- Coefficient of the multiplicity in the second pole equation. -/
def V (x : K) : K := 4*x^4 - 4*x^2 - 3*x + 3

/-- Constant term of the second pole equation with the opposite sign. -/
def Z (x : K) : K := x*(2*x^2 + 1)*(2*x^2 - 2*x + 1)

/-- Simple-root specialization. -/
def F (x : K) : K := 4*x^5 - 8*x^4 + 4*x^3 + 2*x^2 + 4*x - 3

/-- First factor at order three. -/
def G (x : K) : K := 4*x^4 + 8*x^3 - 4*x^2 + x + 3

/-- Second factor at order three. -/
def H (x : K) : K := 8*x^4 - 8*x^3 - 8*x^2 - 4*x + 3

/-- Remaining factor at order four. -/
def J (x : K) : K :=
  1536*x^13 + 6080*x^12 - 3424*x^11 - 29920*x^10 - 5616*x^9 +
  38736*x^8 + 24192*x^7 - 25928*x^6 - 8636*x^5 + 14164*x^4 +
  7122*x^3 - 6507*x^2 - 2214*x + 1215

/-- Nonzero second-order data force a unique multiplicity. -/
theorem unique_multiplicity (x a b : K) (hz : Z x ≠ 0)
    (ha : V x * a = Z x) (hb : V x * b = Z x) : a = b := by
  have hv : V x ≠ 0 := by
    intro h
    exact hz (ha.symm.trans (by rw [h, zero_mul]))
  exact mul_left_cancel₀ hv (ha.trans hb.symm)

/-- When a root is simple, the second pole equation forces the quintic. -/
theorem simple_quintic (x : K) (h : V x * 1 = Z x) : F x = 0 := by
  calc
    F x = Z x - V x * 1 := by unfold F Z V; ring
    _ = 0 := sub_eq_zero.mpr h.symm

/-- The coefficient of the undifferentiated polynomial in the second jet is a unit. -/
theorem ode_unit (x : K) (hf : F x = 0) (h81 : (81 : K) ≠ 0) :
    4*x^3 - 4*x + 3 ≠ 0 := by
  intro h
  apply h81
  calc
    (81 : K) = (-32*x^2 - 20*x + 24)*F x +
        (32*x^4 - 44*x^3 + 16*x + 51)*(4*x^3 - 4*x + 3) := by unfold F; ring
    _ = 0 := by rw [hf, h, mul_zero, mul_zero, add_zero]

/-- The simple-root case cannot have a vanishing third pole coefficient. -/
theorem simple_exclusion (x : K) (hf : F x = 0) (h₁ : (119799 : K) ≠ 0)
    (h₂ : (81 : K) ≠ 0) : G x * H x ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with hg | hh
  · apply h₁
    calc
      (119799 : K) = (-17660*x^3 - 42740*x^2 - 4820*x - 10239)*F x +
          (17660*x^4 - 27900*x^3 + 10460*x^2 - 1066*x + 29694)*G x := by
        unfold F G
        ring
      _ = 0 := by rw [hf, hg, mul_zero, mul_zero, add_zero]
  · apply h₂
    calc
      (81 : K) = (16*x^3 + 32*x^2 - 64*x - 56)*F x +
          (-8*x^4 - 8*x^3 + 40*x^2 - 28*x - 29)*H x := by unfold F H; ring
      _ = 0 := by rw [hf, hh, mul_zero, mul_zero, add_zero]

/-- Orders three and four are incompatible in the repeated-root regime. -/
theorem repeated_exclusion (x : K) (hj : J x = 0) (h₁ : (9531208440 : K) ≠ 0)
    (h₂ : (16267602195 : K) ≠ 0) : G x * H x ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with hg | hh
  · apply h₁
    calc
      (9531208440 : K) =
          (180149444*x^3 + 225951260*x^2 - 394274104*x + 250999449)*J x +
          (-69177386496*x^12 - 222237665728*x^11 + 337461209760*x^10 +
          1163979230720*x^9 - 659027346704*x^8 - 1597299545248*x^7 +
          37740226144*x^6 + 1590721541160*x^5 - 442657626044*x^4 -
          559233424896*x^3 - 95285189970*x^2 + 377744507937*x - 98477707365)*G x := by
        unfold J G
        ring
      _ = 0 := by rw [hj, hg, mul_zero, mul_zero, add_zero]
  · apply h₂
    calc
      (16267602195 : K) =
          (-2077023872*x^3 + 1308516064*x^2 + 2518104688*x + 2025655728)*J x +
          (398788583424*x^12 + 1726091641856*x^11 - 242034300672*x^10 -
          7827258235648*x^9 - 4381762659776*x^8 + 8282897638400*x^7 +
          9367016044288*x^6 - 3064985333760*x^5 - 3337579790744*x^4 +
          2300364512040*x^3 + 2733448073688*x^2 - 611522519076*x - 814968035775)*H x := by
        unfold J H
        ring
      _ = 0 := by rw [hj, hh, mul_zero, mul_zero, add_zero]

/-- In the Paley prime class the two branches of the elimination need no additional
nonvanishing hypotheses. In the simple branch we also recover the differential coefficient. -/
theorem pole_exclusions {p : ℕ} [Fact p.Prime] (hp : 41 < p) (hclass : p % 4 = 1)
    (x : ZMod p) :
    (V x * 1 = Z x → G x * H x ≠ 0 ∧ 4*x^3 - 4*x + 3 ≠ 0) ∧
    (J x = 0 → G x * H x ≠ 0) := by
  have small (a : ℕ) (ha : 0 < a) (hb : a ≤ 41) : (a : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp h)
    omega
  have h₂ : (2 : ZMod p) ≠ 0 := by simpa using small 2 (by decide) (by decide)
  have h₃ : (3 : ZMod p) ≠ 0 := by simpa using small 3 (by decide) (by decide)
  have h₅ : (5 : ZMod p) ≠ 0 := by simpa using small 5 (by decide) (by decide)
  have h₁₃ : (13 : ZMod p) ≠ 0 := by simpa using small 13 (by decide) (by decide)
  have h₁₇ : (17 : ZMod p) ≠ 0 := by simpa using small 17 (by decide) (by decide)
  have h₂₉ : (29 : ZMod p) ≠ 0 := by simpa using small 29 (by decide) (by decide)
  have he : (343307 : ZMod p) ≠ 0 := by
    have hprime : Nat.Prime 343307 := by norm_num
    intro h
    have hd : p ∣ 343307 :=
      (ZMod.natCast_eq_zero_iff 343307 p).mp (by simpa using h)
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hprime).mp hd
    omega
  have h81 : (81 : ZMod p) ≠ 0 := by
    rw [show (81 : ZMod p) = 3^4 by ring]
    exact pow_ne_zero _ h₃
  constructor
  · intro h
    have hf := simple_quintic x h
    refine ⟨simple_exclusion x hf ?_ h81, ode_unit x hf h81⟩
    rw [show (119799 : ZMod p) = 3^5*17*29 by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₃) h₁₇) h₂₉
  · intro hj
    apply repeated_exclusion x hj
    · rw [show (9531208440 : ZMod p) = 2^3*3^7*5*13*17^2*29 by ring]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)) h₅) h₁₃) (pow_ne_zero _ h₁₇)) h₂₉
    · rw [show (16267602195 : ZMod p) = 3^6*5*13*343307 by ring]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₃) h₅) h₁₃) he

#print axioms pole_exclusions
#print axioms unique_multiplicity
#print axioms simple_quintic
#print axioms ode_unit
#print axioms simple_exclusion
#print axioms repeated_exclusion

end ProximityGap.PaleyResidualCertificates
