/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Arithmetic and field identities for the Schwarzian fibre argument

The geometric heights and the existence of the interpolating relation are
written in schwarzian-fibres.md. Here the abstract counting step retains
the cardinalities of bad fibres and of the zeros of the cubic coefficient.
-/

namespace ProximityGap.SchwarzianFibres

section Field
variable {K : Type*} [Field K]

/-- Minus one sixth of the Schwarzian in terms of three successive derivatives. -/
def score (u v w : K) : K := -(w / u - 3 / 2 * (v / u) ^ 2) / 6

/-- The derivative of the osculating fractional linear approximation. -/
theorem riccati (x u v w : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    1 + 2 * (v ^ 2 - u * w) / v ^ 2 =
    3 * score u v w * ((x + 2 * u / v) - x) ^ 2 := by
  unfold score
  have h6 : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by ring]
    exact mul_ne_zero h2 h3
  field_simp
  ring

/-- The zero-Schwarzian equation in logarithmic derivatives. -/
theorem projective_derivative (u v w : K) (hu : u ≠ 0) (h2 : (2 : K) ≠ 0)
    (hs : w / u - 3 / 2 * (v / u) ^ 2 = 0) :
    2 * ((w * u - v ^ 2) / u ^ 2) = (v / u) ^ 2 := by
  field_simp at hs ⊢
  linear_combination hs

/-- Differentiation of a fractional linear function in a moving coordinate.
The derivatives of the four coefficients are the four independent primed inputs. -/
theorem derivative_cubic (t y z g h a b g' h' a' b' : K)
    (hode : ((g' + h' * y + h * z) * (a + b * y) -
         (g + h * y) * (a' + b' * y + b * z)) =
        3 * y * ((g + h * y) - t * (a + b * y)) ^ 2) :
    (h * a - g * b) * z =
        3 * (h - t * b) ^ 2 * y ^ 3 +
        (6 * (g - t * a) * (h - t * b) + h * b' - h' * b) * y ^ 2 +
        (3 * (g - t * a) ^ 2 + g * b' + h * a' - g' * b - h' * a) * y +
        (g * a' - g' * a) := by
  linear_combination hode

/-- The affine exceptional case after inverting the difference. -/
theorem affine_case (u v u' v' y z : K)
    (h : u' * y + u * z + v' = 3 * y - (u * y + v) ^ 2) :
    u * z = -u ^ 2 * y ^ 2 + (3 - 2 * u * v - u') * y - v ^ 2 - v' := by
  linear_combination h

/-- Vanishing of the three coefficients follows from three distinct evaluations. -/
theorem three_values (a b c x y z : K) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a + b * x + c * x ^ 2 = 0) (hy : a + b * y + c * y ^ 2 = 0)
    (hz : a + b * z + c * z ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e : (x - y) * (b + c * (x + y)) = 0 := by linear_combination hx - hy
  have f : (x - z) * (b + c * (x + z)) = 0 := by linear_combination hx - hz
  have e' := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hxy)
  have f' := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr hxz)
  have g : (y - z) * c = 0 := by linear_combination e' - f'
  have hc := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr hyz)
  simp only [hc, zero_mul, add_zero] at e' hx
  exact ⟨by simpa [e'] using hx, e', hc⟩

end Field

/-- Number of homogeneous constraints at fourth order. -/
theorem interpolation_room (q u : ℕ) (h : 4 * u + 32 < 7 * q) :
    let d := 4 * q - u - 11
    9 * q < 2 * (d + 1 + (d + 5)) ∧ d + u + 11 ≤ 4 * q := by
  dsimp
  omega

/-- The production window gives enough interpolation variables. -/
theorem production_room (q u : ℕ) (hq : 152 ≤ q) (hu : u ≤ 256) :
    4 * u + 32 < 7 * q := by omega

/-- Four conjugates cannot have so many repeated values at the marked fibres.
Here D is the degree of a common finite cover over the target line. -/
theorem collision_budget (q D bad good : ℕ) (hd : 0 < D) (hq : 144 < q)
    (hs : q * D ≤ bad + good) (hb : 2 * bad ≤ 6 * (2 * 8 * D))
    (hg : good ≤ 4 * (3 * 8 * D)) : False := by
  have h := Nat.mul_le_mul_right D (show 145 ≤ q by omega)
  omega

/-- The three possible residual degrees of a dyadic symmetry quotient. -/
theorem dyadic_window (h d k : ℕ)
    (hh : h = d * 2 ^ k) (hd : 1 ≤ d) (hd' : d ≤ 3)
    (lo : 4194304 ≤ h) (hi : h ≤ 5064819) :
    h = 4194304 ∧ d ≤ 2 := by
  by_cases h1 : k ≤ 20
  · have hp : (2 : ℕ) ^ k ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) h1
    have hm := Nat.mul_le_mul_right (2 ^ k) hd'
    omega
  by_cases h2 : 23 ≤ k
  · have hp : (2 : ℕ) ^ 23 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h2
    have hm := Nat.mul_le_mul_right (2 ^ k) hd
    omega
  have h3 : k = 21 ∨ k = 22 := by omega
  rcases h3 with rfl | rfl <;> norm_num at hh <;> omega

#print axioms riccati
#print axioms projective_derivative
#print axioms derivative_cubic
#print axioms affine_case
#print axioms three_values
#print axioms interpolation_room
#print axioms production_room
#print axioms collision_budget
#print axioms dyadic_window

end ProximityGap.SchwarzianFibres
