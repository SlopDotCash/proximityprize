/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-!
# Scalar identities for the rank-one degree defect

The orientation test and singular branch are polynomial identities.
Three lemmas check the algebra of a change of Riccati solution after applying
the derivative rules. The final lemmas cover the Frobenius obstruction, the
power comparison and the integer size test at a residual root.
-/

namespace ProximityGap.PaleyRankOneDefect

variable {F : Type*} [CommRing F]

/-- Compare the two orientations of the second coefficient equation. -/
theorem orientations (m n : F) :
    (4 * (m + 2) * (n * (n + 1) + 3) - 45) -
      (4 * (n + 2) * (m * (m + 1) + 3) - 45) =
    4 * (m - n) * (1 - m*n - 2 * (m + n)) := by ring

/-- For equal sizes the reduced numerator is odd over the integers. -/
theorem diagonal (m s : F) (hm : 2 * m^2 + 2 * s + 3 = 0) :
    4 * (m + 2) * (m * (m + 1) + 3) - 45 =
    (14 - 4 * s) * m - 12 * s - 39 := by
  calc
    _ = (14 - 4 * s) * m - 12 * s - 39 +
         (2 * m + 6) * (2 * m^2 + 2 * s + 3) := by ring
    _ = _ := by rw [hm, mul_zero, add_zero]

/-- Express four times the singular condition in terms of the sum and twice
the product of the two sizes. -/
theorem singular (m n T : F) (ht : T = 2 * m * n) :
    7 * T^2 + 14 * T * (m + n) - 10 * T + 24 * (m + n)^2 + 24 * (m + n) - 108 =
    4 * (7 * m * (m + 1) * n * (n + 1) + 6 * (m * (m + 1) + n * (n + 1)) - 27) := by
  rw [ht]
  ring

/-- If the added logarithmic derivative solves its first-order equation,
the resulting solution obeys the original Riccati equation. -/
theorem move (h h' l u u' v : F) (hh : h' = -h^2 + l*h + v)
    (hu : u' = (l - 2*h)*u - u^2) :
    h' + u' = -(h + u)^2 + l * (h + u) + v := by
  rw [hh, hu]
  ring

/-- Logarithmic derivative of a finite factor. The indeterminate d is
the reciprocal of the difference between h and the pole label z. -/
theorem finite_factor (h h' l v z z' d : F) (hh : h' = -h^2 + l*h + v)
    (hd : (h - z)*d = 1) :
    1 - (h' - z')*d^2 + (l - 2*h)*d = -(-z^2 + l*z + v - z')*d^2 := by
  rw [hh]
  calc
    _ = -(-z^2 + l*z + v - z')*d^2 +
        (1 - (h - z)*d) * (1 + (l - h - z)*d) := by ring
    _ = _ := by rw [hd, sub_self, zero_mul, add_zero]

/-- Clearing the denominator in the logarithmic derivative comparison. -/
theorem compare_factor (a d w t e : F) (hw : w * (t + d*e) = d*t) :
    (a*w - a*d) * (t + d*e) = -a * d^2 * e := by
  calc
    _ = a * (w * (t + d*e)) - a*d * (t + d*e) := by ring
    _ = _ := by rw [hw]; ring

/-- The Frobenius obstruction for logarithmic derivatives. Here w represents
the reciprocal linear factor. The derivative of order p-1 has supplied the
power relation and evaluation at zero supplies the scalar equation for c. -/
theorem frobenius_test {p : ℕ} [Fact p.Prime] [CharP F p] [IsDomain F]
    (u w v b x c : F) (hx : x^p ≠ x)
    (hlog : u = b*w + x*v) (hdiff : u^p = b*w^p + x*v^p)
    (hc : b^p - b + (x^p - x)*c^p = 0) : v = c*w := by
  rw [hlog, add_pow_char, mul_pow, mul_pow] at hdiff
  have e : (x^p - x) * (v - c*w)^p = 0 := by
    rw [sub_pow_char, mul_pow]
    calc
      _ = (b^p*w^p + x^p*v^p) - (b*w^p + x*v^p) -
            (b^p - b + (x^p - x)*c^p)*w^p := by ring
      _ = 0 := by rw [hdiff, hc, sub_self, zero_mul, sub_zero]
  by_contra hn
  exact mul_ne_zero (sub_ne_zero.mpr hx) (pow_ne_zero p (sub_ne_zero.mpr hn)) e

/-- The first two coefficients of a nonconstant pure power under a rising
factorial multiplier determine the exponent of the output. -/
theorem output_power [IsDomain F] (x h d r : F) (hx : x + 1 ≠ h)
    (hfirst : h*d = (x+1)*r) (hsecond : (h+1)*(d-1) = (x+2)*(r-1)) :
    r = -h := by
  have he : (x+1-h)*(r+h) = 0 := by
    calc
      _ = h*((h+1)*(d-1) - (x+2)*(r-1)) -
          (h+1)*(h*d - (x+1)*r) := by ring
      _ = 0 := by rw [hfirst, hsecond, sub_self, sub_self, mul_zero, mul_zero, sub_zero]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hx))

/-- If the lifted congruence is shorter than p and the positive residual
is shorter than the multiplier m, then no integral shift can absorb it. -/
theorem residual_root (p m a t : ℤ) (ha : 0 < a) (ham : a < m)
    (hp : (a + m*t).natAbs < p.natAbs) : ¬p ∣ a + m*t := by
  intro hd
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hp
  have hm : m ∣ a := by
    refine ⟨-t, ?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left he
  exact (not_le_of_gt ham) (Int.le_of_dvd ha hm)

#print axioms output_power
#print axioms residual_root
#print axioms frobenius_test
#print axioms orientations
#print axioms diagonal
#print axioms singular
#print axioms move
#print axioms finite_factor
#print axioms compare_factor

end ProximityGap.PaleyRankOneDefect
