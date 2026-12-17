/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Local powers and the half-rate colon comparison

The ideal equality is in the quotient by a general local equation.
The estimates use lengths and degree bounds from mca-colon-ideal.md.
The geometric derivation of those bounds is outside this module.
-/

set_option autoImplicit false
namespace ProximityGap.McaColonIdeal

open Ideal

/-- Principal ideal, used in sums presenting the two local generators. -/
def principal {R : Type*} [CommRing R] (x : R) : Ideal R := Ideal.span {x}

/-- Clearing denominators on the plane curve. No assumption of a domain
is needed here, including when the curve is nonreduced. -/
theorem power_on_curve {R : Type*} [CommRing R] {a b A B : R}
    (h : a*A+b*B = 0) (j : ℕ) :
    principal a ^ j * ((principal a + principal b)^2 * (principal A + principal B))^j =
      principal B ^ j * (principal a + principal b)^(3*j) := by
  have step : principal a * (principal A + principal B) =
      principal B * (principal a + principal b) := by
    unfold principal
    rw [mul_add, mul_add, span_singleton_mul_span_singleton, span_singleton_mul_span_singleton,
      span_singleton_mul_span_singleton, span_singleton_mul_span_singleton,
      eq_neg_of_add_eq_zero_left h, span_singleton_neg, mul_comm B a, mul_comm B b, add_comm]
  rw [pow_mul, ← mul_pow, ← mul_pow]
  congr 1
  rw [mul_left_comm, step]
  ring

/-- Twice the Hilbert function sum through degree 3j-1, after cutting by
one form of degree d. This saves at least 3d-4 over the rough mixed term. -/
theorem layer {d j : ℚ} (hj : 1 ≤ j) :
    3*j*(3*j+1) - max (3*j-d) 0 * (max (3*j-d) 0+1) ≤ 6*j*d - 3*d + 4 := by
  by_cases h : d ≤ 3*j
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [sq_nonneg (d-2)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    have h' := mul_nonneg (show 0 ≤ 6*j-3 by linarith) (sub_nonneg.mpr (le_of_not_ge h))
    linarith only [h', sq_nonneg (3*j-2)]

/-- For each new power, use the preceding power as a bound for the
kernel of restriction to the curve. All lengths are doubled. -/
theorem accumulate {d l : ℚ} (cost : ℕ → ℚ) (hz : cost 0 = 0)
    (step : ∀ j : ℕ, let t : ℚ := j+1
      cost (j+1) ≤ cost j + 2*t*(l-1) + 3*t*(3*t+1) -
        max (3*t-d) 0 * (max (3*t-d) 0+1)) (r : ℕ) :
    cost r ≤ (l+3*d-1)*r*(r+1)-(3*d-4)*r := by
  induction r with
  | zero => simp [hz]
  | succ r ih =>
    have h := step r
    dsimp only at h
    push_cast
    have h' := layer (d := d) (j := (r : ℚ)+1) (by simp)
    linarith only [ih, h, h']

/-- Subtract the minimum cokernel length for multiplication by a
parameter to order 3r/2. The two terms involving d cancel exactly. -/
theorem subtract_parameter (l d r : ℚ) :
    4*((l+3*d-1)*r*(r+1)-(3*d-4)*r -
      (d*r*(d*r+1) - (d*r-3*r/2)*(d*r-3*r/2+1))) =
    (4*l+5)*r^2+(4*l+6)*r := by ring

/-- The strict fibre cutoff has a favorable correction even if cr is
not integral. Here m is its ceiling. -/
theorem source {m c r K w : ℚ} (hl : c*r ≤ m) (hu : m ≤ c*r+1)
    (hk : w*(c*r) ≤ r*K) (hw : 0 ≤ w) :
    r^2*(c*K-w*c^2/2) + w*c*r/2 ≤ m*r*K-w*m*(m-1)/2 := by
  have h := mul_nonneg (sub_nonneg.mpr hl)
    (add_nonneg (sub_nonneg.mpr hk)
      (mul_nonneg hw (show 0 ≤ (1-(m-c*r))/2 by linarith)))
  linarith only [h]

/-- Normalized surplus, with u the excess weight, w the ratio D/n,
c the fibre cutoff per unit order, z the reciprocal order. -/
def surplus (c w u z : ℚ) : ℚ :=
  c*(5*w+(c-5)/2+u)-w*c^2/2+w*c*z/2 -
    ((30*w+11*u)*(1+z)/2 + 5/8 + 3*z/4)

def gap (c z : ℚ) : ℚ := c^2/4-65/8+(c-33)*z/4

theorem worst {c w u z : ℚ} (h₁ : 57/10 ≤ c) (h₂ : c ≤ 6)
    (hw : w ≤ 1/2) (hu : 0 ≤ u) (hz : 0 ≤ z) (ht : z ≤ 1/4000) :
    gap c z + 19/100*u ≤ surplus c w u z := by
  have a : 0 ≤ 15*(1+z)-5*c+c^2/2-c*z/2 := by
    linarith only [sq_nonneg (c-5), mul_nonneg (sub_nonneg.mpr h₂) hz, hz]
  have b : 0 ≤ c - 11*(1+z)/2 - 19/100 := by linarith
  unfold gap surplus
  linarith only [mul_nonneg a (sub_nonneg.mpr hw), mul_nonneg b hu]

/-- Sufficient dimension for a polynomial solution retaining a nonzero
projection to the chosen columns after removing redundant columns. -/
theorem polynomial_kernel {rank dim q h t : ℕ}
    (hd : rank+q ≤ dim) (hq : rank*t < q*(h+1)) :
    rank*(h+1+t) < dim*(h+1) := by
  have hm := Nat.mul_le_mul_right (h+1) hd
  rw [add_mul] at hm
  rw [mul_add rank (h+1)]
  exact lt_of_lt_of_le (Nat.add_lt_add_left hq _) hm


/-- Weighted column price. The hypotheses are the lower bound on the
projected kernel and the rank bound after removing rows lost on marks.
All dimensions here are normalized by the same factor. -/
theorem price_columns {m S q g u e : ℚ}
    (hg : 0 < g) (hG : g ≤ 3/1000) (hu : 0 ≤ u) (he : 0 ≤ e)
    (hs : 8124/1000 ≤ S) (hq : g+19/100*u+e/2 ≤ q)
    (hr : m+S-q ≤ 2403/100+802/100*u-1875/1000+2001/1000*e) :
    (253*m + 7*S)*g < 3615*q := by
  have h : 253*m + 7*S ≤ 253*q+3608+2030*u+507*e := by
    linarith only [hr, hs, hu, he]
  have hq' : 0 < q := by linarith
  have hm : (253*q+2030*u+507*e)*g ≤ (253*q+2030*u+507*e)*(3/1000) :=
    mul_le_mul_of_nonneg_left hG (by linarith)
  linarith only [mul_le_mul_of_nonneg_right h hg.le, hm, hq, hq', hu, he]

/-- The independent product columns need greater degree allowance
than the source columns. The number of coefficients still exceeds
the image dimension. -/
theorem weighted_kernel {m S q rank H a b : ℕ}
    (hr : rank+q = m+S) (h : m*a+S*b < q*(H+1)) :
    rank*(H+1) < m*(H+1-a)+S*(H+1-b) := by
  have he := congrArg (fun x => x*(H+1)) hr
  rw [add_mul, add_mul] at he
  rw [Nat.mul_sub, Nat.mul_sub]
  omega

def plane (L d j : ℕ) : ℕ := d*max L (10*j)+5*j

def budget (L d H : ℕ) : ℕ :=
  plane L 328 17000 + plane L 161 1750 + plane L 15 750 +
    3*plane L 24000 401000000 + plane L d (d+H) + 502*2^30+11750

/-- Agreement numerator in units of 1/10^7. Check both strict degree
roundings, the cleared scalar-height inequality and the production price. -/
def profile (s r H d L b : ℕ) : Bool :=
  let D := 10^7
  let C := 5*D+s
  let N := 2*C^2*r - (65*D^2*r+2*D*(33*D-C))
  decide (r % 2 = 0 ∧ 4000 ≤ r ∧ 3615*r*(8*D^2*r) ≤ H*N ∧
    d = (C*r-1)/D ∧ L = 2^30+1-(s*2^30+D-1)/D ∧
    2*d*(d-1)*2^30 < 2^(128+b) ∧ budget L d H < 2^b)

theorem profiles :
    profile 7008825 668236 473051608482486 3809534 321174971 74 ∧
    profile 7008840 522430 289135319236208 2978312 321173360 73 ∧
    profile 7008950 200926 42767479265748 1145458 321161549 69 ∧
    profile 7009000 157006 26114382312537 895075 321156180 68 ∧
    profile 7010000 29230 904945297142 166640 321048806 61 ∧
    profile 7011000 16114 275066268000 91867 320941432 58 ∧
    profile 7013100 8298 72900715603 47309 320715946 55 ∧
    profile 7014600 6162 40208921830 35132 320554885 54 ∧
    profile 7016000 4968 26144390098 28325 320404561 53 := by decide

/-- Conditional implication for the first row of the table. -/
theorem tolerance {M p : ℕ} (hp : 2^202 ≤ p)
    (hm : M ≤ budget 321174971 3809534 473051608482486) :
    2^128*M < p := by
  have h : M < 2^74 := lt_of_le_of_lt hm (by decide)
  calc
    2^128*M < 2^128*2^74 := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = 2^202 := by decide
    _ ≤ p := hp

#print axioms power_on_curve
#print axioms layer
#print axioms accumulate
#print axioms subtract_parameter
#print axioms source
#print axioms worst
#print axioms polynomial_kernel
#print axioms price_columns
#print axioms weighted_kernel
#print axioms profiles
#print axioms tolerance

end ProximityGap.McaColonIdeal
