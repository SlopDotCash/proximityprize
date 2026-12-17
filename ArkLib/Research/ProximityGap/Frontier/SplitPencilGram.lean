/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three Fourier levels and critical-point counts

The geometric and cyclotomic inputs are written in split-pencil-gram.md
and half-successor-critical-points.md. Here we check the Gram identity,
the shared energy comparison, and the integer implications.
-/

set_option autoImplicit false
namespace ProximityGap.SplitPencilGram

/-- Cauchy–Binet for three columns and their conjugates.
The weights can be absorbed into the columns. -/
theorem three_columns {K : Type*} [CommRing K]
    (a b c d e f A B C D E F : K) :
    (a*A+b*B+c*C)*(d*D+e*E+f*F) - (a*D+b*E+c*F)*(d*A+e*B+f*C) =
      (a*e-b*d)*(A*E-B*D) + (a*f-c*d)*(A*F-C*D) + (b*f-c*e)*(B*F-C*E) := by
  ring

/-- Cauchy–Binet including the antipodal column. -/
theorem four_columns {K : Type*} [CommRing K]
    (a b c d e f g h A B C D E F G H : K) :
    (a*A+b*B+c*C+d*D)*(e*E+f*F+g*G+h*H) -
      (a*E+b*F+c*G+d*H)*(e*A+f*B+g*C+h*D) =
      (a*f-b*e)*(A*F-B*E) + (a*g-c*e)*(A*G-C*E) + (a*h-d*e)*(A*H-D*E) +
      (b*g-c*f)*(B*G-C*F) + (b*h-d*f)*(B*H-D*F) + (c*h-d*g)*(C*H-D*G) := by
  ring

/-- Squared-trace comparison with weights 4, 2 and 1. The minor
between the lightest columns has its own lower bound. -/
theorem block {a b c d t : ℝ} (h : 4*(8*a^2+4*b^2+2*c^2+4*d^2) ≤ t^2)
    (ht : 0 ≤ t) (ha : 981/1000 ≤ a) (hb : 981/1000 ≤ b)
    (hc : 200/1000 ≤ c) (hd : 400/1000 ≤ d) : 7 * (2001/2000) ≤ t := by
  by_contra! bad
  nlinarith [mul_self_le_mul_self (by linarith) ha,
    mul_self_le_mul_self (by linarith) hb, mul_self_le_mul_self (by linarith) hc,
    mul_self_le_mul_self (by linarith) hd, mul_self_lt_mul_self ht bad]

/-- The fourth block starts at level nine and tolerates larger rounding losses. -/
theorem last_block {a b c d t : ℝ} (h : 4*(8*a^2+4*b^2+2*c^2+4*d^2) ≤ t^2)
    (ht : 0 ≤ t) (ha : 980/1000 ≤ a) (hb : 980/1000 ≤ b)
    (hc : 200/1000 ≤ c) (hd : 400/1000 ≤ d) : 7 * (999/1000) ≤ t := by
  by_contra! bad
  nlinarith [mul_self_le_mul_self (by linarith) ha,
    mul_self_le_mul_self (by linarith) hb, mul_self_le_mul_self (by linarith) hc,
    mul_self_le_mul_self (by linarith) hd, mul_self_lt_mul_self ht bad]

/-- Four blocks exhaust more than all the Parseval energy, even
discarding the part of width 1/4096. -/
theorem four_blocks {a b c d : ℝ} (ha : 7 * (2001/2000) ≤ a)
    (hb : 7 * (2001/2000) ≤ b) (hc : 7 * (2001/2000) ≤ c)
    (hd : 7 * (999/1000) ≤ d) :
    1 < a/8 + b/64 + c/512 + d/4096 := by linarith

/-- After row reduction the odd versus twice-odd determinant has
strictly smaller leading order in its first term, if below the cutoff. -/
theorem orders {i j m : ℕ} (hij : i < j) (h : 2*i+j < m) :
    2*i+j < i+2*j ∧ 3*(4*i+j) ≤ 5*(2*i+j) ∧ 2*i+j < m := by omega

/-- The order ranges cover the three ways of paying for a final block. -/
theorem tail_ranges {v m : ℕ} (h : v < m) (hs : m ≤ 8*v) :
    (m ≤ 2*v) ∨ (m ≤ 4*v ∧ 2*v < m) ∨ (m ≤ 8*v ∧ 4*v < m) := by omega

/-- Consequence of the plane Wronskian including both central fibers. -/
theorem plane {m c s r : ℕ} (hm : 2 ≤ m)
    (h : 4*m-4+r ≤ 3*(m+s+c-2)) :
    m+2+r ≤ 3*c + 3*s := by omega

/-- Dimension comparison with the moving companion imposed as one
cubic equation. The assumptions allow all three overlap patterns. -/
theorem companion {h d ρ δ c : ℕ}
    (hd : d = 268435455) (hh : h = (d-1)/2)
    (hr : ρ ≤ 2) (hl : δ ≤ 1)
    (hcount : 2*(h+1) ≤ h+5*d+(5*d+4+c)+1-(10*d-δ)+3*ρ) :
    134217717 ≤ c ∧ h ≤ c + 3 + δ + 3*ρ := by omega

/-- Total critical points from the degree of the quadratic expression
in the homogeneous coordinates and their derivatives. -/
theorem total_points {ρ δ g c : ℕ}
    (hr : ρ ≤ 2) (hl : δ ≤ 1)
    (h : 3*268435455 - (ρ+δ) ≤ 2*268435455 + 3*ρ + (4+δ) + c + g) :
    268435441 ≤ c + g ∧ 268435455 ≤ c + g + 4 + 4*ρ + 2*δ := by omega

#print axioms three_columns
#print axioms four_columns
#print axioms block
#print axioms last_block
#print axioms four_blocks
#print axioms orders
#print axioms tail_ranges
#print axioms plane
#print axioms companion
#print axioms total_points

end ProximityGap.SplitPencilGram
