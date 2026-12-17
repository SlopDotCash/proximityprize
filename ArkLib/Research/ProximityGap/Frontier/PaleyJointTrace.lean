/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two signed response energies and a fourth trace

The chord identity retains the cost of partially intersecting negative
neighborhoods. The tangent and tail identities use a common slope k.
-/

namespace ProximityGap.PaleyJointTrace

/-- For rows with negative masses a ≤ b, common negative mass h
and inner product g, the nonnegative chord slack is 16 h (a - h). -/
theorem chord (a b h g : ℝ) (hg : g = 1-2*a-2*b+4*h) :
    g^2 + 16*h*(a-h) =
      2*(1-2*b)*g + (1-(1-2*a)-(1-2*b))*(1-2*b+2*a) := by
  rw [hg]
  ring

/-- Tangent inequality for the square of the response q.
The constant is supplied in denominator-free form. -/
theorem tangent (w c k q b : ℝ) (h : k < w) (hb : (w-k)*b = k*w*c^2) :
    k*q^2-b ≤ w*(q-c)^2 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [hb, sq_nonneg ((w-k)*q-w*c)]

/-- The derivative of w(q-c)^2 as a function of q² at q = l/t. -/
theorem slope (w c k l t : ℝ) (hw : w = 4*t-2) (hc : w*c = 2*(t+l-1))
    (hk : l*k = 2*(t-l)*(1-t)) :
    (w-k)*l = w*c*t := by
  rw [hc]
  rw [hw]
  linarith only [hk]

/-- Beyond the cutoff of the opposite sign maximum, the extra linear
term pays for at least w c², even after the tangent comparison. -/
theorem tail (w c k q l b : ℝ) (h : k ≤ w) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (hc : w*c ≤ 2*l) :
    k*q^2-b+w*c^2 ≤ w*(q-c)^2+4*l*q := by
  linarith only [hb, mul_nonneg (sub_nonneg.mpr h) (sq_nonneg q),
    mul_nonneg (sub_nonneg.mpr hc) hq]

/-- Combining the two energy deficits. Q' is the smaller signed
maximum and R bounds the trace after both deficits have been paid. -/
theorem joint (T slack R k J Q Q' F : ℝ)
    (h : T+slack ≤ R+k*(F-Q)-J*(F-Q')) :
    T+slack+(J-k)*(F-Q')+k*(Q-Q') ≤ R := by
  linarith only [h]

theorem bound (T slack R k J Q Q' F : ℝ) (hk : 0 ≤ k)
    (hj : k ≤ J) (ho : Q' ≤ Q) (hc : Q' ≤ F) (hs : 0 ≤ slack)
    (h : T+slack ≤ R+k*(F-Q)-J*(F-Q')) :
    T ≤ R := by
  linarith only [joint T slack R k J Q Q' F h, hs,
    mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hc),
    mul_nonneg hk (sub_nonneg.mpr ho)]

#print axioms chord
#print axioms tangent
#print axioms slope
#print axioms tail
#print axioms joint
#print axioms bound

end ProximityGap.PaleyJointTrace
