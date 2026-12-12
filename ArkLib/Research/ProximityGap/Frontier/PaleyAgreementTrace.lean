/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Three-row determinants and agreement sets

The first estimate uses the squared norms on the agreement and disagreement
parts of a pair of rows. The last theorem checks the numerical contradiction
conditional on the rearrangement and spectral estimates in the research note.
-/

namespace ProximityGap.PaleyAgreementTrace

/-- Here g is the absolute row correlation. The sign of the mixed moment c
uses the same orientation, and s is the sum of the two squared row norms
in the Gram matrix. The error e is allowed in the agreement inequality. -/
theorem pair (g s c e : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1) (he : 0 ≤ e)
    (agree : s + 2*c ≤ 1 + 2*g + e) (differ : s - 2*c ≤ (1-g)^2) :
    2*s ≤ 2 + g^2 + e ∧
    (1-g^2)*(s-1) ≤ 2*(1-g^2-s+2*g*c) + 2*e := by
  have hs : 0 ≤ 2 + g^2 + e - 2*s := by linarith
  refine ⟨by linarith, ?_⟩
  have h₁ := mul_nonneg hg (sub_nonneg.mpr differ)
  have h₂ := mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg (show 0 ≤ 3+g by linarith) hs)
  have h₃ := mul_nonneg (sq_nonneg (1-g)) (sq_nonneg g)
  have h₄ := mul_nonneg (sq_nonneg (1+g)) he
  linarith only [h₁, h₂, h₃, h₄]

/-- A truncated quadratic for applying prefix bounds at a specified first moment. -/
theorem truncate (q w c : ℝ) (hq : 0 ≤ q) (hw : q ≤ w) :
    q^2 ≤ c*q + max 0 (w*(w-c)) := by
  by_cases h : q ≤ c
  · nlinarith only [mul_nonneg hq (sub_nonneg.mpr h), le_max_left (0 : ℝ) (w*(w-c))]
  · have h' : 0 ≤ w+q-c := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw) h', le_max_right (0 : ℝ) (w*(w-c))]

/-- The bound on the largest squared singular value follows by clipping at
the point where the new linear prefix meets the old square-root prefix. -/
theorem clip (r T : ℝ) (ht : 0.638 ≤ T)
    (h : 2*(1-T) ≤ r*((0.666-0.25)/0.666^2) → r < 0.772) : r < 0.772 := by
  by_contra hn
  exact hn (h (by linarith))

/-- End of the limiting argument. The norm r, residual norm y, fourth
moment Q and mean determinant D here are all normalized. -/
theorem trace_lt (T Q D r y : ℝ) (hr : T ≤ r) (hcap : r ≤ 0.772)
    (hy : 0 ≤ y) (hy' : y ≤ 1-r) (hsq : y^2 = T-r^2)
    (hlo : 3*T-1-2*Q ≤ 2*D) (hhi : D ≤ 1-3*T+2*(r^3+y^3))
    (hQ : Q ≤ (2-r)/3*T + (2*r-1)*(129+1058*r)/3000) :
    T < 0.638 := by
  by_contra! ht
  have hr' : 0.762 ≤ r := by
    by_contra! h
    nlinarith only [hsq, ht, mul_self_le_mul_self hy hy',
      mul_nonneg (show 0 ≤ 0.762-r by linarith) (show 0 ≤ 0.762+r-1 by linarith)]
  have hy₀ : 0.2049 ≤ y := by
    by_contra! h
    nlinarith only [ht, hsq, mul_self_le_mul_self (show 0 ≤ r by linarith) hcap,
      mul_self_le_mul_self hy h.le]
  have aux : 0 ≤ 0.357*(y+0.2049)-(y^2+y*0.2049+0.2049^2) := by
    nlinarith only [hy₀, mul_nonneg (show 0 ≤ 0.238-y by linarith)
      (show 0 ≤ y+0.2049 by linarith)]
  have a := mul_nonneg (sub_nonneg.mpr hy₀) aux
  have b := mul_nonneg (sub_nonneg.mpr hcap)
    (show 0 ≤ r^2+0.415*r+0.772*0.415 by nlinarith)
  have upper : D < 0.024 := by linarith only [a, b, hhi, ht, hsq]
  have c := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 5+2*r by linarith)
  have d := mul_nonneg (sub_nonneg.mpr hcap)
    (show 0 ≤ 2116*(r+0.772)-800-638 by linarith)
  linarith only [upper, hlo, hQ, c, d]

#print axioms pair
#print axioms truncate
#print axioms clip
#print axioms trace_lt

end ProximityGap.PaleyAgreementTrace
