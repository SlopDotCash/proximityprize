/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SectionTelescope
import ArkLib.Research.ProximityGap.Frontier.SectionResidues

/-! # Polynomial bound on the initial proper intersection

Use weight level 12*n. This cofinal choice removes floors from the
three-dimensional leading coefficient. All lower terms are explicit.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.SectionHilbert
open MvPolynomial Module

theorem trianglePoly (A n : ℕ) :
    (triangle A (12*n)).ncard ≤ 12*(n+1)*(n+2)*(n+3) := by
  have h := triangleBound A (12*n)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 12)] at h
  have c := pyramid_count n (n+1) 1 (by decide) (by omega)
  linarith only [h,c]

theorem boundaryPoly (A n s R : ℕ) (hA : 12*n ≤ A) (hs : s ≤ R) :
    (boundary A (12*n) s).ncard + 13*n*(n+1)*(n+2) ≤
      3*(A+R+31)*(n+1)*(n+2) := by
  have h := boundaryBound A (12*n) s R hs
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 12)] at h
  let L := A+1-(12*n-R-27)/4
  have hL : 3*n ≤ L := by unfold L; omega
  have hh : L+3*n ≤ A+R+31 := by unfold L; omega
  have c := pyramid_count n L 3 (by decide) hL
  have big := Nat.mul_le_mul_right (n+2) (Nat.mul_le_mul_right (n+1) hh)
  change _ ≤ 6 * (pyramid n L 3).card at h
  linarith only [h,c,big]

/-- A finite-level polynomial estimate. At A=12*a*r and n=b*r, the
cubic coefficient on the right minus the explicit debit on the left
equals b²(12b(dz+uw)+(36a-25b)wz). -/
theorem polynomialBound {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {H G : MvPolynomial (Fin 5) K} (hH : Prime H) (proper : ¬ H ∣ G)
    (φ : MvPolynomial (Fin 5) K →ₐ[K] R) (hh : φ H = 0) (hg : φ G = 0)
    {A n d w u z : ℕ} (hd : deg H = d) (hw : weightedTotalDegree (fun j => j.val) H = w)
    (hu : deg G = u) (hz : weightedTotalDegree (fun j => j.val) G = z)
    (hwd : w ≤ d) (ha : 12*n+d+u ≤ A) :
    finrank K ((slice K (fun j : Fin 5 => j.val) A (12*n) 0 0).map φ.toLinearMap) +
      w*z*(13*n*(n+1)*(n+2)) ≤
      ((d-w)*z+u*w)*(12*(n+1)*(n+2)*(n+3)) + w*z*(3*(A+(w+z)+31)*(n+1)*(n+2)) := by
  let P := 3*(A+(w+z)+31)*(n+1)*(n+2) - 13*n*(n+1)*(n+2)
  have hp (s : ℕ) (hs : s ≤ w+z) : (boundary A (12*n) s).ncard ≤ P := by
    have := boundaryPoly A n s (w+z) (by omega) hs
    unfold P
    omega
  have hP : P + 13*n*(n+1)*(n+2) ≤ 3*(A+(w+z)+31)*(n+1)*(n+2) := by
    have := boundaryPoly A n 0 (w+z) (by omega) (Nat.zero_le _)
    unfold P
    omega
  have h := graphInput A (12*n) hH proper φ hh hg hd hw hu hz hwd ha hp
  have ht := Nat.mul_le_mul_left ((d-w)*z+u*w) (trianglePoly A n)
  have he := Nat.mul_le_mul_left (w*z) hP
  linarith only [h,ht,he]

#print axioms trianglePoly
#print axioms boundaryPoly
#print axioms polynomialBound
end ProximityGap.SectionHilbert
