/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaTriangularLayer

/-! # Additivity of the full weight

Track site degree and jet weight in one variable. Keep all five
direction variables as independent markers so that monomials of
equal weight can still be read separately. -/

set_option autoImplicit false

namespace ProximityGap.McaTriangularLayer

open Polynomial
noncomputable section

variable {F : Type*} [Field F]

private def track (D : ℕ) : MvPolynomial Dir F[X] →+* Polynomial (MvPolynomial Dir F) :=
  MvPolynomial.eval₂Hom (mapRingHom MvPolynomial.C)
    fun i => X ^ (countJet i * D) * C (MvPolynomial.X i)

private theorem track_monomial (D : ℕ) (d : Dir →₀ ℕ) (c : F[X]) :
    track D (MvPolynomial.monomial d c) =
      (c * X ^ (grade countJet d * D)).map MvPolynomial.C *
        C (MvPolynomial.monomial d 1) := by
  rw [track, MvPolynomial.eval₂Hom_monomial, coe_mapRingHom, Finsupp.prod,
    Polynomial.map_mul, Polynomial.map_pow, map_X, mul_assoc]
  simp only [mul_pow, ← pow_mul, ← map_pow, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_pow_eq_pow_sum, MvPolynomial.prod_X_pow_eq_monomial]
  simp only [grade, Finset.sum_mul, mul_right_comm (countJet _) D]

/-- Reading one direction monomial shifts its site polynomial by the jet weight. -/
private theorem track_coeff (D : ℕ) (p : MvPolynomial Dir F[X]) (n : ℕ) (d : Dir →₀ ℕ) :
    ((track D p).coeff n).coeff d = (p.coeff d * X ^ (grade countJet d * D)).coeff n := by
  conv_lhs => rw [p.as_sum, map_sum, finsetSum_coeff, MvPolynomial.coeff_sum]
  simp only [track_monomial, coeff_mul_C, coeff_map, MvPolynomial.C_mul_monomial,
    mul_one, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single d]
  · simp
  · intro u _ h
    simp [h]
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]

private theorem track_ne_zero (D : ℕ) {p : MvPolynomial Dir F[X]} (hp : p ≠ 0) :
    track D p ≠ 0 := by
  intro h
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hp
  apply mul_ne_zero (MvPolynomial.mem_support_iff.mp hd)
    (pow_ne_zero (grade countJet d * D) (X_ne_zero (R := F)))
  ext n
  rw [← track_coeff, h]
  simp

/-- Site degree has weight one, the scalar has weight zero, and each jet has weight D. -/
def wt (D : ℕ) (p : MvPolynomial Dir F[X]) : ℕ := (track D p).natDegree

/-- The full weight is additive on nonzero products. -/
theorem wt_mul (D : ℕ) {p q : MvPolynomial Dir F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    wt D (p * q) = wt D p + wt D q := by
  unfold wt
  rw [map_mul, natDegree_mul (track_ne_zero D hp) (track_ne_zero D hq)]

/-- A weight bound is precisely the family of coefficient bounds on the support. -/
theorem wt_le_iff (D N : ℕ) (p : MvPolynomial Dir F[X]) :
    wt D p ≤ N ↔ ∀ d ∈ p.support, (p.coeff d).natDegree + grade countJet d * D ≤ N := by
  rw [wt, natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h d hd
    rw [← natDegree_mul_X_pow _ (MvPolynomial.mem_support_iff.mp hd),
      natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [← track_coeff, h n hn]
    simp
  · intro h n hn
    ext d
    rw [track_coeff]
    by_cases hd : d ∈ p.support
    · have hl := (h d hd).trans_lt hn
      rw [← natDegree_mul_X_pow _ (MvPolynomial.mem_support_iff.mp hd)] at hl
      rw [coeff_eq_zero_of_natDegree_lt hl]
      simp
    · simp [MvPolynomial.notMem_support_iff.mp hd]

end
end ProximityGap.McaTriangularLayer
