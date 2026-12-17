/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaTriangularLayer

/-! # Additivity of the largest grade in a polynomial support

Scale each variable by a power of an auxiliary parameter. The original
variables distinguish monomials even when their parameter degrees agree.
-/

set_option autoImplicit false

namespace ProximityGap.McaTriangularLayer

open Polynomial
noncomputable section

variable {R σ : Type*} [CommRing R]

/-- Maximum weighted grade of a monomial with nonzero coefficient, or zero
for the zero polynomial. -/
def topGrade (w : σ → ℕ) (p : MvPolynomial σ R) : ℕ :=
  p.support.sup (grade w)

theorem topGrade_le_iff (w : σ → ℕ) (N : ℕ) (p : MvPolynomial σ R) :
    topGrade w p ≤ N ↔ ∀ d ∈ p.support, grade w d ≤ N :=
  Finset.sup_le_iff

private def gradeLift (w : σ → ℕ) : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) fun i => C (MvPolynomial.X i) * X ^ w i

private theorem gradeLift_spec (w : σ → ℕ) {p : MvPolynomial σ R} (hp : p ≠ 0) :
    gradeLift w p ≠ 0 ∧ (gradeLift w p).natDegree = topGrade w p := by
  classical
  have hc : ∀ a : R, gradeLift w (MvPolynomial.C a) = C (MvPolynomial.C a) := by
    simp [gradeLift]
  have hx : ∀ i, Top (gradeLift w (MvPolynomial.X i : MvPolynomial σ R)) (w i)
      (MvPolynomial.C ((1 : R) ^ w i) * MvPolynomial.X i) := by
    intro i
    simp only [gradeLift, MvPolynomial.eval₂Hom_X', one_pow, map_one, one_mul]
    exact ⟨natDegree_C_mul_X_pow_le _ _, by simp⟩
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image _ (grade w)
    (MvPolynomial.support_nonempty.mpr hp)
  have hcoeff : (gradeLift w p).coeff (grade w d) ≠ 0 := by
    intro h
    have hread := read_top _ _ _ _ hc hx p d hd hmax
    rw [h] at hread
    exact MvPolynomial.mem_support_iff.mp hd (by simpa using hread.symm)
  refine ⟨fun h => hcoeff (by simp [h]), le_antisymm ?_ ?_⟩
  · conv_lhs => rw [p.as_sum, map_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
    exact (diagonal _ _ _ _ hc hx u (p.coeff u)).1.trans (Finset.le_sup hu)
  · exact ((topGrade_le_iff w _ p).mpr hmax).trans (le_natDegree_of_ne_zero hcoeff)

theorem topGrade_mul [IsDomain R] (w : σ → ℕ) {p q : MvPolynomial σ R}
    (hp : p ≠ 0) (hq : q ≠ 0) : topGrade w (p * q) = topGrade w p + topGrade w q := by
  obtain ⟨hp', ep⟩ := gradeLift_spec w hp
  obtain ⟨hq', eq⟩ := gradeLift_spec w hq
  rw [← (gradeLift_spec w (mul_ne_zero hp hq)).2, map_mul, natDegree_mul hp' hq', ep, eq]

end
end ProximityGap.McaTriangularLayer
