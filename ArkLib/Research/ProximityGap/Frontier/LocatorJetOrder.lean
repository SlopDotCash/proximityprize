/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Loss of rank in a family of truncated series

The determinant step in the dyadic locator argument. We work with
polynomial representatives of jets in the variable X. The parameter
of the family is a separate field element. Row i has a known loss of
order r i. An exceptional parameter gives a relation using a column
of small starting order. The final bound uses a coefficient polynomial
of the determinant supplied by the Wronskian computation.
-/

set_option autoImplicit false

namespace ProximityGap.LocatorJetOrder

open Finset Polynomial Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Factor a possibly different monomial from each column. -/
theorem column_order (M : Matrix ι ι K[X]) (h : ι → ℕ)
    (hc : ∀ i j, X ^ h j ∣ M i j) : X ^ (∑ j, h j) ∣ M.det := by
  choose f hf using hc
  let A := Matrix.of f
  have hm : M = Matrix.of (fun i j => X ^ h j * A i j) := by
    ext i j : 1
    exact hf i j
  rw [hm, det_mul_row, prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

/-- Replacing column k by a linear combination which vanishes through
order J-1 raises the lower bound on the determinant order by J-h k. -/
theorem replace_column (M : Matrix ι ι K[X]) (h : ι → ℕ)
    (hc : ∀ i j, X ^ h j ∣ M i j) (c : ι → K[X]) (k : ι) (hk : (c k).coeff 0 ≠ 0)
    (J : ℕ) (hz : ∀ i, X ^ J ∣ ∑ j, c j * M i j) :
    X ^ (J + ∑ j ∈ univ.erase k, h j) ∣ M.det := by
  let v := fun i => ∑ j, c j • M i j
  let a := fun j => if j = k then J else h j
  have inc : ∀ i j, X ^ a j ∣ M.updateCol k v i j := by
    intro i j
    by_cases hj : j = k
    · subst j
      simpa [a, v, updateCol_apply, smul_eq_mul] using hz i
    · simpa [a, updateCol_apply, hj] using hc i j
  have hs : ∑ j, a j = J + ∑ j ∈ univ.erase k, h j := by
    rw [← add_sum_erase univ a (mem_univ k)]
    have he : ∑ j ∈ univ.erase k, a j = ∑ j ∈ univ.erase k, h j := by
      apply sum_congr rfl
      intro j hj
      exact ite_eq_right (mem_erase.mp hj).1
    rw [he]
    simp [a]
  have hd := column_order _ a inc
  dsimp only [v] at hd
  rw [hs, det_updateCol_sum, smul_eq_mul] at hd
  exact prime_X.pow_dvd_of_dvd_mul_left _ (mt X_dvd_iff.mp hk) hd

/-- Allow loss of r i coefficients in row i, as for derivatives in
a Wronskian. The two orders are compared without truncated subtraction. -/
theorem coefficient_zero (M : Matrix ι ι K[X]) (h r : ι → ℕ)
    (hc : ∀ i j, X ^ h j ∣ X ^ r i * M i j)
    (c : ι → K[X]) (k : ι) (hk : (c k).coeff 0 ≠ 0) (J v : ℕ)
    (hz : ∀ i, X ^ J ∣ X ^ r i * ∑ j, c j * M i j)
    (gap : v + (∑ i, r i) < J + ∑ j ∈ univ.erase k, h j) :
    M.det.coeff v = 0 := by
  let A := Matrix.of fun i j => X ^ r i * M i j
  have hv : ∀ i, X ^ J ∣ ∑ j, c j * A i j := by
    intro i
    simpa only [A, of_apply, mul_sum, mul_left_comm (X ^ r i)] using hz i
  have hd := replace_column A h hc c k hk J hv
  dsimp only [A] at hd
  rw [det_mul_column, prod_pow_eq_pow_sum] at hd
  have zero := X_pow_dvd_iff.mp hd _ gap
  simpa only [coeff_X_pow_mul] using zero

/-- A nonzero determinant coefficient controls the number of exceptional
parameters. All rows and coefficients of the relation can vary with a. -/
theorem exceptional_card (M : K → Matrix ι ι K[X]) (h r : ι → ℕ)
    (J D v : ℕ) (hv : v ≤ ∑ j, h j) (hJ : D + (∑ i, r i) ≤ J)
    (p : K[X]) (hp : p ≠ 0) (hev : ∀ a, p.eval a = (M a).det.coeff v)
    (S : Finset K)
    (hc : ∀ a ∈ S, ∀ i j, X ^ h j ∣ X ^ r i * M a i j)
    (rel : ∀ a ∈ S, ∃ c : ι → K[X], ∃ k : ι, (c k).coeff 0 ≠ 0 ∧ h k < D ∧
      ∀ i, X ^ J ∣ X ^ r i * ∑ j, c j * M a i j) :
    S.card ≤ p.natDegree := by
  apply card_le_degree_of_subset_roots
  intro a ha
  change a ∈ S at ha
  obtain ⟨c, k, hk, hkD, kill⟩ := rel a ha
  rw [mem_roots hp, IsRoot.def, hev]
  apply coefficient_zero (M a) h r (hc a ha) c k hk J v kill
  have hsum := add_sum_erase univ h (mem_univ k)
  omega

#print axioms column_order
#print axioms replace_column
#print axioms coefficient_zero
#print axioms exceptional_card
end ProximityGap.LocatorJetOrder
