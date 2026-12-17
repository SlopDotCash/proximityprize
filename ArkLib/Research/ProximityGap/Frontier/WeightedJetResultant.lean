/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.Polynomial.FractionFieldResultant
import ArkLib.Data.MvPolynomial.WeightedDegree

/-! # Weighted degrees of multivariable elimination resultants

The Sylvester-column proof adapts `Polynomial.natDegree_resultant_le_of_coeff_natDegree_le`
from `ResultantDegree`. Unlike a coordinate degree, this bounds a whole
weighted jet degree, allowing weight zero for the independent variable.
The sharper offset proof adapts `WeightedHessianResultant.weighted_resultant_le`.
-/
set_option autoImplicit false
namespace ProximityGap.WeightedJetResultant
open MvPolynomial Finset
open scoped Polynomial
variable {R σ : Type*} [CommRing R]

/-- Padded resultants respect arbitrary nonnegative weights on coefficient variables.
No nonvanishing, field, degree-exactness, or characteristic hypothesis is needed. -/
theorem degree_le (w : σ → ℕ) (P Q : Polynomial (MvPolynomial σ R))
    (m n A B : ℕ)
    (hP : ∀ j, (P.coeff j).weightedTotalDegree w ≤ A)
    (hQ : ∀ j, (Q.coeff j).weightedTotalDegree w ≤ B) :
    (Polynomial.resultant P Q m n).weightedTotalDegree w ≤ n * A + m * B := by
  classical
  let M := Polynomial.sylvester P Q m n
  let cb : Fin (m + n) → ℕ := Fin.addCases (fun _ : Fin m => B) (fun _ : Fin n => A)
  have hentry (s : Equiv.Perm (Fin (m + n))) (i : Fin (m + n)) :
      (M (s i) i).weightedTotalDegree w ≤ cb i := by
    cases i using Fin.addCases with
    | left j =>
      simp only [cb, Fin.addCases_left]
      have he : M (s (.castAdd n j)) (.castAdd n j) =
          if (s (.castAdd n j) : ℕ) ∈ Set.Icc (j : ℕ) ((j : ℕ) + n) then
            Q.coeff ((s (.castAdd n j) : ℕ) - j) else 0 := by
        simp [M,Polynomial.sylvester]
      rw [he]
      split_ifs
      · exact hQ _
      · simp [weightedTotalDegree]
    | right j =>
      simp only [cb, Fin.addCases_right]
      have he : M (s (.natAdd m j)) (.natAdd m j) =
          if (s (.natAdd m j) : ℕ) ∈ Set.Icc (j : ℕ) ((j : ℕ) + m) then
            P.coeff ((s (.natAdd m j) : ℕ) - j) else 0 := by
        simp [M,Polynomial.sylvester]
      rw [he]
      split_ifs
      · exact hP _
      · simp [weightedTotalDegree]
  have hprod (s : Equiv.Perm (Fin (m + n))) (T : Finset (Fin (m + n))) :
      (∏ i ∈ T, M (s i) i) ∈ restrictWeightedDegree (R := R) w (∑ i ∈ T, cb i) := by
    induction T using Finset.induction_on with
    | empty => simpa using C_mem_restrictWeightedDegree (R := R) w 0 1
    | @insert a T ha ih =>
      rw [prod_insert ha, sum_insert ha]
      exact mul_mem_restrictWeightedDegree
        (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr (hentry s a)) ih
  change M.det.weightedTotalDegree w ≤ _
  rw [← mem_restrictWeightedDegree_iff_weightedTotalDegree_le, Matrix.det_apply]
  apply Submodule.sum_mem
  intro s _
  have hh := hprod s univ
  have he : (∑ i : Fin (m + n), cb i) = n * A + m * B := by
    simp [cb, Fin.sum_univ_add, Nat.add_comm]
  rw [he] at hh
  rw [Units.smul_def]
  exact (restrictWeightedDegree (R := R) w (n * A + m * B)).toAddSubgroup.zsmul_mem hh _

/-- Differentiating in the eliminated variable does not increase coefficient weights. -/
theorem derivative_coeff_le (w : σ → ℕ) (P : Polynomial (MvPolynomial σ R))
    (A : ℕ) (hP : ∀ j, (P.coeff j).weightedTotalDegree w ≤ A) (j : ℕ) :
    (P.derivative.coeff j).weightedTotalDegree w ≤ A := by
  rw [Polynomial.coeff_derivative]
  have hh := mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr (hP (j + 1))
  rw [← mem_restrictWeightedDegree_iff_weightedTotalDegree_le]
  have hh' : (j + 1) • P.coeff (j + 1) ∈ restrictWeightedDegree (R := R) w A :=
    (restrictWeightedDegree (R := R) w A).toAddSubmonoid.nsmul_mem hh (j + 1)
  simpa only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm] using hh'


private theorem sum_degree_le {ι : Type*} (w : σ → ℕ) (T : Finset ι)
    (f : ι → MvPolynomial σ R) (A : ℕ) (h : ∀ i ∈ T, (f i).weightedTotalDegree w ≤ A) :
    (∑ i ∈ T, f i).weightedTotalDegree w ≤ A := by
  rw [← mem_restrictWeightedDegree_iff_weightedTotalDegree_le]
  exact Submodule.sum_mem _ fun i hi =>
    mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr (h i hi)

private theorem prod_degree_le {ι : Type*} (w : σ → ℕ) (T : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ T, f i).weightedTotalDegree w ≤ ∑ i ∈ T, (f i).weightedTotalDegree w := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    rw [← MvPolynomial.C_1, weightedTotalDegree_C]
  | @insert i T hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (weightedTotalDegree_mul_le w _ _).trans (Nat.add_le_add_left ih _)

private theorem unit_degree_le (w : σ → ℕ) (u : ℤˣ) (p : MvPolynomial σ R) :
    (u • p).weightedTotalDegree w ≤ p.weightedTotalDegree w := by
  rw [← mem_restrictWeightedDegree_iff_weightedTotalDegree_le, Units.smul_def]
  apply (restrictWeightedDegree (R := R) w (p.weightedTotalDegree w)).toAddSubgroup.zsmul_mem
  exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr le_rfl

/-- A weighted-coordinate bound for a padded Sylvester resultant. Only actual
nonzero coefficient slots must satisfy their weighted budget. -/
theorem sharp_degree_le (w : σ → ℕ) (F G : Polynomial (MvPolynomial σ R))
    (m n d A B : ℕ) (hF : ∀ j, F.coeff j ≠ 0 → (F.coeff j).weightedTotalDegree w + d * j ≤ A)
    (hG : ∀ j, G.coeff j ≠ 0 → (G.coeff j).weightedTotalDegree w + d * j ≤ B) :
    (Polynomial.resultant F G m n).weightedTotalDegree w ≤ n * A + m * B - m * n * d := by
  classical
  let M := Polynomial.sylvester F G m n
  let budget : Fin (m + n) → ℕ := Fin.addCases
    (fun j : Fin m => B + d * j) (fun j : Fin n => A + d * j)
  have hentry (σ : Equiv.Perm (Fin (m + n))) (i : Fin (m + n)) (hne : M (σ i) i ≠ 0) :
      (M (σ i) i).weightedTotalDegree w + d * (σ i:ℕ) ≤ budget i := by
    cases i using Fin.addCases with
    | left j =>
      have hM : M (σ (.castAdd n j)) (.castAdd n j) =
          if (σ (.castAdd n j):ℕ) ∈ Set.Icc (j:ℕ) ((j:ℕ) + n) then
            G.coeff ((σ (.castAdd n j):ℕ) - j) else 0 := by simp [M,Polynomial.sylvester]
      rw [hM] at hne ⊢
      split_ifs at hne ⊢ with h
      · have hh := hG _ hne
        have he := Nat.sub_add_cancel h.1
        have hd := congrArg (d*·) he
        rw [Nat.mul_add] at hd
        simp only [budget,Fin.addCases_left]
        omega
      · contradiction
    | right j =>
      have hM : M (σ (.natAdd m j)) (.natAdd m j) =
          if (σ (.natAdd m j):ℕ) ∈ Set.Icc (j:ℕ) ((j:ℕ) + m) then
            F.coeff ((σ (.natAdd m j):ℕ) - j) else 0 := by simp [M,Polynomial.sylvester]
      rw [hM] at hne ⊢
      split_ifs at hne ⊢ with h
      · have hh := hF _ hne
        have he := Nat.sub_add_cancel h.1
        have hd := congrArg (d*·) he
        rw [Nat.mul_add] at hd
        simp only [budget,Fin.addCases_right]
        omega
      · contradiction
  let S := (∑ j : Fin m, (j:ℕ))+∑ j : Fin n, (j:ℕ)
  have hbudget : ∑ i, budget i = m * B + n * A + d * S := by
    simp only [budget,S,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,← Finset.mul_sum]
    ring
  have hrow : ∑ i : Fin (m + n), (i:ℕ) = m * n + S := by
    simp only [S,Fin.sum_univ_add,Fin.val_castAdd,Fin.val_natAdd,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    ring
  change M.det.weightedTotalDegree w ≤ _
  rw [Matrix.det_apply]
  apply sum_degree_le
  intro σ _
  apply (unit_degree_le w _ _).trans
  by_cases hz : ∃ i, M (σ i) i = 0
  · obtain ⟨i, hi⟩ := hz
    have hprod : ∏ i, M (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hprod]
    simp only [weightedTotalDegree, MvPolynomial.support_zero, Finset.sup_empty]
    exact Nat.zero_le _
  · push Not at hz
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hentry σ i (hz i))
    have hσ := Equiv.sum_comp σ (fun i : Fin (m + n) => (i:ℕ))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hσ, hrow, Nat.mul_add, hbudget] at hs
    apply (prod_degree_le w _ _).trans
    have hcomm : d * (m * n) = m * n * d := Nat.mul_comm _ _
    omega


/-- A coefficient-weight bound for the derivative resultant. -/
theorem derivative_degree_le (w : σ → ℕ) (P : Polynomial (MvPolynomial σ R))
    (m A : ℕ) (hP : ∀ j, (P.coeff j).weightedTotalDegree w ≤ A) :
    (Polynomial.resultant P P.derivative m (m - 1)).weightedTotalDegree w ≤
      (2 * m - 1) * A := by
  have h := degree_le w P P.derivative m (m - 1) A A hP (derivative_coeff_le w P A hP)
  have he : (m - 1) * A + m * A = (2 * m - 1) * A := by
    rw [← Nat.add_mul]
    congr 1
    omega
  exact he ▸ h

#print axioms sharp_degree_le
#print axioms degree_le
#print axioms derivative_coeff_le
#print axioms derivative_degree_le
end ProximityGap.WeightedJetResultant
