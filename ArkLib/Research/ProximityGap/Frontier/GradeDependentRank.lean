/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicParentGrade

/-! # Grade-dependent positive-jet supports

A row of grade `t` annihilates every source column of total degree below `t`.
Consequently its rank bound need only contain positive pairs of the remaining
columns. The containing support can shrink with `t`; it need not equal the
union of all source pairs. This applies at arbitrary centers and values.
-/
set_option autoImplicit false
namespace ProximityGap.GradeDependentRank
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate PositiveJetRank
noncomputable section

/-- Zero columns and copies of columns of another matrix cannot increase rank. -/
theorem rank_le_of_columns {F I J K : Type*} [Field F] [Finite I]
    [Fintype J] [Fintype K] (A : Matrix I J F) (B : Matrix I K F)
    (h : ∀ j, A.col j = 0 ∨ ∃ k, A.col j = B.col k) : A.rank ≤ B.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro v ⟨j, rfl⟩
  rcases h j with hz | ⟨k, hk⟩
  · rw [hz]; exact Submodule.zero_mem _
  · rw [hk]; exact Submodule.subset_span ⟨k, rfl⟩

/-- Only columns with total jet degree at least `t` need lie in the support
used to bound rows of grade `t`. No support condition is imposed on lower columns. -/
theorem rank_grade {F I J : Type} [Field F] [Finite I] [Fintype J]
    {D W m t e : ℕ} {L : ℝ} (f : ℕ → ℕ) (hD : 0 < D)
    (rows : I ↪ LowContactIndex 2 m)
    (ht : ∀ i, (rows i).val.weight (localJetDegreeWeight 2) = t)
    (cols : J → ↥(partitionSupportExponents D 2 W L hD))
    (hsupport : ∀ j, t ≤ totalJetDegree (cols j).val →
      positive (cols j).val ∈ PositiveJetSlots.positiveSet e f)
    (x y : F) (cut : ℕ → ℕ × ℕ) (parent : ℕ → Option (ℕ × ℕ × ℕ × ℕ)) :
    ((pointMatrix (W := W) (L := L) m hD x y).submatrix rows cols).rank ≤
      CubicParentGrade.gradeBudget m W e f t cut parent := by
  classical
  let B := (matrix (W := W) (L := L) m (PositiveJetSlots.positiveSet e f) hD x y).submatrix rows id
  apply (rank_le_of_columns _ B ?_).trans
    (CubicParentGrade.rank_grade f hD rows ht id x y cut parent)
  intro j
  by_cases hj : t ≤ totalJetDegree (cols j).val
  · right
    refine ⟨⟨(cols j).val, mem_exponents.mpr
      ⟨mem_partitionSupportExponents.mp (cols j).property, hsupport j hj⟩⟩, rfl⟩
  · left
    ext i
    change (unscaledLocalSubstitution 2 x y
      (SourceColumn.ofExponent (cols j).val).polynomial).coeff (rows i).val = 0
    apply SourceColumn.coeff_unscaledLocalSubstitution_eq_zero_of_lt
    rw [← SourceColumn.totalJetDegree_exponent, SourceColumn.exponent_ofExponent, ht]
    omega

#print axioms rank_le_of_columns
#print axioms rank_grade
end
end ProximityGap.GradeDependentRank
