/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaylorParentBlocks

/-! # Actual local matrices inherit normalized quadratic-parent ranks -/
set_option autoImplicit false
namespace ProximityGap.TaylorParentGrade
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset Module
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts PositiveJetRank
open QuadraticParentFinite TaylorParentSupport TaylorParentBlocks
open private rowSet rowEncoding active jet total deriv response deriv_eq
  col0 col1 col2 source_ext err first second from
  ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks
open private derivative from ArkLib.Research.ProximityGap.Frontier.PositiveJetRank
open private target_weight from ArkLib.Research.ProximityGap.Frontier.TaylorBlockNormalization
noncomputable section

/-- A displacement restriction is controlled by its normalized coefficient block. -/
theorem rank_normalized {F : Type} [Field F] {I : Type} [Finite I]
    {D W m t z : ℕ} {L : ℝ} (P : Finset (ℕ × ℕ)) (hD : 0 < D)
    (rows : I → LowContactIndex 2 m) (hr : ∀ i, rows i ∈ rowSet m W t z) :
    ((matrix (W := W) (L := L) m P hD (0 : F) 0).submatrix rows id).rank ≤
      (block (F := F) P t (W - z) (W + 1) (W - (z + t)) (W + m - (z + t))).rank := by
  classical
  let N := block (F := F) P t (W - z) (W + 1) (W - (z + t)) (W + m - (z + t))
  let ri (i : I) := rowEncoding m W t z ⟨rows i,hr i⟩
  let B := N.submatrix ri id
  let M := (matrix (W := W) (L := L) m P hD (0 : F) 0).submatrix rows id
  suffices M.rank ≤ B.rank from this.trans (Matrix.rank_submatrix_le N ri id)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro v ⟨j,rfl⟩
  by_cases hc : total j.val = t ∧ j.val none + W = z + derivative j.val
  · let ex := exponent (j.val (some 0)) (j.val (some 1)) (j.val (some 2))
    have hex : ex ∈ sources P t (W - z) (W + 1) := by
      have hj := mem_exponents.mp j.property
      have hw := hj.1.1
      rw [show fullDerivativeJetWeight j.val = derivative j.val from deriv_eq j.val] at hw
      rw [mem_sources]
      change j.val (some 0) + j.val (some 1) + j.val (some 2) = t ∧
        (j.val (some 1),j.val (some 2)) ∈ P ∧
        W - z ≤ j.val (some 1) + 2 * j.val (some 2) ∧ j.val (some 1) + 2 * j.val (some 2) < W + 1
      dsimp [total,col0,col1,col2,derivative] at hc
      change j.val (some 1) + 2 * j.val (some 2) ≤ W at hw
      exact ⟨hc.1,hj.2,by omega,by omega⟩
    have heq : M.col j = B.col ⟨ex,hex⟩ := by
      funext i
      have hr' := hr i
      have htarget : (rows i).val.weight (HigherJetBigrading.targetWeight 2) =
          j.val none + 2 * j.val (some 0) + j.val (some 1) := by
        rw [target_weight]
        have hg := hr'.1
        have hz := hr'.2
        rw [localContactOrder_eq] at hz
        dsimp [jet,err,first,second,response,total,col0,col1,col2,derivative] at hg hc hz
        change (rows i).val (localT 2) + 2 * (rows i).val (localE 2) + W = _ at hz
        omega
      have hcoef := TaylorBlockNormalization.source_coefficient (R := F)
        (j.val none) (j.val (some 0)) (j.val (some 1)) (j.val (some 2)) (rows i).val htarget
      have hjets : (SourceColumn.ofExponent j.val).higher =
          ![j.val (some 1),j.val (some 2)] := by
        ext k
        fin_cases k <;> rfl
      have herase : TaylorBlockNormalization.eraseExponent (rows i).val =
          exponent (t - (ri i).val.1 - (ri i).val.2) (ri i).val.1 (ri i).val.2 := by
        ext k
        have hg := hr'.1
        dsimp [jet,err,first,second] at hg
        fin_cases k <;> simp [TaylorBlockNormalization.eraseExponent, exponent,
          ri, rowEncoding, second, err]; omega
      change (unscaledLocalSubstitution 2 (0 : F) 0
        (SourceColumn.ofExponent j.val).polynomial).coeff (rows i).val = _
      rw [SourceColumn.polynomial_eq_sourceMonomial, hjets]
      change (unscaledLocalSubstitution 2 (0 : F) 0
        (sourceMonomial (j.val none) (j.val (some 0))
          ![j.val (some 1), j.val (some 2)])).coeff (rows i).val = _
      rw [hcoef, herase]
      change _ = (QuadraticTaylorParent.taylor (monomial ex (1 : F))).coeff _
      rw [monomial_powers]
      rfl
    rw [heq]
    exact Submodule.subset_span ⟨⟨ex,hex⟩,rfl⟩
  · have hz : M.col j = 0 := by
      funext i
      by_contra hn
      let jj : ↥(partitionSupportExponents D 2 W L hD) :=
        ⟨j.val,mem_partitionSupportExponents.mpr (mem_exponents.mp j.property).1⟩
      obtain ⟨hg,hz⟩ := active hD (rows i) jj hn
      have hr' := hr i
      apply hc
      change jet (rows i).val = total j.val at hg
      change localContactOrder 2 (rows i).val + derivative j.val =
        j.val none + total j.val + response (rows i).val at hz
      have htj := hg.symm.trans hr'.1
      rw [htj] at hz
      exact ⟨htj,by have := hr'.2; omega⟩
    rw [hz]
    exact Submodule.zero_mem _

/-- Choose a rectangular cover or a common parent independently in each block. -/
def blockCost (m W e : ℕ) (f : ℕ → ℕ) (t z : ℕ) (cut : ℕ × ℕ)
    (parent : Option (ℕ × ℕ)) : ℕ :=
  let P := PositiveJetSlots.positiveSet e f
  let cover := PositiveJetCoverRank.highCount t (W - (z + t)) (W + m - (z + t)) cut.1 cut.2 +
    count (P.filter fun q => q.1 < cut.1 ∨ q.2 < cut.2) t (W - z) (W + 1)
  match parent with
  | none => cover
  | some (i,j) => min cover (count P t (W - z) (W + 1) +
      countBelow (t - i - 2 * j) (W + m - (z + t) - (i + 2 * j)) -
        (residuals e f t (W - z) W i j).card)

/-- Sum of independent displacement bounds in one total-jet grade. -/
def gradeBudget (m W e : ℕ) (f : ℕ → ℕ) (t : ℕ) (cut : ℕ → ℕ × ℕ)
    (parent : ℕ → Option (ℕ × ℕ)) : ℕ :=
  ∑ z ∈ range (W + m), blockCost m W e f t z (cut z) (parent z)

/-- Field-uniform rank theorem on the full local constraint matrix. -/
theorem rank_grade {F : Type} [Field F] {I J : Type} [Finite I] [Fintype J]
    {D W m t e : ℕ} {L : ℝ} (f : ℕ → ℕ) (hD : 0 < D)
    (rows : I ↪ LowContactIndex 2 m)
    (ht : ∀ i, (rows i).val.weight (localJetDegreeWeight 2) = t)
    (cols : J → ↥(exponents D W L (PositiveJetSlots.positiveSet e f) hD))
    (x y : F) (cut : ℕ → ℕ × ℕ) (parent : ℕ → Option (ℕ × ℕ)) :
    ((matrix (W := W) (L := L) m
      (PositiveJetSlots.positiveSet e f) hD x y).submatrix rows cols).rank ≤
      gradeBudget m W e f t cut parent := by
  classical
  let _ := Fintype.ofFinite I
  let P := PositiveJetSlots.positiveSet e f
  have hcol := Matrix.rank_submatrix_le
    ((matrix (W := W) (L := L) m P hD x y).submatrix rows id) id cols
  apply hcol.trans ((rank_le_origin_rows P hD rows x y).trans ?_)
  let M := (matrix (W := W) (L := L) m P hD (0 : F) 0).submatrix rows id
  let R (z : Fin (W + m)) := {i : I | rows i ∈ rowSet m W t z.val}
  have hh := TaylorRankAssembly.rank_le_sum_rows M R ?_
  · apply hh.trans
    rw [gradeBudget, ← Fin.sum_univ_eq_sum_range]
    apply sum_le_sum
    intro z _
    have hn := rank_normalized (F := F) (L := L) P hD (fun i : R z => rows i.val)
      (fun i => i.property)
    change _ ≤ (block (F := F) P t (W - z.val) (W + 1) (W - (z.val + t))
      (W + m - (z.val + t))).rank at hn
    apply hn.trans
    have hc := rank_cover (F := F) P t (W - z.val) (W + 1) (W - (z.val + t))
      (W + m - (z.val + t)) (cut z.val).1 (cut z.val).2
    unfold blockCost
    cases hp : parent z.val with
    | none => exact hc
    | some ij =>
      apply le_min hc
      exact rank_parent e f t (W - z.val) W (W - (z.val + t)) (W + m - (z.val + t)) ij.1 ij.2
  · intro i j hn
    let jj : ↥(partitionSupportExponents D 2 W L hD) :=
      ⟨j.val,mem_partitionSupportExponents.mpr (mem_exponents.mp j.property).1⟩
    obtain ⟨hj,hz⟩ := active hD (rows i) jj hn
    have hg : jet (rows i).val = t := by rw [← GradedColumnRank.grade_eq]; exact ht i
    have htj : total j.val = t := hj.symm.trans hg
    have hw := (mem_exponents.mp j.property).1.1
    rw [show fullDerivativeJetWeight j.val = derivative j.val from deriv_eq j.val] at hw
    change derivative j.val ≤ W at hw
    change localContactOrder 2 (rows i).val + derivative j.val =
      j.val none + total j.val + response (rows i).val at hz
    have hm := (rows i).property
    let z := j.val none + W - derivative j.val
    have hzr : rows i ∈ rowSet m W t z := ⟨hg, by dsimp [z,jj] at *; omega⟩
    exact ⟨⟨z,by dsimp [z,jj] at *; omega⟩,hzr⟩

#print axioms rank_normalized
#print axioms rank_grade
end
end ProximityGap.TaylorParentGrade
