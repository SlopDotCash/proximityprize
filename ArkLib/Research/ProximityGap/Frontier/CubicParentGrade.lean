/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaylorParentGrade
import ArkLib.Research.ProximityGap.Frontier.CubicTaylorParent

/-! # Actual local matrices inherit mixed cubic-parent ranks -/
set_option autoImplicit false
namespace ProximityGap.CubicParentGrade
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset Module
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts PositiveJetRank
open QuadraticParentFinite TaylorParentSupport TaylorParentBlocks
open private rowSet rowEncoding active jet total deriv response deriv_eq
  col0 col1 col2 source_ext err first second from
  ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks
open private derivative from ArkLib.Research.ProximityGap.Frontier.PositiveJetRank
open private target_weight from ArkLib.Research.ProximityGap.Frontier.TaylorBlockNormalization
noncomputable section

/-- Choose a rectangular cover or a common parent independently in each block. -/
def blockCost (m W e : ℕ) (f : ℕ → ℕ) (t z : ℕ) (cut : ℕ × ℕ)
    (parent : Option (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  let P := PositiveJetSlots.positiveSet e f
  let cover := PositiveJetCoverRank.highCount t (W - (z + t)) (W + m - (z + t)) cut.1 cut.2 +
    count (P.filter fun q => q.1 < cut.1 ∨ q.2 < cut.2) t (W - z) (W + 1)
  match parent with
  | none => cover
  | some (h,i,j,k) => min cover (count P t (W - z) (W + 1) +
      countBelow (t - i - 2 * j - 3 * k - h) (W + m - (z + t) - (i + 2 * j + 2 * k + h))
        - (CubicTaylorParent.residuals e f t (W - z) W h i j k).card)

/-- Sum of independent displacement bounds in one total-jet grade. -/
def gradeBudget (m W e : ℕ) (f : ℕ → ℕ) (t : ℕ) (cut : ℕ → ℕ × ℕ)
    (parent : ℕ → Option (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  ∑ z ∈ range (W + m), blockCost m W e f t z (cut z) (parent z)

/-- Field-uniform rank theorem on the full local constraint matrix. -/
theorem rank_grade {F : Type} [Field F] {I J : Type} [Finite I] [Fintype J]
    {D W m t e : ℕ} {L : ℝ} (f : ℕ → ℕ) (hD : 0 < D)
    (rows : I ↪ LowContactIndex 2 m)
    (ht : ∀ i, (rows i).val.weight (localJetDegreeWeight 2) = t)
    (cols : J → ↥(exponents D W L (PositiveJetSlots.positiveSet e f) hD))
    (x y : F) (cut : ℕ → ℕ × ℕ) (parent : ℕ → Option (ℕ × ℕ × ℕ × ℕ)) :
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
    have hn := TaylorParentGrade.rank_normalized (F := F) (L := L) P hD
      (fun i : R z => rows i.val) (fun i => i.property)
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
      exact CubicTaylorParent.rank_parent e f t (W - z.val) W (W - (z.val + t))
        (W + m - (z.val + t)) ij.1 ij.2.1 ij.2.2.1 ij.2.2.2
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

#print axioms rank_grade
end
end ProximityGap.CubicParentGrade
