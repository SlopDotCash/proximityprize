/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularGrade
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank
import ArkLib.Research.ProximityGap.Frontier.ThirdGradedRank

/-! # Graded scalar row ranks using triangular contact cancellation

This is a rank bound on the actual local-constraint matrix. Translations and
arbitrary column restrictions are allowed. All fields are covered.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdTriangularRank
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate TriangularContact TriangularThree ThirdTriangularGrade
open private chart readout kills read_norm chart_eval total_extract weight_extract
  from ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank
open private active jet total total_eq
  from ArkLib.Research.ProximityGap.Frontier.ThirdOrderOriginBlocks
noncomputable section

/-- The rank of each jet grade, after any source-column restriction. -/
theorem rank_grade {F : Type} [Field F] {I J : Type} [Finite I] [Fintype J]
    {D W m t : ℕ} {L : ℝ} (hD : 0 < D) (rows : I ↪ LowContactIndex 3 m)
    (ht : ∀ i, (rows i).val.weight (localJetDegreeWeight 3) = t)
    (cols : J → ↥(partitionSupportExponents D 3 W L hD)) (x y : F) :
    ((pointMatrix (W := W) (L := L) m hD x y).submatrix rows cols).rank ≤
      rankCount m W t := by
  let _ := Fintype.ofFinite I
  classical
  have horigin := GradedColumnRank.rank_le_origin_rows (W := W) (L := L) hD rows x y
  have hcol := Matrix.rank_submatrix_le
    ((pointMatrix (W := W) (L := L) m hD x y).submatrix rows id) id cols
  apply hcol.trans (horigin.trans ?_)
  let f : LocalPolynomial F 3 →+ (I → F) :=
    (LinearMap.funLeft F F rows).toAddMonoidHom.comp (readout m)
  let S := Submodule.span F (gradeOutput (caps W t) t chart f)
  have kill (P : LocalPolynomial F 3) (h : chart.T^m ∣ P) : f P = 0 := by
    change (fun i => readout m P (rows i)) = 0
    rw [kills m P h]
    rfl
  rw [Matrix.rank_eq_finrank_span_cols]
  apply le_trans _ ((rank_le_grade (F := F) (caps W t) m t chart f kill).trans
    (budget_le_count m W t))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨c,rfl⟩
  by_cases hc : totalJetDegree c.val = t
  · have hw := (mem_partitionSupportExponents.mp c.property).1
    rw [total_extract] at hc
    rw [weight_extract] at hw
    have fit : Fits (caps W t) (extract c.val) :=
      ⟨hc.le,hw,le_rfl,(Nat.le_add_left _ _).trans hc.le⟩
    have he : (fun i => pointMatrix m hD (0:F) 0 (rows i) c) =
        f (chart.T^(c.val none) * col chart (extract c.val)) := by
      rw [← chart_eval]
      change _ = fun i => readout m _ (rows i)
      rw [read_norm]
      simp only [pointMatrix, Matrix.of_apply, SourceColumn.polynomial,
        SourceColumn.exponent_ofExponent]
    change (fun i => pointMatrix m hD (0:F) 0 (rows i) c) ∈ S
    rw [he]
    exact Submodule.subset_span ⟨extract c.val,fit,hc,c.val none,rfl⟩
  · have hz : (fun i => pointMatrix m hD (0:F) 0 (rows i) c) = 0 := by
      funext i
      by_contra hn
      obtain ⟨hj,_⟩ := active hD (rows i) c hn
      apply hc
      have hh := ht i
      rw [ThirdGradedRank.grade_eq] at hh
      exact (total_eq c.val).trans (hj.symm.trans hh)
    change (fun i => pointMatrix m hD (0:F) 0 (rows i) c) ∈ S
    rw [hz]
    exact S.zero_mem
#print axioms rank_grade
end
end ProximityGap.ThirdTriangularRank
