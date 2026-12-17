/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX - License - Identifier: MIT OR Apache - 2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TruncatedColumnMca
/-! # Origin-rank control on each total-jet grade
Row restrictions commute with the origin comparison. Keeping that comparison
separate for every grade permits rank - sized row selection with its scalar
height discount retained. The block encodings come from SecondOrderOriginBlocks.
-/
set_option autoImplicit false
namespace ProximityGap.GradedColumnRank
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private translate_mem from ArkLib.Research.ProximityGap.Frontier.PartitionOriginCertificate
open private encoded_cover rowSet columnSet rowEncoding columnEncoding active
  jet total deriv response deriv_eq err first second
  from ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks
noncomputable section
/-- Explicit rank bound for the rows of one total-jet grade. -/
def gradeBudget (m W t : ℕ) : ℕ :=
  ∑ z ∈ range (W + m),
    min (countBelow t (W + m - (z + t)) - countBelow t (W - (z + t)))
      (countBelow t (W + 1) - countBelow t (W - z))
/-- The concrete row grade agrees with the library's jet weight. -/
theorem grade_eq (u : LocalVariable 2 →₀ ℕ) :
    u.weight (localJetDegreeWeight 2) = jet u := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_two,
    localJetDegreeWeight, jet, err, first, second,
    localE, localY, localAux, Nat.add_assoc]
private def restrictedMap {F : Type} [Field F] {I : Type} {D d W m : ℕ} {L : ℝ}
    (hD : 0 < D) (rows : I → LowContactIndex d m) (x y : F) :
    partitionSupportSpace F D d W L hD →ₗ[F] (I → F) :=
  (LinearMap.funLeft F F rows).comp ((localConstraintCoordinatesAt m x y).domRestrict _)
private theorem restricted_rank {F : Type} [Field F] {I : Type} [Finite I]
    {D d W m : ℕ} {L : ℝ} (hD : 0 < D) (rows : I → LowContactIndex d m) (x y : F) :
    ((pointMatrix (d := d) (W := W) (L := L) m hD x y).submatrix rows id).rank =
      Module.finrank F (LinearMap.range (restrictedMap (W := W) (L := L) hD rows x y)) := by
  let _ := Fintype.ofFinite I
  let S := partitionSupportExponents D d W L hD
  let b := basisRestrictSupport (R := F) (S : Set (JetVariable d →₀ ℕ))
  have he : (pointMatrix (d := d) (W := W) (L := L) m hD x y).submatrix rows id =
      Matrix.of fun i j => restrictedMap (W := W) (L := L) hD rows x y (b j) i := by
    ext i j
    change localConstraintCoordinatesAt m x y
      ((SourceColumn.ofExponent j.val).polynomial) (rows i) =
      localConstraintCoordinatesAt m x y (b j).val (rows i)
    simp only [SourceColumn.polynomial, SourceColumn.exponent_ofExponent]
    rw [show (b j : DifferentialPolynomial F d) = monomial j.val 1 from
      coe_basisRestrictSupport_apply _ j]
  rw [he]
  exact Matrix.rank_of_basis _ _
/-- The origin comparison remains valid after any fixed row restriction. -/
theorem rank_le_origin_rows {F : Type} [Field F] {I : Type} [Finite I]
    {D d W m : ℕ} {L : ℝ} (hD : 0 < D) (rows : I → LowContactIndex d m) (x y : F) :
    ((pointMatrix (d := d) (W := W) (L := L) m hD x y).submatrix rows id).rank ≤
      ((pointMatrix (d := d) (W := W) (L := L) m hD (0:F) 0).submatrix rows id).rank := by
  let _ := Fintype.ofFinite I
  rw [restricted_rank, restricted_rank]
  let S := partitionSupportExponents D d W L hD
  let b := basisRestrictSupport (R := F) (S : Set (JetVariable d →₀ ℕ))
  let _ : Module.Finite F (partitionSupportSpace F D d W L hD) := Module.Finite.of_basis b
  apply Submodule.finrank_mono
  rintro w ⟨Q, rfl⟩
  refine ⟨⟨globalPointTranslation x y Q.val, translate_mem hD x y Q.property⟩, ?_⟩
  ext i
  simp only [restrictedMap, LinearMap.comp_apply, LinearMap.funLeft_apply,
    localConstraintCoordinatesAt, LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, unscaledLocalSubstitution_comp_globalPointTranslation,
    add_zero, add_zero]
/-- Any injectively selected rows of grade `t` have the explicit block-rank bound,
including after translations and arbitrary column restriction. -/
theorem rank_grade {F : Type} [Field F] {I J : Type} [Finite I] [Fintype J]
    {D W m t : ℕ} {L : ℝ} (hD : 0 < D) (rows : I ↪ LowContactIndex 2 m)
    (ht : ∀ i, (rows i).val.weight (localJetDegreeWeight 2) = t)
    (cols : J → ↥(partitionSupportExponents D 2 W L hD)) (x y : F) :
    ((pointMatrix (W := W) (L := L) m hD x y).submatrix rows cols).rank ≤
      gradeBudget m W t := by
  let _ := Fintype.ofFinite I
  classical
  have horigin := rank_le_origin_rows (W := W) (L := L) hD rows x y
  have hcol := Matrix.rank_submatrix_le
    ((pointMatrix (W := W) (L := L) m hD x y).submatrix rows id) id cols
  apply hcol.trans (horigin.trans ?_)
  let M := (pointMatrix (W := W) (L := L) m hD (0:F) 0).submatrix rows id
  let R := fun z => {i : I | rows i ∈ rowSet m W t z}
  let C := fun z => columnSet (W := W) (L := L) hD t z
  let ri (z : ℕ) : R z ↪ Slice t (W - (z + t)) (W + m - (z + t)) :=
    (⟨fun i => ⟨rows i.val, i.property⟩,
      fun _ _ h => Subtype.ext (rows.injective (congrArg Subtype.val h))⟩ :
        R z ↪ rowSet m W t z).trans (rowEncoding m W t z)
  have hh := encoded_cover M (range (W + m)) R C _ _ ri
    (fun z => columnEncoding hD t z) ?_
  · simpa only [gradeBudget, card_slice] using hh
  · intro i j hn
    obtain ⟨hjet, hshift⟩ := active hD (rows i) j hn
    have hgrade : jet (rows i).val = t := by rw [← grade_eq]; exact ht i
    have htotal : total j.val = t := hjet.symm.trans hgrade
    let z := j.val none + W - deriv j.val
    have hw := (mem_partitionSupportExponents.mp j.property).1
    rw [deriv_eq] at hw
    have hc := (rows i).property
    refine ⟨z, mem_range.mpr ?_, ?_, ?_⟩
    · dsimp [z]; omega
    · exact ⟨hgrade, by dsimp [z]; omega⟩
    · exact ⟨htotal, by dsimp [z]; omega⟩
#print axioms grade_eq
#print axioms rank_le_origin_rows
#print axioms rank_grade
end
end ProximityGap.GradedColumnRank
