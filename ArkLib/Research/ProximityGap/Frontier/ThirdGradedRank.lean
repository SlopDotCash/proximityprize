/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedColumnRank
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderOriginBlocks

/-! # Third-order rank with separate scalar-height grades

The translation comparison and the three-derivative block injections remain
valid after restricting to one row grade and any set of columns. This supplies
actual local-matrix ranks, over every field, for graded MCA interpolation.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdGradedRank
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks
open GradedColumnRank (rank_le_origin_rows)
open private encoded_cover rowSet columnSet rowEncoding columnEncoding active
  jet total deriv response deriv_eq err first second third
  from ArkLib.Research.ProximityGap.Frontier.ThirdOrderOriginBlocks
noncomputable section

/-- Rank budget at one site and one total-jet grade. -/
def gradeBudget (m W t : ℕ) : ℕ :=
  ∑ z ∈ range (W + m),
    min (countBelow3 t (W + m - (z + t)) - countBelow3 t (W - (z + t)))
      (countBelow3 t (W + 1) - countBelow3 t (W - z))

/-- The block's concrete row label is the intrinsic jet grade. -/
theorem grade_eq (u : LocalVariable 3 →₀ ℕ) :
    u.weight (localJetDegreeWeight 3) = jet u := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_three,
    localJetDegreeWeight, jet, err, first, second, third,
    localE, localY, localAux, Nat.add_assoc]

/-- Any injectively selected rows of grade `t` have the explicit block-rank bound,
including after translations and arbitrary column restriction. -/
theorem rank_grade {F : Type} [Field F] {I J : Type} [Finite I] [Fintype J]
    {D W m t : ℕ} {L : ℝ} (hD : 0 < D) (rows : I ↪ LowContactIndex 3 m)
    (ht : ∀ i, (rows i).val.weight (localJetDegreeWeight 3) = t)
    (cols : J → ↥(partitionSupportExponents D 3 W L hD)) (x y : F) :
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
  let ri (z : ℕ) : R z ↪ Slice3 t (W - (z + t)) (W + m - (z + t)) :=
    (⟨fun i => ⟨rows i.val, i.property⟩,
      fun _ _ h => Subtype.ext (rows.injective (congrArg Subtype.val h))⟩ :
        R z ↪ rowSet m W t z).trans (rowEncoding m W t z)
  have hh := encoded_cover M (range (W + m)) R C _ _ ri
    (fun z => columnEncoding hD t z) ?_
  · simpa only [gradeBudget, card_slice3] using hh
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
#print axioms rank_grade
end
end ProximityGap.ThirdGradedRank
