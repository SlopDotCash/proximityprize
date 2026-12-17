/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedColumnRank

/-! # Origin ranks with an arbitrary finite support in the positive jets

Translation fixes both positive jets. Their joint grading therefore preserves
any prescribed set of exponent pairs, even one which is not an order ideal.
-/
set_option autoImplicit false
namespace ProximityGap.PositiveJetRank
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private translate_mem from ArkLib.Research.ProximityGap.Frontier.PartitionOriginCertificate
open private encoded_cover rowSet rowEncoding active jet total deriv response deriv_eq
  col0 col1 col2 source_ext from ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks
noncomputable section

/-- Positive-jet exponent pair. -/
def positive (u : JetVariable 2 →₀ ℕ) : ℕ × ℕ := (u (some 1), u (some 2))

private def derivative (u : JetVariable 2 →₀ ℕ) : ℕ := u (some 1)+2*u (some 2)

private def weight (v : JetVariable 2) : ℕ × ℕ :=
  (if v = some 1 then 1 else 0, if v = some 2 then 1 else 0)

private theorem weight_eq (u : JetVariable 2 →₀ ℕ) : u.weight weight = positive u := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_succ, weight, positive]

private theorem translated_monomial {R : Type} [CommRing R] (x y : R)
    (u : JetVariable 2 →₀ ℕ) (r : R) :
    (globalPointTranslation x y (monomial u r)).IsWeightedHomogeneous weight (positive u) := by
  apply (isWeightedHomogeneous_monomial weight u r (weight_eq u)).bind₁
  intro v
  rcases v with _ | j
  · change (MvPolynomial.C x + X none).IsWeightedHomogeneous weight 0
    exact (isWeightedHomogeneous_C weight x).add
      (isWeightedHomogeneous_X R weight none)
  · refine Fin.cases ?_ (fun a => ?_) j
    · change (MvPolynomial.C y + X (some (0 : Fin 3))).IsWeightedHomogeneous weight 0
      exact (isWeightedHomogeneous_C weight y).add
        (isWeightedHomogeneous_X R weight (some 0))
    · exact isWeightedHomogeneous_X R weight (some a.succ)

/-- Translation preserves any allowed positive-jet support. -/
theorem translate_positive {R : Type} [CommRing R] (x y : R) (P : Finset (ℕ × ℕ))
    {Q : DifferentialPolynomial R 2} (hQ : ∀ u ∈ Q.support, positive u ∈ P) :
    ∀ u ∈ (globalPointTranslation x y Q).support, positive u ∈ P := by
  intro u hu
  rw [Q.as_sum, map_sum] at hu
  obtain ⟨v,hv,huv⟩ := mem_biUnion.mp (MvPolynomial.support_sum hu)
  have he := translated_monomial x y v (Q.coeff v) (mem_support_iff.mp huv)
  rw [weight_eq] at he
  exact he ▸ hQ v hv

/-- A containing partition support restricted by the two positive exponents. -/
def exponents (D W : ℕ) (L : ℝ) (P : Finset (ℕ × ℕ)) (hD : 0 < D) :=
  (partitionSupportExponents D 2 W L hD).filter fun u => positive u ∈ P

@[simp] theorem mem_exponents {D W : ℕ} {L : ℝ} {P : Finset (ℕ × ℕ)} {hD : 0 < D}
    {u : JetVariable 2 →₀ ℕ} :
    u ∈ exponents D W L P hD ↔ PartitionSupportEligible D 2 W L u ∧ positive u ∈ P := by
  simp [exponents]

private def space (F : Type) [Field F] (D W : ℕ) (L : ℝ) (P : Finset (ℕ × ℕ)) (hD : 0 < D) :=
  MvPolynomial.restrictSupport F (↑(exponents D W L P hD) : Set (JetVariable 2 →₀ ℕ))

private theorem translate_space {F : Type} [Field F] {D W : ℕ} {L : ℝ}
    {P : Finset (ℕ × ℕ)} (hD : 0 < D) (x y : F) {Q : DifferentialPolynomial F 2}
    (hQ : Q ∈ space F D W L P hD) : globalPointTranslation x y Q ∈ space F D W L P hD := by
  have hs : ∀ u ∈ Q.support, PartitionSupportEligible D 2 W L u ∧ positive u ∈ P := by
    simpa only [space, mem_restrictSupport_iff, Set.subset_def, mem_coe, mem_exponents] using hQ
  have hp := translate_mem hD x y (mem_partitionSupportSpace_iff.mpr fun u hu => (hs u hu).1)
  have hpos := translate_positive x y P (fun u hu => (hs u hu).2)
  simpa only [space, mem_restrictSupport_iff, Set.subset_def, mem_coe, mem_exponents] using
    (show ∀ u ∈ (globalPointTranslation x y Q).support,
      PartitionSupportEligible D 2 W L u ∧ positive u ∈ P from
      fun u hu => ⟨mem_partitionSupportSpace_iff.mp hp u hu, hpos u hu⟩)

/-- Matrix on the restricted support. -/
def matrix {F : Type} [Field F] {D W : ℕ} {L : ℝ} (m : ℕ) (P : Finset (ℕ × ℕ))
    (hD : 0 < D) (x y : F) : Matrix (LowContactIndex 2 m) ↥(exponents D W L P hD) F :=
  Matrix.of fun i j =>
    localConstraintCoordinatesAt m x y ((SourceColumn.ofExponent j.val).polynomial) i

private def restrictedMap {F : Type} [Field F] {I : Type} {D W m : ℕ} {L : ℝ}
    (P : Finset (ℕ × ℕ)) (hD : 0 < D) (rows : I → LowContactIndex 2 m) (x y : F) :
    space F D W L P hD →ₗ[F] (I → F) :=
  (LinearMap.funLeft F F rows).comp ((localConstraintCoordinatesAt m x y).domRestrict _)

private theorem restricted_rank {F : Type} [Field F] {I : Type} [Finite I]
    {D W m : ℕ} {L : ℝ} (P : Finset (ℕ × ℕ)) (hD : 0 < D)
    (rows : I → LowContactIndex 2 m) (x y : F) :
    ((matrix (W := W) (L := L) m P hD x y).submatrix rows id).rank =
      Module.finrank F (LinearMap.range (restrictedMap (W := W) (L := L) P hD rows x y)) := by
  let _ := Fintype.ofFinite I
  let S := exponents D W L P hD
  let b := basisRestrictSupport (R := F) (S : Set (JetVariable 2 →₀ ℕ))
  have he : (matrix (W := W) (L := L) m P hD x y).submatrix rows id =
      Matrix.of fun i j => restrictedMap (W := W) (L := L) P hD rows x y (b j) i := by
    ext i j
    change localConstraintCoordinatesAt m x y (SourceColumn.ofExponent j.val).polynomial
      (rows i) =
      localConstraintCoordinatesAt m x y (b j).val (rows i)
    simp only [SourceColumn.polynomial, SourceColumn.exponent_ofExponent]
    rw [show (b j : DifferentialPolynomial F 2) = monomial j.val 1 from
      coe_basisRestrictSupport_apply _ j]
  rw [he]
  exact Matrix.rank_of_basis _ _

/-- Row-restricted origin comparison for an arbitrary positive-jet support. -/
theorem rank_le_origin_rows {F : Type} [Field F] {I : Type} [Finite I]
    {D W m : ℕ} {L : ℝ} (P : Finset (ℕ × ℕ)) (hD : 0 < D)
    (rows : I → LowContactIndex 2 m) (x y : F) :
    ((matrix (W := W) (L := L) m P hD x y).submatrix rows id).rank ≤
      ((matrix (W := W) (L := L) m P hD (0:F) 0).submatrix rows id).rank := by
  rw [restricted_rank, restricted_rank]
  let _ := Fintype.ofFinite I
  let b := basisRestrictSupport (R := F) (↑(exponents D W L P hD) : Set (JetVariable 2 →₀ ℕ))
  let _ : Module.Finite F (space F D W L P hD) := Module.Finite.of_basis b
  apply Submodule.finrank_mono
  rintro w ⟨Q, rfl⟩
  refine ⟨⟨globalPointTranslation x y Q.val, translate_space hD x y Q.property⟩, ?_⟩
  ext i
  simp only [restrictedMap, LinearMap.comp_apply, LinearMap.funLeft_apply,
    localConstraintCoordinatesAt, LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, unscaledLocalSubstitution_comp_globalPointTranslation,
    add_zero, add_zero]

/-- Exact number of allowed columns in one origin block. -/
def count (P : Finset (ℕ × ℕ)) (t lo hi : ℕ) :=
  (P.filter fun q => q.1+q.2 ≤ t ∧ lo ≤ q.1+2*q.2 ∧ q.1+2*q.2 < hi).card

/-- Rank budget for one total-jet grade on the selected positive support. -/
def gradeBudget (m W : ℕ) (P : Finset (ℕ × ℕ)) (t : ℕ) : ℕ :=
  ∑ z ∈ range (W+m), min
    (countBelow t (W+m-(z+t))-countBelow t (W-(z+t))) (count P t (W-z) (W+1))

/-- Selected rows and columns obey the shape-sensitive grade rank bound. -/
theorem rank_grade {F : Type} [Field F] {I J : Type} [Finite I] [Fintype J]
    {D W m t : ℕ} {L : ℝ} (P : Finset (ℕ × ℕ)) (hD : 0 < D)
    (rows : I ↪ LowContactIndex 2 m)
    (ht : ∀ i, (rows i).val.weight (localJetDegreeWeight 2) = t)
    (cols : J → ↥(exponents D W L P hD)) (x y : F) :
    ((matrix (W := W) (L := L) m P hD x y).submatrix rows cols).rank ≤ gradeBudget m W P t := by
  classical
  let _ := Fintype.ofFinite I
  have hcol := Matrix.rank_submatrix_le
    ((matrix (W := W) (L := L) m P hD x y).submatrix rows id) id cols
  apply hcol.trans ((rank_le_origin_rows P hD rows x y).trans ?_)
  let M := (matrix (W := W) (L := L) m P hD (0:F) 0).submatrix rows id
  let R := fun z => {i : I | rows i ∈ rowSet m W t z}
  let C := fun z => {j : ↥(exponents D W L P hD) |
    total j.val = t ∧ j.val none + W = z + derivative j.val}
  let ri (z : ℕ) : R z ↪ Slice t (W-(z+t)) (W+m-(z+t)) :=
    (⟨fun i => ⟨rows i.val,i.property⟩,
      fun _ _ h => Subtype.ext (rows.injective (congrArg Subtype.val h))⟩ :
      R z ↪ rowSet m W t z).trans (rowEncoding m W t z)
  let ci (z : ℕ) : C z ↪ ↥(P.filter fun q => q.1+q.2 ≤ t ∧ W-z ≤ q.1+2*q.2 ∧ q.1+2*q.2 < W+1) :=
    ⟨fun j => ⟨positive j.val.val, by
      have hj := mem_exponents.mp j.val.property
      have hh := j.property
      have hw := hj.1.1
      have heq := deriv_eq (j.val.val)
      rw [heq] at hw
      apply mem_filter.mpr
      refine ⟨hj.2, ?_⟩
      change j.val.val (some 1)+2*j.val.val (some 2) ≤ W at hw
      dsimp [C, positive, total, derivative, col0, col1, col2] at hh ⊢
      omega⟩, by
      intro a b h
      have hab := congrArg Subtype.val h
      have ha := a.property
      have hb := b.property
      apply Subtype.ext
      apply Subtype.ext
      apply source_ext
      all_goals dsimp [C,total,derivative,positive,col0,col1,col2] at ha hb hab ⊢
      all_goals have := congrArg Prod.fst hab; have := congrArg Prod.snd hab; omega⟩
  have hh := encoded_cover M (range (W+m)) R C _ _ ri ci ?_
  · simpa only [gradeBudget, card_slice, Fintype.card_coe, count] using hh
  · intro i j hn
    let jj : ↥(partitionSupportExponents D 2 W L hD) :=
      ⟨j.val, mem_partitionSupportExponents.mpr (mem_exponents.mp j.property).1⟩
    obtain ⟨hj, hz⟩ := active hD (rows i) jj hn
    have hg : jet (rows i).val = t := by rw [← GradedColumnRank.grade_eq]; exact ht i
    have htj : total j.val = t := hj.symm.trans hg
    have hw := (mem_exponents.mp j.property).1.1
    rw [deriv_eq j.val] at hw
    change derivative j.val ≤ W at hw
    change localContactOrder 2 (rows i).val + derivative j.val =
      j.val none + total j.val + response (rows i).val at hz
    have hc := (rows i).property
    let z := j.val none+W-derivative j.val
    refine ⟨z, mem_range.mpr ?_, ?_, ?_⟩
    · dsimp [z,jj] at *; omega
    · exact ⟨hg, by dsimp [z,jj] at *; omega⟩
    · exact ⟨htj, by dsimp [z]; omega⟩

#print axioms translate_positive
#print axioms rank_le_origin_rows
#print axioms rank_grade
end
end ProximityGap.PositiveJetRank
