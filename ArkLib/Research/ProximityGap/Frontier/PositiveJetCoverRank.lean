/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PositiveJetRank

/-! # Row/column covers respecting both positive Taylor exponents

The positive jets occur as monomial factors after local substitution. A
nonzero entry must dominate both positive exponents of its source. This
permits displacement-dependent rectangular vertex covers of each block.
-/
set_option autoImplicit false
namespace ProximityGap.PositiveJetCoverRank
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts PositiveJetRank
open private encoded_cover rowSet rowEncoding active jet total deriv response deriv_eq
  col0 col1 col2 source_ext err first second from
  ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks
open private derivative from ArkLib.Research.ProximityGap.Frontier.PositiveJetRank
noncomputable section

/-- A nonzero local coefficient retains every explicitly factored positive jet. -/
theorem positive_le {R : Type} [CommRing R] (x y : R)
    (c : SourceColumn 2) (i : LocalVariable 2 →₀ ℕ)
    (hn : (unscaledLocalSubstitution 2 x y c.polynomial).coeff i ≠ 0) :
    c.higher 0 ≤ i (localY 0) ∧ c.higher 1 ≤ i (localY 1) := by
  rw [SourceColumn.polynomial_eq_sourceMonomial, sourceMonomial, map_mul, map_mul,
    map_prod, Fin.prod_univ_two] at hn
  simp only [map_pow, unscaledLocalSubstitution_Y_succ] at hn
  have hp : ∀ (P : LocalPolynomial R 2) (v : LocalVariable 2) (b : ℕ),
      (P * X v ^ b).coeff i ≠ 0 → b ≤ i v := by
    intro P v b h
    rw [MvPolynomial.X_pow_eq_monomial, coeff_mul_monomial'] at h
    split_ifs at h with hle
    · exact (Finsupp.single_le_iff.mp hle)
    · exact False.elim (h rfl)
  let Q := (unscaledLocalSubstitution 2 x y (X none)) ^ c.x *
    (unscaledLocalSubstitution 2 x y (X (some 0))) ^ c.y₀
  change (Q * (X (localY 0) ^ c.higher 0 * X (localY 1) ^ c.higher 1)).coeff i ≠ 0 at hn
  constructor
  · apply hp (Q * X (localY 1) ^ c.higher 1) (localY 0) (c.higher 0)
    rw [mul_assoc, mul_comm (X (localY 1) ^ c.higher 1)]
    exact hn
  · apply hp (Q * X (localY 0) ^ c.higher 0) (localY 1) (c.higher 1)
    rw [mul_assoc]
    exact hn

/-- The rows retained above a rectangular threshold. -/
abbrev HighRows (t lo hi a b : ℕ) :=
  {q : Slice t lo hi // a ≤ t-q.val.1-q.val.2 ∧ b ≤ q.val.1}

/-- Closed count of rows above the two thresholds. -/
def highCount (t lo hi a b : ℕ) : ℕ :=
  if a + b ≤ t then countBelow (t-a-b) (hi-b)-countBelow (t-a-b) (lo-b) else 0

private def highEquiv (t lo hi a b : ℕ) (h : a + b ≤ t) :
    HighRows t lo hi a b ≃ Slice (t-a-b) (lo-b) (hi-b) where
  toFun q := ⟨(q.val.val.1-b,q.val.val.2), by
    have hq := q.val.property
    have hc := q.property
    dsimp only at *
    omega⟩
  invFun q := ⟨⟨(q.val.1+b,q.val.2), by
    have hq := q.property
    dsimp only at *
    omega⟩, by
    have hq := q.property
    dsimp only at *
    omega⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    have hq := q.property
    dsimp only at *
    ext <;> omega
  right_inv q := by
    apply Subtype.ext
    ext <;> simp

/-- Cardinality of the high-row part, including empty rectangles. -/
theorem card_high (t lo hi a b : ℕ) :
    Fintype.card (HighRows t lo hi a b) = highCount t lo hi a b := by
  classical
  by_cases h : a + b ≤ t
  · rw [Fintype.card_congr (highEquiv t lo hi a b h), card_slice, highCount, ite_eq_left h]
  · have : IsEmpty (HighRows t lo hi a b) := ⟨by
      intro q
      have hq := q.val.property
      have hc := q.property
      omega⟩
    simp [highCount, h]


/-- A collection of local row/column covers bounds the global rank by their total sizes. -/
private theorem rank_covers {I J F : Type*} [Finite I] [Fintype J] [Field F]
    (M : Matrix I J F) (G : Finset ℕ) (R : ℕ → Set I) (C : ℕ → Set J)
    (h : ∀ i j, M i j ≠ 0 → ∃ z ∈ G, i ∈ R z ∨ j ∈ C z) :
    M.rank ≤ ∑ z ∈ G, ((R z).ncard + (C z).ncard) := by
  classical
  let _ := Fintype.ofFinite I
  let rr z := (R z).toFinset
  let cc z := (C z).toFinset
  apply (HigherJetBigrading.rank_le_vertex_cover M (G.biUnion rr) (G.biUnion cc) ?_).trans
  · apply (Nat.add_le_add card_biUnion_le card_biUnion_le).trans
    rw [← sum_add_distrib]
    simp only [rr, cc, ← Set.ncard_eq_toFinset_card']
    exact le_rfl
  · intro i j hi hj
    by_contra hn
    obtain ⟨z,hz,he⟩ := h i j hn
    rcases he with he | he
    · exact hi (mem_biUnion.mpr ⟨z,hz,by simpa [rr] using he⟩)
    · exact hj (mem_biUnion.mpr ⟨z,hz,by simpa [cc] using he⟩)

/-- Any rectangular row cut gives a rank cost. The cut may depend on displacement. -/
def gradeBudget (m W : ℕ) (P : Finset (ℕ × ℕ)) (t : ℕ) (cut : ℕ → ℕ × ℕ) :=
  ∑ z ∈ range (W+m),
    (highCount t (W-(z+t)) (W+m-(z+t)) (cut z).1 (cut z).2 +
      count (P.filter fun q => q.1 < (cut z).1 ∨ q.2 < (cut z).2) t (W-z) (W+1))

/-- Structural zeros in both positive exponents give displacement-dependent covers. -/
theorem rank_grade {F : Type} [Field F] {I J : Type} [Finite I] [Fintype J]
    {D W m t : ℕ} {L : ℝ} (P : Finset (ℕ × ℕ)) (hD : 0 < D)
    (rows : I ↪ LowContactIndex 2 m)
    (ht : ∀ i, (rows i).val.weight (localJetDegreeWeight 2) = t)
    (cols : J → ↥(exponents D W L P hD)) (x y : F) (cut : ℕ → ℕ × ℕ) :
    ((matrix (W := W) (L := L) m P hD x y).submatrix rows cols).rank ≤
      gradeBudget m W P t cut := by
  classical
  let _ := Fintype.ofFinite I
  have hcol := Matrix.rank_submatrix_le
    ((matrix (W := W) (L := L) m P hD x y).submatrix rows id) id cols
  apply hcol.trans ((rank_le_origin_rows P hD rows x y).trans ?_)
  let M := (matrix (W := W) (L := L) m P hD (0:F) 0).submatrix rows id
  let R := fun z => {i : I | rows i ∈ rowSet m W t z ∧
    (cut z).1 ≤ first (rows i).val ∧ (cut z).2 ≤ second (rows i).val}
  let C := fun z => {j : ↥(exponents D W L P hD) | total j.val = t ∧
    j.val none+W=z+derivative j.val ∧
    (j.val (some 1) < (cut z).1 ∨ j.val (some 2) < (cut z).2)}
  let ri (z : ℕ) : R z ↪ HighRows t (W-(z+t)) (W+m-(z+t)) (cut z).1 (cut z).2 :=
    ⟨fun i => ⟨rowEncoding m W t z ⟨rows i.val, i.property.1⟩, by
      have hg := i.property.1.1
      have hc := i.property.2
      dsimp only [jet] at hg
      change (cut z).1 ≤ t-second (rows i.val).val-err (rows i.val).val ∧
        (cut z).2 ≤ second (rows i.val).val
      omega⟩, by
      intro a b h
      have hh := (rowEncoding m W t z).injective (congrArg Subtype.val h)
      exact Subtype.ext (rows.injective (congrArg Subtype.val hh))⟩
  let ci (z : ℕ) : C z ↪ ↥((P.filter fun q => q.1 < (cut z).1 ∨ q.2 < (cut z).2).filter
      fun q => q.1+q.2 ≤ t ∧ W-z ≤ q.1+2*q.2 ∧ q.1+2*q.2 < W+1) :=
    ⟨fun j => ⟨positive j.val.val, by
      have hj := mem_exponents.mp j.val.property
      have hh := j.property
      have hw := hj.1.1
      rw [deriv_eq j.val.val] at hw
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨hj.2, hh.2.2⟩, ?_⟩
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
  have hb := rank_covers M (range (W+m)) R C ?_
  · apply hb.trans
    apply sum_le_sum
    intro z _
    apply Nat.add_le_add
    · calc (R z).ncard = Nat.card (R z) := rfl
           _ ≤ Nat.card (HighRows t (W-(z+t)) (W+m-(z+t)) (cut z).1 (cut z).2) :=
             Nat.card_le_card_of_injective _ (ri z).injective
           _ = _ := by rw [Nat.card_eq_fintype_card, card_high]
    · have hh := Nat.card_le_card_of_injective _ (ci z).injective
      apply hh.trans_eq
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rfl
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
    have hzr : rows i ∈ rowSet m W t z := ⟨hg, by dsimp [z,jj] at *; omega⟩
    have hzc : j.val none+W=z+derivative j.val := by dsimp [z]; omega
    refine ⟨z, mem_range.mpr (by dsimp [z,jj] at *; omega), ?_⟩
    by_cases low : j.val (some 1) < (cut z).1 ∨ j.val (some 2) < (cut z).2
    · exact Or.inr ⟨htj,hzc,low⟩
    · have hpos := positive_le (0:F) 0 (SourceColumn.ofExponent j.val) (rows i).val hn
      left
      refine ⟨hzr, ?_⟩
      dsimp [SourceColumn.ofExponent, first, second] at hpos ⊢
      omega

#print axioms positive_le
#print axioms card_high
#print axioms rank_grade
end
end ProximityGap.PositiveJetCoverRank
