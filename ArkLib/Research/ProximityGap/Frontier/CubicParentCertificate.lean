/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicParentGrade
import ArkLib.Research.ProximityGap.Frontier.GradedPolynomialKernel
/-! # Primitive interpolation with mixed cubic parents
Each site and grade uses the proved sum of cover and parent block bounds.
The primitive-content and specialization argument is inherited from
`PositiveJetCoverCertificate`.
-/
set_option autoImplicit false
namespace ProximityGap.CubicParentCertificate
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate PositiveJetRank
open scoped Matrix
noncomputable section
/-- Scalar equations after row selection, at one evaluation site. -/
def rowSlots (m W : ℕ) (e : ℕ) (f : ℕ → ℕ) (ν H : ℕ) (cut : ℕ → ℕ → ℕ × ℕ)
    (parent : ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  ∑ t ∈ range (ν + 1), CubicParentGrade.gradeBudget m W e f t (cut t) (parent t) * (H + 1 - t)
set_option maxHeartbeats 2000000 in
-- Elaborating the dependent supported-row classes expands several finite index types.
/-- A primitive shifted-height kernel on any selected partition columns. -/
theorem primitive {F κ : Type} [Field F] [Fintype κ] {D W m n ν H : ℕ} {L : ℝ}
    (e : ℕ) (f : ℕ → ℕ) (cut : ℕ → ℕ → ℕ × ℕ) (parent : ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ))
      (hD : 0 < D) (dom : Fin n ↪ F) (w : Fin n → F[X])
    (hw : ∀ i, (w i).natDegree ≤ 1)
    (J : κ → ↥(exponents D W L (PositiveJetSlots.positiveSet e f) hD))
    (hdegree : ∀ j, totalJetDegree (J j).val ≤ ν)
    (hs : n * rowSlots m W e f ν H cut parent <
      ∑ j, (H + 1 - totalJetDegree (J j).val)) :
    ∃ v : κ → F[X], v ≠ 0 ∧
      (∀ j, v j ∈ Polynomial.degreeLT F (H + 1 - totalJetDegree (J j).val)) ∧
      Ideal.span (Set.range v) = ⊤ ∧
      ∀ i, SatisfiesLocalConstraints m (Polynomial.C (dom i)) (w i)
        (SourceColumn.interpolant (fun j => SourceColumn.ofExponent (J j).val) v) := by
  classical
  let cols := fun j => SourceColumn.ofExponent (J j).val
  let φ := algebraMap F[X] (RatFunc F)
  let S := localConstraintSupportedRows m (fun i => Polynomial.C (dom i)) w cols
  let M := supportedLocalConstraintMatrix m (fun i => Polynomial.C (dom i)) w cols
  let degree := fun j => totalJetDegree (J j).val
  have hd (j : κ) : (cols j).y₀ + ∑ a, (cols j).higher a = degree j := by
    rw [← SourceColumn.totalJetDegree_exponent, SourceColumn.exponent_ofExponent]
  have hrow (i : S) : i.val.2.val.weight (localJetDegreeWeight 2) ≤ ν := by
    obtain ⟨j, hn⟩ := (mem_localConstraintSupportedRows_iff _ _ _ _ _).mp i.property
    by_contra h
    apply hn
    apply localConstraintMatrix_eq_zero_of_lt
    rw [hd]
    exact (hdegree j).trans_lt (Nat.lt_of_not_ge h)
  let grade (i : S) : Fin n × Fin (ν + 1) :=
    (i.val.1, ⟨i.val.2.val.weight (localJetDegreeWeight 2), Nat.lt_succ_of_le (hrow i)⟩)
  have hrank (g : Fin n × Fin (ν + 1)) :
      ((M.submatrix (fun i : {i // grade i = g} => i.val) id).map φ).rank ≤
        CubicParentGrade.gradeBudget m W e f g.2.val (cut g.2.val) (parent g.2.val) := by
    let rows : {i // grade i = g} ↪ LowContactIndex 2 m :=
      ⟨fun i => i.val.val.2, by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · exact (congrArg Prod.fst a.property).trans (congrArg Prod.fst b.property).symm
        · exact hab⟩
    have ht (i : {i // grade i = g}) :
        (rows i).val.weight (localJetDegreeWeight 2) = g.2.val :=
      congrArg (fun q => q.2.val) i.property
    have he : (M.submatrix (fun i : {i // grade i = g} => i.val) id).map φ =
        (matrix (W := W) (L := L) m (PositiveJetSlots.positiveSet e f) hD
          (φ (Polynomial.C (dom g.1))) (φ (w g.1))).submatrix rows J := by
      ext i j
      have hi : i.val.val.1 = g.1 := congrArg Prod.fst i.property
      change φ ((unscaledLocalSubstitution 2 (Polynomial.C (dom i.val.val.1))
        (w i.val.val.1) (cols j).polynomial).coeff i.val.val.2.val) = _
      rw [hi, ← MvPolynomial.coeff_map, map_unscaledLocalSubstitution]
      simp only [cols, SourceColumn.polynomial, MvPolynomial.map_monomial, map_one]
      rfl
    rw [he]
    exact CubicParentGrade.rank_grade f hD rows ht J _ _ (cut g.2.val) (parent g.2.val)
  have hdeg (i : S) (j : κ) (h : (grade i).2.val ≤ degree j) :
      (M i j).natDegree ≤ degree j - (grade i).2.val := by
    change (localConstraintMatrix m (fun i => Polynomial.C (dom i)) w cols i.val j).natDegree ≤
      degree j - i.val.2.val.weight (localJetDegreeWeight 2)
    have hh := natDegree_localConstraintMatrix_le_sub m 1 (fun i => dom i) w hw cols i.val j
    simpa only [Function.comp_def, one_mul, hd] using hh
  have hzero (i : S) (j : κ) (h : degree j < (grade i).2.val) : M i j = 0 := by
    change localConstraintMatrix m (fun i => Polynomial.C (dom i)) w cols i.val j = 0
    apply localConstraintMatrix_eq_zero_of_lt
    change degree j < i.val.2.val.weight (localJetDegreeWeight 2) at h
    rwa [hd]
  have hslots :
      ∑ g : Fin n × Fin (ν + 1),
        CubicParentGrade.gradeBudget m W e f g.2.val (cut g.2.val)
          (parent g.2.val) * (H + 1 - g.2.val) <
        ∑ j, (H + 1 - degree j) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range
      (fun t => CubicParentGrade.gradeBudget m W e f t (cut t) (parent t) * (H + 1 - t)) (ν + 1)]
    exact hs
  obtain ⟨v, hv, hMv, hvdeg, hspan⟩ := GradedPolynomialKernel.exists_primitive M φ
    (RatFunc.algebraMap_injective F) grade (fun g => g.2.val) degree
    (fun g => CubicParentGrade.gradeBudget m W e f g.2.val
      (cut g.2.val) (parent g.2.val)) H hrank hdeg
    hzero hslots
  refine ⟨v, hv, hvdeg, hspan, ?_⟩
  exact (localConstraintMatrix_mulVec_eq_zero_iff m _ w cols v).mp
    ((supportedLocalConstraintMatrix_mulVec_eq_zero_iff m _ w cols v).mp hMv)

/-- The primitive kernel gives a certificate supported on exactly the chosen
column family, with its total degree and specialization degree bounds. -/
theorem certificate_with_height {F κ : Type} [Field F] [Fintype κ]
    {D W m n A k ν H : ℕ} {L : ℝ} (e : ℕ) (f : ℕ → ℕ) (cut : ℕ → ℕ → ℕ × ℕ)
      (parent : ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ))
    (hD : 0 < D) (hkD : k ≤ D + 1)
    (dom : Fin n ↪ F) (w : Fin n → F[X]) (hw : ∀ i, (w i).natDegree ≤ 1)
    (J : κ ↪ ↥(exponents D W L (PositiveJetSlots.positiveSet e f) hD))
    (hdegree : ∀ j, totalJetDegree (J j).val ≤ ν)
    (hweight : ∀ j, Finsupp.weight (differentialWeight D) (J j).val < m * A)
    (hbudget : 0 < m * A)
    (hs : n * rowSlots m W e f ν H cut parent < ∑ j, (H + 1 - totalJetDegree (J j).val)) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 ν 2 H dom w,
      (∀ u ∈ cert.Q.support, ∃ j, u = (J j).val) ∧
      ∀ u ∈ cert.Q.support, (cert.Q.coeff u).natDegree + totalJetDegree u ≤ H := by
  classical
  let columns := fun j => SourceColumn.ofExponent (J j).val
  have hcolumns : Function.Injective columns := by
    intro a b h
    apply J.injective
    exact Subtype.ext (by simpa [columns] using congrArg SourceColumn.exponent h)
  obtain ⟨v, _, hvdegree, hspan, hconstraints⟩ := primitive e f cut parent hD dom w hw J hdegree hs
  have hvheight : ∀ j, (v j).natDegree ≤ H := by
    intro j
    by_cases hz : v j = 0
    · simp [hz]
    · have hlt := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
        (Polynomial.mem_degreeLT.mp (hvdegree j))
      omega
  let Q : DifferentialPolynomial F[X] 2 := SourceColumn.interpolant columns v
  have hdeg : ∀ j, totalJetDegree (columns j).exponent ≤ ν := by
    simpa only [columns, SourceColumn.exponent_ofExponent] using hdegree
  have hcoeffdegree := SourceColumn.coeff_interpolant_natDegree_le columns v hvheight
  refine ⟨⟨Q, ?_, SourceColumn.interpolant_totalJetDegree_le columns hdeg v, ?_⟩, ?_, ?_⟩
  · intro u
    exact hcoeffdegree u
  · intro E _ ρ z
    let ψ := Polynomial.eval₂RingHom ρ z
    have hnonzero' : MvPolynomial.map ψ Q ≠ 0 := by
      simpa only [Q] using SourceColumn.map_interpolant_ne_zero hcolumns ψ
        (Ideal.comp_ne_zero_of_span_range_eq_top hspan ψ)
    refine ⟨hnonzero', ?_, ?_⟩
    · simpa only [Q] using SourceColumn.map_interpolant_jetTotalDegree_le ψ columns hdeg v
    · intro indices P hP hsize hagree
      have hPdegree : P.natDegree ≤ D := by
        by_cases hP0 : P = 0
        · simp [hP0]
        · have hh := (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hP
          omega
      have hQweight_map : differentialWeightedDegree D (MvPolynomial.map ψ Q) < m * A := by
        rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree,
          Finset.sup_lt_iff hbudget]
        intro u hu
        have hsource := MvPolynomial.support_map_subset ψ Q hu
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hsource)
        have heq : u = (J j).val := by
          simpa [Q, columns] using MvPolynomial.support_monomial_subset hj
        exact heq ▸ hweight j
      have hlocal : ∀ i, SatisfiesLocalConstraints m (ρ (dom i))
          ((w i).eval₂ ρ z) (MvPolynomial.map ψ Q) := by
        intro i
        have hi := SatisfiesLocalConstraints.map ψ m (Polynomial.C (dom i))
          (w i) Q (hconstraints i)
        change SatisfiesLocalConstraints m
          (Polynomial.eval₂ ρ z (Polynomial.C (dom i))) ((w i).eval₂ ρ z)
          (MvPolynomial.map ψ Q) at hi
        simpa only [Polynomial.eval₂_C] using hi
      have hinj : Set.InjOn (fun i ↦ ρ (dom i)) (indices : Set (Fin n)) := by
        intro i _ j _ hij
        exact dom.injective (ρ.injective hij)
      exact differentialSpecialization_eq_zero_of_differentialWeightedDegree_lt
        (fun i ↦ ρ (dom i)) (fun i ↦ (w i).eval₂ ρ z) indices hQweight_map
        (fun i _ ↦ hlocal i) P hPdegree hinj hsize hagree
  · intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hu)
    exact ⟨j, by simpa [columns] using MvPolynomial.support_monomial_subset hj⟩
  · intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hu)
    have heq : u = (J j).val := by
      simpa [columns] using MvPolynomial.support_monomial_subset hj
    subst u
    have hc : Q.coeff (J j).val = v j := by
      simpa only [columns, SourceColumn.exponent_ofExponent] using
        SourceColumn.coeff_interpolant hcolumns v j
    have hn : v j ≠ 0 := by
      rw [MvPolynomial.mem_support_iff, hc] at hu
      exact hu
    have hlt := (Polynomial.natDegree_lt_iff_degree_lt hn).mpr
      (Polynomial.mem_degreeLT.mp (hvdegree j))
    rw [hc]
    omega

/-- Project out the support guarantee for callers using a uniform height. -/
theorem certificate {F κ : Type} [Field F] [Fintype κ]
    {D W m n A k ν H : ℕ} {L : ℝ} (e : ℕ) (f : ℕ → ℕ) (cut : ℕ → ℕ → ℕ × ℕ)
      (parent : ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ))
    (hD : 0 < D) (hkD : k ≤ D + 1)
    (dom : Fin n ↪ F) (w : Fin n → F[X]) (hw : ∀ i, (w i).natDegree ≤ 1)
    (J : κ ↪ ↥(exponents D W L (PositiveJetSlots.positiveSet e f) hD))
    (hdegree : ∀ j, totalJetDegree (J j).val ≤ ν)
    (hweight : ∀ j, Finsupp.weight (differentialWeight D) (J j).val < m * A)
    (hbudget : 0 < m * A)
    (hs : n * rowSlots m W e f ν H cut parent < ∑ j, (H + 1 - totalJetDegree (J j).val)) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 ν 2 H dom w,
      ∀ u ∈ cert.Q.support, ∃ j, u = (J j).val := by
  obtain ⟨cert, hsup, _⟩ := certificate_with_height e f cut parent hD hkD dom w hw J
    hdegree hweight hbudget hs
  exact ⟨cert, hsup⟩

#print axioms primitive
#print axioms certificate_with_height
#print axioms certificate
end
end ProximityGap.CubicParentCertificate
