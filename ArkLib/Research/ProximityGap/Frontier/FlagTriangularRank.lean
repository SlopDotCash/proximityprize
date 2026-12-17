/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FlagTriangularThree
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.RemainderMap

/-! # Local ranks for downward closed, nonrectangular jet supports

Nonincreasing weight and positive-factor ceilings survive translation. The
layered triangular rank then applies uniformly at every received point.
The chart and normalization identities are adapted from `TriangularThreeRank`.
-/
namespace ProximityGap.FlagTriangularRank
open ReedSolomon ReedSolomon.HiddenDerivative MvPolynomial PolynomialDifferential Finset
open CappedPartitionSupport TriangularContact
open LayeredTriangularContact
noncomputable section
variable {F : Type} [Field F]

private def chart : Chart (LocalPolynomial F 3) :=
  let t := X (localT 3)
  let d := -X (localE 3)
  let c := X (localY (2 : Fin 3)) - t * d
  let b := X (localY (1 : Fin 3)) - t * c
  ⟨t, X (localY 0) - t * b,b,c,d,0⟩

private def readout (m : ℕ) : LocalPolynomial F 3 →+ (LowContactIndex 3 m → F) :=
  (LinearMap.pi fun i : LowContactIndex 3 m =>
    lcoeff F (normalizeLocalExponent 3 i.val)).toAddMonoidHom

private theorem kills (m : ℕ) (P : LocalPolynomial F 3)
    (h : chart.T ^ m ∣ P) : readout m P = 0 := by
  obtain ⟨Q,rfl⟩ := h
  funext i
  change ((X (localT 3)) ^ m * Q).coeff (normalizeLocalExponent 3 i.val) = 0
  rw [ X_pow_eq_monomial, coeff_monomial_mul']
  apply ite_eq_right
  rw [Finsupp.single_le_iff, normalizeLocalExponent_T_eq_contact]
  exact not_le.mpr i.property

private theorem read_norm (m : ℕ) (P : DifferentialPolynomial F 3) :
    readout m (normalizedLocalSubstitution 3 0 0 P) =
    localConstraintCoordinatesAt m (0:F) 0 P := by
  rw [normalizedLocalSubstitution_eq_normalize_comp_unscaled, AlgHom.comp_apply]
  funext i
  let Q := unscaledLocalSubstitution 3 (0:F) 0 P
  change (normalizeError 3 Q).coeff (normalizeLocalExponent 3 i.val) = Q.coeff i.val
  rw [Q.as_sum, map_sum, coeff_sum, coeff_sum]
  apply sum_congr rfl
  intro j _
  simp only [normalizeError_monomial, coeff_monomial,
    (normalizeLocalExponent_injective 3).eq_iff]

/-- Forget the arbitrary parameter exponent and retain the four jet exponents. -/
def extract (e : JetVariable 3 →₀ ℕ) : Jet :=
  ⟨e (some 0),e (some 1),e (some 2),e (some 3),0⟩

private theorem chart_eval (e : JetVariable 3 →₀ ℕ) :
    normalizedLocalSubstitution 3 (0:F) 0 (monomial e 1) =
      chart.T ^ (e none) * col chart (extract e) := by
  have hy : normalizedLocalSubstitution 3 (0:F) 0 (X (some 0)) =
      chart.T * chart.y0 := by
    rw [normalizedLocalSubstitution_Y_zero]
    norm_num [chart, localCorrection, Fin.sum_univ_three]
    ring
  have hm : (monomial e (1:F)) = (SourceColumn.ofExponent e).polynomial := by
    simp only [SourceColumn.polynomial, SourceColumn.exponent_ofExponent]
  rw [hm, SourceColumn.polynomial_eq_sourceMonomial, sourceMonomial, map_mul, map_mul,
    map_prod, Fin.prod_univ_three]
  simp only [map_pow, hy, normalizedLocalSubstitution_Y_succ, normalizedLocalSubstitution_X,
    map_zero, zero_add, col, chart, sub_add_cancel, SourceColumn.ofExponent, extract,
    pow_zero, mul_one]
  simp only [mul_assoc]
  rfl

private theorem total_extract (e : JetVariable 3 →₀ ℕ) :
    totalJetDegree e = (extract e).total := by
  rw [totalJetDegree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_three]
  simp only [extract, Jet.total, Jet.pos, Nat.add_assoc, Nat.add_zero]
  rfl

private theorem weight_extract (e : JetVariable 3 →₀ ℕ) :
    fullDerivativeJetWeight e = (extract e).wt := by
  simp [fullDerivativeJetWeight, jetDerivativeWeight, Finsupp.weight_eq_sum, Fintype.sum_option,
    Fin.sum_univ_succ, extract, Jet.wt, Nat.mul_comm, Nat.add_assoc]

/-- Count positive-order jet factors, ignoring the value and parameter slots. -/
def positiveWeight : JetVariable 3 → ℕ
  | none => 0
  | some i => if i=0 then 0 else 1

theorem positive_extract (e : JetVariable 3 →₀ ℕ) :
    e.weight positiveWeight = (extract e).pos := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_succ,
    positiveWeight, extract, Jet.pos, Nat.add_assoc]

private theorem output_finite (s : LayeredTriangularContact.Caps) (m : ℕ) :
    (LayeredTriangularContact.output s (chart (F:=F)) (readout m)).Finite := by
  let v (i : ↥(LayeredTriangularContact.jets s) × Fin m) :=
    (readout (F:=F) m) (chart.T ^ i.2.val * col chart i.1.val)
  refine ((Set.finite_range v).insert 0).subset ?_
  rintro _ ⟨e,he,n,rfl⟩
  by_cases h : n < m
  · exact Set.mem_insert_of_mem _ ⟨(⟨e,LayeredTriangularContact.mem_jets.mpr he⟩,⟨n,h⟩),rfl⟩
  · exact Or.inl (kills m _ (dvd_mul_of_dvd_left (pow_dvd_pow _ (not_lt.mp h)) _))


/-- Any finite family of columns in an antitone weight profile has this local rank bound. -/
theorem local_rank {J : Type*} [Fintype J] (m V : ℕ) (W X : ℕ → ℕ)
    (hW : Antitone W) (hX : Antitone X) (cols : J → SourceColumn 3) (x y : F)
    (ht : ∀ j, totalJetDegree (cols j).exponent ≤ V)
    (hw : ∀ j, fullDerivativeJetWeight (cols j).exponent ≤
      W (totalJetDegree (cols j).exponent))
    (hp : ∀ j, (cols j).exponent.weight positiveWeight ≤ X (totalJetDegree (cols j).exponent)) :
    (Matrix.of fun i j => localConstraintCoordinatesAt m x y (cols j).polynomial i).rank ≤
      FlagTriangularThree.fast m W X V := by
  classical
  let s := FlagTriangularThree.caps W X V
  let S := Submodule.span F (LayeredTriangularContact.output s (chart (F:=F)) (readout m))
  let _ : Module.Finite F S := Module.Finite.span_of_finite F (output_finite s m)
  have mono (e : JetVariable 3 →₀ ℕ) (he : totalJetDegree e ≤ V)
      (hw : fullDerivativeJetWeight e ≤ W (totalJetDegree e))
      (hx : e.weight positiveWeight ≤ X (totalJetDegree e)) :
      localConstraintCoordinatesAt m (0:F) 0 (monomial e 1) ∈ S := by
    have fit : LayeredTriangularContact.Fits s (extract e) := by
      rw [total_extract] at he
      rw [total_extract,weight_extract] at hw
      rw [total_extract,positive_extract] at hx
      exact ⟨he,hw,le_rfl,hx⟩
    rw [← read_norm, chart_eval]
    exact Submodule.subset_span ⟨extract e,fit,e none,rfl⟩
  have poly (Q : DifferentialPolynomial F 3)
      (hQ : ∀ e ∈ Q.support, totalJetDegree e ≤ V ∧
        fullDerivativeJetWeight e ≤ W (totalJetDegree e) ∧
        e.weight positiveWeight ≤ X (totalJetDegree e)) :
      localConstraintCoordinatesAt m (0:F) 0 Q ∈ S := by
    rw [Q.as_sum, map_sum]
    apply Submodule.sum_mem
    intro e he
    have hm := mono e (hQ e he).1 (hQ e he).2.1 (hQ e he).2.2
    have eq : monomial e (Q.coeff e) = Q.coeff e • monomial e (1:F) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [eq,map_smul]
    exact S.smul_mem _ hm
  have translated (j : J) :
      localConstraintCoordinatesAt m x y (cols j).polynomial ∈ S := by
    let e := (cols j).exponent
    let Q : DifferentialPolynomial F 3 := monomial e 1
    have tr (w : JetVariable 3 → ℕ) :
        ∀ u ∈ (globalPointTranslation x y Q).support, u.weight w ≤ e.weight w := by
      apply mem_restrictWeightAtMost.mp
      apply globalPointTranslation_mem_restrictWeightAtMost (Nat.zero_le _) (Nat.zero_le _)
      apply mem_restrictWeightAtMost.mpr
      intro u hu
      have hu' : u = e := by simpa [Q,eq_comm] using hu
      subst u
      exact le_rfl
    have hx := poly (globalPointTranslation x y Q) (by
      intro u hu
      have hd : totalJetDegree u ≤ totalJetDegree e := tr jetDegreeWeight u hu
      have hdw : fullDerivativeJetWeight u ≤ fullDerivativeJetWeight e :=
        tr jetDerivativeWeight u hu
      exact ⟨hd.trans (ht j), hdw.trans ((hw j).trans (hW hd)),
        (tr positiveWeight u hu).trans ((hp j).trans (hX hd))⟩)
    convert hx using 1
    ext i
    simp only [SourceColumn.polynomial, e, Q, localConstraintCoordinatesAt,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [← AlgHom.comp_apply, unscaledLocalSubstitution_comp_globalPointTranslation,
      add_zero, add_zero]
  rw [Matrix.rank_eq_finrank_span_cols]
  apply le_trans _ ((LayeredTriangularContact.rank_le_budget (F:=F) s m
    (chart (F:=F)) (readout m) (kills m)).trans (FlagTriangularThree.budget_le_fast m W X V))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact translated j

#print axioms local_rank
end
end ProximityGap.FlagTriangularRank
