/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThree
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.RemainderMap

/-!
# Order-three origin rank from the fourth-order triangular chart

With the last source exponent zero, take Z₃ = -E and solve the first
three triangular equations downwards. This is the order-three
normalization with error T^4 E. The fourth chart parameter is unused.
-/

namespace ProximityGap.TriangularThree
open ReedSolomon ReedSolomon.HiddenDerivative MvPolynomial PolynomialDifferential Finset
open CappedPartitionSupport TriangularContact
noncomputable section
variable {F : Type} [Field F]

private def chart : Chart (LocalPolynomial F 3) :=
  let t := X (localT 3)
  let d := -X (localE 3)
  let c := X (localY (2 : Fin 3)) - t*d
  let b := X (localY (1 : Fin 3)) - t*c
  ⟨t, X (localY 0)-t*b,b,c,d,0⟩

private def readout (m : ℕ) : LocalPolynomial F 3 →+ (LowContactIndex 3 m → F) :=
  (LinearMap.pi fun i : LowContactIndex 3 m =>
    lcoeff F (normalizeLocalExponent 3 i.val)).toAddMonoidHom

private theorem kills (m : ℕ) (P : LocalPolynomial F 3)
    (h : chart.T^m ∣ P) : readout m P = 0 := by
  obtain ⟨Q,rfl⟩ := h
  funext i
  change ((X (localT 3))^m * Q).coeff (normalizeLocalExponent 3 i.val) = 0
  rw [ X_pow_eq_monomial, coeff_monomial_mul']
  apply if_neg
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
      chart.T^(e none) * col chart (extract e) := by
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
    map_zero, zero_add, col, chart, sub_add_cancel, SourceColumn.ofExponent, extract, pow_zero, mul_one]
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

private theorem output_finite (s : Caps) (m : ℕ) :
    (output s (chart (F:=F)) (readout m)).Finite := by
  let v (i : ↥(jets s) × Fin m) :=
    (readout (F:=F) m) (chart.T^i.2.val * col chart i.1.val)
  refine ((Set.finite_range v).insert 0).subset ?_
  rintro _ ⟨e,he,n,rfl⟩
  by_cases h : n < m
  · exact Set.mem_insert_of_mem _ ⟨(⟨e,mem_jets.mpr he⟩,⟨n,h⟩),rfl⟩
  · exact Or.inl (kills m _ (dvd_mul_of_dvd_left (pow_dvd_pow _ (not_lt.mp h)) _))


theorem origin_rank {D W m c v : ℕ} {L : ℝ} (hD : 0 < D) :
    (cappedMatrix (d:=3) (W:=W) (L:=L) m hD c v (0:F) 0).rank ≤ fast m W v := by
  let s := caps W v
  let S := Submodule.span F (output s (chart (F:=F)) (readout m))
  let _ : Module.Finite F S := Module.Finite.span_of_finite F (output_finite s m)
  rw [Matrix.rank_eq_finrank_span_cols]
  apply le_trans _ ((rank_le_budget (F:=F) s m (chart (F:=F)) (readout m)
    (kills m)).trans (budget_le_fast m W v))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi := mem_cappedExponents.mp i.property
  have ht := hi.2.2
  have hw := hi.1.1
  rw [total_extract] at ht
  rw [weight_extract] at hw
  have fit : Fits s (extract i.val) :=
    ⟨ht,hw,le_rfl,(Nat.le_add_left _ _).trans ht⟩
  change localConstraintCoordinatesAt m (0:F) 0
    (SourceColumn.ofExponent i.val).polynomial ∈ S
  rw [SourceColumn.polynomial, SourceColumn.exponent_ofExponent, ← read_norm, chart_eval]
  exact Submodule.subset_span ⟨extract i.val,fit,i.val none,rfl⟩

#print axioms origin_rank

end
end ProximityGap.TriangularThree
