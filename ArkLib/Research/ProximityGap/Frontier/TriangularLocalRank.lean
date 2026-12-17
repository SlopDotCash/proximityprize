/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularAllocation
import ArkLib.Research.ProximityGap.Frontier.CappedPartitionSupport
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.RemainderMap

/-!
# Fourth-order clipped contact rank in the canonical local coordinates

At any centre and any received ordinate this bounds the ordinary
low-contact matrix on an arbitrary selection of allowed monomials.
The number of positive-order factors may be restricted by a nonincreasing
function of the total jet degree. A specialization gives a certificate
on the existing capped partition support.
-/

namespace ProximityGap.TriangularContact
open ReedSolomon ReedSolomon.HiddenDerivative MvPolynomial PolynomialDifferential Finset
open CappedPartitionSupport

noncomputable section
variable {F : Type} [Field F]

private def chart : Chart (LocalPolynomial F 4) :=
  let t := X (localT 4)
  let w := X (localE 4)
  let d := X (localY (3 : Fin 4)) - t*w
  let c := X (localY (2 : Fin 4)) - t*d
  let b := X (localY (1 : Fin 4)) - t*c
  ⟨t, X (localY 0)-t*b,b,c,d,w⟩

private def readout (m : ℕ) : LocalPolynomial F 4 →+ (LowContactIndex 4 m → F) :=
  (LinearMap.pi fun i : LowContactIndex 4 m =>
    lcoeff F (normalizeLocalExponent 4 i.val)).toAddMonoidHom

private theorem kills (m : ℕ) (P : LocalPolynomial F 4)
    (h : chart.T^m ∣ P) : readout m P = 0 := by
  obtain ⟨Q,rfl⟩ := h
  funext i
  change ((X (localT 4))^m * Q).coeff (normalizeLocalExponent 4 i.val) = 0
  rw [ X_pow_eq_monomial, coeff_monomial_mul']
  apply if_neg
  rw [Finsupp.single_le_iff, normalizeLocalExponent_T_eq_contact]
  exact not_le.mpr i.property

private theorem read_norm (m : ℕ) (P : DifferentialPolynomial F 4) :
    readout m (normalizedLocalSubstitution 4 0 0 P) =
    localConstraintCoordinatesAt m (0:F) 0 P := by
  rw [normalizedLocalSubstitution_eq_normalize_comp_unscaled, AlgHom.comp_apply]
  funext i
  let Q := unscaledLocalSubstitution 4 (0:F) 0 P
  change (normalizeError 4 Q).coeff (normalizeLocalExponent 4 i.val) = Q.coeff i.val
  rw [Q.as_sum, map_sum, coeff_sum, coeff_sum]
  apply sum_congr rfl
  intro j _
  simp only [normalizeError_monomial, coeff_monomial,
    (normalizeLocalExponent_injective 4).eq_iff]

/-- Forget the arbitrary parameter exponent and retain the five jet exponents. -/
def extract (e : JetVariable 4 →₀ ℕ) : Jet :=
  ⟨e (some 0),e (some 1),e (some 2),e (some 3),e (some 4)⟩

private theorem chart_eval (e : JetVariable 4 →₀ ℕ) :
    normalizedLocalSubstitution 4 (0:F) 0 (monomial e 1) =
      chart.T^(e none) * col chart (extract e) := by
  have hy : normalizedLocalSubstitution 4 (0:F) 0 (X (some 0)) =
      chart.T * chart.y0 := by
    rw [normalizedLocalSubstitution_Y_zero]
    norm_num [chart, localCorrection, Fin.sum_univ_four]
    ring
  have hm : (monomial e (1:F)) = (SourceColumn.ofExponent e).polynomial := by
    simp only [SourceColumn.polynomial, SourceColumn.exponent_ofExponent]
  rw [hm, SourceColumn.polynomial_eq_sourceMonomial, sourceMonomial, map_mul, map_mul,
    map_prod, Fin.prod_univ_four]
  simp only [map_pow, hy, normalizedLocalSubstitution_Y_succ, normalizedLocalSubstitution_X,
    map_zero, zero_add, col, chart, sub_add_cancel, SourceColumn.ofExponent, extract]
  simp only [mul_assoc]
  rfl

private theorem total_extract (e : JetVariable 4 →₀ ℕ) :
    totalJetDegree e = (extract e).total := by
  rw [totalJetDegree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_four]
  simp only [extract, Jet.total, Jet.pos, Nat.add_assoc]
  rfl

private theorem weight_extract (e : JetVariable 4 →₀ ℕ) :
    fullDerivativeJetWeight e = (extract e).wt := by
  simp [fullDerivativeJetWeight, jetDerivativeWeight, Finsupp.weight_eq_sum, Fintype.sum_option,
    Fin.sum_univ_succ, extract, Jet.wt, Nat.mul_comm, Nat.add_assoc]

private def posWeight : JetVariable 4 → ℕ
  | none => 0
  | some j => if j = 0 then 0 else 1

private theorem pos_extract (e : JetVariable 4 →₀ ℕ) :
    e.weight posWeight = (extract e).pos := by
  simp [posWeight, Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_succ,
    extract, Jet.pos, Nat.add_assoc]

private theorem translated {s : Caps} (hs : Antitone s.X) (x y : F)
    {e j : JetVariable 4 →₀ ℕ} (he : Fits s (extract e))
    (hj : j ∈ (globalPointTranslation x y (monomial e 1)).support) :
    Fits s (extract j) := by
  have bound (w : JetVariable 4 → ℕ) : j.weight w ≤ e.weight w := by
    have h : (monomial e (1:F)) ∈ restrictWeightAtMost w (e.weight w) := by
      rw [mem_restrictWeightAtMost]
      intro a ha
      have ha' : e = a := by simpa using ha
      subst a
      exact le_rfl
    exact mem_restrictWeightAtMost.mp (globalPointTranslation_mem_restrictWeightAtMost
      (Nat.zero_le _) (Nat.zero_le _) x y h) j hj
  have ht : totalJetDegree j ≤ totalJetDegree e := bound jetDegreeWeight
  have hw : fullDerivativeJetWeight j ≤ fullDerivativeJetWeight e := bound jetDerivativeWeight
  have hc := bound (topWeight 4)
  have hp := bound posWeight
  rw [total_extract, total_extract] at ht
  rw [weight_extract, weight_extract] at hw
  rw [weight_topWeight, weight_topWeight] at hc
  rw [pos_extract, pos_extract] at hp
  exact ⟨ht.trans he.1, hw.trans he.2.1, hc.trans he.2.2.1,
    hp.trans (he.2.2.2.trans (hs ht))⟩

private theorem output_finite (s : Caps) (m : ℕ) :
    (output s (chart (F:=F)) (readout m)).Finite := by
  let v (i : ↥(jets s) × Fin m) :=
    (readout (F:=F) m) (chart.T^i.2.val * col chart i.1.val)
  refine ((Set.finite_range v).insert 0).subset ?_
  rintro _ ⟨e,he,n,rfl⟩
  by_cases h : n < m
  · exact Set.mem_insert_of_mem _ ⟨(⟨e,mem_jets.mpr he⟩,⟨n,h⟩),rfl⟩
  · exact Or.inl (kills m _ (dvd_mul_of_dvd_left (pow_dvd_pow _ (not_lt.mp h)) _))

/-- Any finite family of columns of the actual fourth-order constraint map.
No restriction on the point, ordinate, parameter powers or characteristic. -/
theorem clipped_rank {I : Type*} [Fintype I] (s : Caps) (hs : Antitone s.X)
    (m : ℕ) (x y : F) (es : I → JetVariable 4 →₀ ℕ)
    (he : ∀ i, Fits s (extract (es i))) :
    (Matrix.of fun j i => localConstraintCoordinatesAt m x y
        (monomial (es i) (1:F)) j).rank ≤ cost s m := by
  let S := Submodule.span F (output s (chart (F:=F)) (readout m))
  let _ : Module.Finite F S := Module.Finite.span_of_finite F (output_finite s m)
  rw [Matrix.rank_eq_finrank_span_cols]
  apply le_trans _ (rank_le_cost (F:=F) s m (chart (F:=F)) (readout m) (kills m))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let Q := globalPointTranslation x y (monomial (es i) 1)
  have h : localConstraintCoordinatesAt m (0:F) 0 Q =
      localConstraintCoordinatesAt m x y (monomial (es i) 1) := by
    simp only [Q,localConstraintCoordinatesAt,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
    rw [← AlgHom.comp_apply, unscaledLocalSubstitution_comp_globalPointTranslation,
      add_zero, add_zero]
  change localConstraintCoordinatesAt m x y (monomial (es i) 1) ∈ S
  rw [← h, Q.as_sum, map_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [show monomial j (Q.coeff j) = Q.coeff j • monomial j (1:F) by
    rw [smul_monomial,smul_eq_mul,mul_one], map_smul]
  apply S.smul_mem
  rw [← read_norm, chart_eval]
  exact Submodule.subset_span ⟨extract j, translated hs x y (he i) hj, j none, rfl⟩

/-- The existing capped partition support without an additional positive-order cut. -/
def standard (v W c : ℕ) : Caps := ⟨v,W,c,fun _ => v⟩

theorem capped_rank {D W : ℕ} {L : ℝ} (m : ℕ) (hD : 0 < D) (c v : ℕ) (x y : F) :
    (cappedMatrix (d:=4) (W:=W) (L:=L) m hD c v x y).rank ≤
      cost (standard v W c) m := by
  simp only [cappedMatrix, SourceColumn.polynomial, SourceColumn.exponent_ofExponent]
  apply clipped_rank _ (fun _ _ _ => le_rfl)
  intro i
  have hi := mem_cappedExponents.mp i.property
  have ht := hi.2.2
  have hw := hi.1.1
  rw [total_extract] at ht
  rw [weight_extract] at hw
  exact ⟨ht,hw,hi.2.1,(Nat.le_add_left _ _).trans ht⟩

theorem supported {D W m n A k ℓ c v : ℕ} {L : ℝ} (hD : 0 < D)
    (hL : L ≤ (m*A : ℕ)) (hkD : k ≤ D+1)
    (dom : Fin n ↪ F) (received : Fin n → Polynomial F)
    (hw : ∀ i, (received i).natDegree ≤ ℓ)
    (hs : n * cost (standard v W c) m < (cappedExponents D 4 W L c v hD).card) :
    ∃ H, ∃ cert : SymbolicReceivedCurve.Certificate A k ℓ v 4 H dom received,
      ∀ u ∈ cert.Q.support, CappedEligible D 4 W L c v u :=
  supported_certificate_of_origin_rank hD hL hkD dom received hw
    (capped_rank m hD c v (0:F) 0) hs

#print axioms clipped_rank
#print axioms supported

end
end ProximityGap.TriangularContact
