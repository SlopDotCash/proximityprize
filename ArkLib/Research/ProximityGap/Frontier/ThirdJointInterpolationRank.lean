/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointLocalContact
import ArkLib.Research.ProximityGap.Frontier.LayeredTriangularRank

/-! # Uniform interpolation rank for two grade-dependent caps

The canonical local constraints preserve a nonincreasing derivative ceiling
and a nonincreasing joint ceiling. Their ranks obey the new product count,
for arbitrary selected columns, sites and received values over every field.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointInterpolationRank
open ReedSolomon ReedSolomon.HiddenDerivative MvPolynomial PolynomialDifferential Finset
open ThirdTaylorParent ThirdTaylorParentBand ThirdJointLocalContact ThirdJointGradeCount
open private readout read_norm kills from ArkLib.Research.ProximityGap.Frontier.LayeredTriangularRank
noncomputable section
variable {F : Type} [Field F]

private def chart : ThirdJointLocalContact.Chart (LocalPolynomial F 3) :=
  ⟨X (localT 3), X (localY 0), X (localY 1), X (localY 2), -X (localE 3)⟩

def extract (e : JetVariable 3 →₀ ℕ) : Exp :=
  exponent (e (some 0)) (e (some 1)) (e (some 2)) (e (some 3))

/-- Both high derivatives cost one unit. -/
def jointWeight : JetVariable 3 → ℕ
  | none => 0
  | some i => if 2 ≤ i.val then 1 else 0

/-- Joint degree in the two highest source jets. -/
def joint (e : JetVariable 3 →₀ ℕ) : ℕ := e.weight jointWeight

private theorem total_extract (e : JetVariable 3 →₀ ℕ) :
    totalJetDegree e = extract e 0+extract e 1+extract e 2+extract e 3 := by
  rw [totalJetDegree_eq_sum, Fin.sum_univ_four]
  simp [extract,exponent]

private theorem weight_extract (e : JetVariable 3 →₀ ℕ) :
    fullDerivativeJetWeight e = extract e 1+2*extract e 2+3*extract e 3 := by
  simp [fullDerivativeJetWeight, jetDerivativeWeight, Finsupp.weight_eq_sum,
    Fintype.sum_option, Fin.sum_univ_succ, extract, exponent, Nat.mul_comm, Nat.add_assoc]

theorem joint_eq (e : JetVariable 3 →₀ ℕ) : joint e = e (some 2)+e (some 3) := by
  simp [joint,jointWeight,Finsupp.weight_eq_sum,Fintype.sum_option,Fin.sum_univ_succ]

private theorem chart_eval (e : JetVariable 3 →₀ ℕ) :
    normalizedLocalSubstitution 3 (0:F) 0 (monomial e 1) =
      chart.T^(e none) * col chart (extract e) := by
  have hy : normalizedLocalSubstitution 3 (0:F) 0 (X (some 0)) =
      chart.T * (chart.V-chart.T*chart.B+chart.T^2*chart.C-chart.T^3*chart.E) := by
    rw [normalizedLocalSubstitution_Y_zero]
    norm_num [chart,localCorrection,Fin.sum_univ_three]
    ring
  have hm : (monomial e (1:F)) = (SourceColumn.ofExponent e).polynomial := by
    simp only [SourceColumn.polynomial,SourceColumn.exponent_ofExponent]
  rw [hm,SourceColumn.polynomial_eq_sourceMonomial,sourceMonomial,map_mul,map_mul,
    map_prod,Fin.prod_univ_three]
  simp only [map_pow,hy,normalizedLocalSubstitution_Y_succ,normalizedLocalSubstitution_X,
    map_zero,zero_add,SourceColumn.ofExponent]
  simp [col,chart,extract,exponent,mul_assoc]

private theorem output_finite (V m : ℕ) (W K : ℕ → ℕ) :
    (output V W K (chart (F:=F)) (readout m)).Finite := by
  classical
  let J := Σ t : Fin (V+1), ↥(band t.val 0 (W t.val) (K t.val)) × Fin m
  let vec : J → (LowContactIndex 3 m → F) :=
    fun j => readout m (chart.T^j.2.2.val * col chart j.2.1.val)
  refine ((Set.finite_range vec).insert 0).subset ?_
  rintro _ ⟨t,ht,e,he,n,rfl⟩
  by_cases hn : n < m
  · exact Or.inr ⟨⟨⟨t,by omega⟩,⟨e,he⟩,⟨n,hn⟩⟩,rfl⟩
  · exact Or.inl (kills m _ (dvd_mul_of_dvd_left (pow_dvd_pow _ (not_lt.mp hn)) _))

/-- The canonical local interpolation matrix, with unrestricted scalar powers,
obeys the joint-product count on any downward closed pair of grade profiles. -/
theorem local_rank {J : Type*} [Fintype J] (m V : ℕ) (W K : ℕ → ℕ)
    (hW : Antitone W) (hK : Antitone K) (cols : J → SourceColumn 3) (x y : F)
    (ht : ∀ j, totalJetDegree (cols j).exponent ≤ V)
    (hw : ∀ j, fullDerivativeJetWeight (cols j).exponent ≤ W (totalJetDegree (cols j).exponent))
    (hk : ∀ j, joint (cols j).exponent ≤ K (totalJetDegree (cols j).exponent)) :
    (Matrix.of fun i j => localConstraintCoordinatesAt m x y (cols j).polynomial i).rank ≤
      profile m V W K := by
  classical
  let S := Submodule.span F (output V W K (chart (F:=F)) (readout m))
  let _ : Module.Finite F S := Module.Finite.span_of_finite F (output_finite V m W K)
  have mono (e : JetVariable 3 →₀ ℕ) (he : totalJetDegree e ≤ V)
      (hw : fullDerivativeJetWeight e ≤ W (totalJetDegree e))
      (hk : joint e ≤ K (totalJetDegree e)) :
      localConstraintCoordinatesAt m (0:F) 0 (monomial e 1) ∈ S := by
    rw [← read_norm, chart_eval]
    apply Submodule.subset_span
    refine ⟨totalJetDegree e,he,extract e,?_,e none,rfl⟩
    apply (mem_band _ _ _ _ _).mpr
    rw [total_extract] at hw hk ⊢
    rw [weight_extract] at hw
    rw [joint_eq] at hk
    exact ⟨rfl,Nat.zero_le _,hw,by simpa [extract,exponent] using hk⟩
  have poly (Q : DifferentialPolynomial F 3)
      (hQ : ∀ e ∈ Q.support, totalJetDegree e ≤ V ∧
        fullDerivativeJetWeight e ≤ W (totalJetDegree e) ∧ joint e ≤ K (totalJetDegree e)) :
      localConstraintCoordinatesAt m (0:F) 0 Q ∈ S := by
    rw [Q.as_sum,map_sum]
    apply Submodule.sum_mem
    intro e he
    have hm := mono e (hQ e he).1 (hQ e he).2.1 (hQ e he).2.2
    have eq : monomial e (Q.coeff e) = Q.coeff e • monomial e (1:F) := by
      rw [smul_monomial,smul_eq_mul,mul_one]
    rw [eq,map_smul]
    exact S.smul_mem _ hm
  have translated (j : J) : localConstraintCoordinatesAt m x y (cols j).polynomial ∈ S := by
    let e := (cols j).exponent
    let Q : DifferentialPolynomial F 3 := monomial e 1
    have tr (w : JetVariable 3 → ℕ) :
        ∀ a ∈ (globalPointTranslation x y Q).support, a.weight w ≤ e.weight w := by
      apply mem_restrictWeightAtMost.mp
      apply globalPointTranslation_mem_restrictWeightAtMost (Nat.zero_le _) (Nat.zero_le _)
      apply mem_restrictWeightAtMost.mpr
      intro a ha
      have ha' : a = e := by simpa [Q,eq_comm] using ha
      subst a
      exact le_rfl
    have hx := poly (globalPointTranslation x y Q) (by
      intro a ha
      have hd : totalJetDegree a ≤ totalJetDegree e := tr jetDegreeWeight a ha
      have hi : fullDerivativeJetWeight a ≤ fullDerivativeJetWeight e := tr jetDerivativeWeight a ha
      have hj : joint a ≤ joint e := tr jointWeight a ha
      exact ⟨hd.trans (ht j),hi.trans ((hw j).trans (hW hd)),
        hj.trans ((hk j).trans (hK hd))⟩)
    convert hx using 1
    ext i
    simp only [SourceColumn.polynomial,e,Q,localConstraintCoordinatesAt,
      LinearMap.comp_apply,AlgHom.toLinearMap_apply]
    rw [← AlgHom.comp_apply,unscaledLocalSubstitution_comp_globalPointTranslation,add_zero,add_zero]
  rw [Matrix.rank_eq_finrank_span_cols]
  apply le_trans _ (rank_le_profile (F:=F) m V W K (chart (F:=F)) (readout m) (kills m))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact translated j

/-- A strict source surplus produces an actual received-curve certificate,
retaining all selected support restrictions and the explicit scalar height. -/
theorem certificate {J : Type} [Fintype J] {n A k D m V ℓ : ℕ}
    (W K : ℕ → ℕ) (hW : Antitone W) (hK : Antitone K)
    (dom : Fin n ↪ F) (received : Fin n → Polynomial F)
    (hreceived : ∀ i, (received i).natDegree ≤ ℓ)
    (cols : J → SourceColumn 3) (hinj : Function.Injective cols)
    (hdegree : ∀ j, totalJetDegree (cols j).exponent ≤ V)
    (hindex : ∀ j, fullDerivativeJetWeight (cols j).exponent ≤ W (totalJetDegree (cols j).exponent))
    (hjoint : ∀ j, joint (cols j).exponent ≤ K (totalJetDegree (cols j).exponent))
    (hweight : ∀ j, (cols j).exponent.weight (differentialWeight D) < m*A)
    (hkD : k ≤ D+1) (hs : n * profile m V W K < Fintype.card J) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k ℓ V 3
      (n * profile m V W K * (ℓ*V) / (Fintype.card J-n*profile m V W K)) dom received,
      ∀ e ∈ cert.Q.support, ∃ j, e = (cols j).exponent := by
  let φ := algebraMap (Polynomial F) (RatFunc F)
  have hstack : ((supportedLocalConstraintMatrix m (fun i => Polynomial.C (dom i))
      received cols).map φ).rank ≤ n*profile m V W K := by
    rw [rank_map_supportedLocalConstraintMatrix,localConstraintMatrix_map]
    apply (Matrix.rank_prod_rows_le_sum _).trans
    calc
      _ ≤ ∑ _ : Fin n, profile m V W K := by
        apply sum_le_sum
        intro i _
        exact local_rank m V W K hW hK cols (φ (Polynomial.C (dom i)))
          (φ (received i)) hdegree hindex hjoint
      _ = _ := by simp
  have hy (j : J) : (cols j).y₀ ≤ V := by
    have hh := hdegree j
    rw [SourceColumn.totalJetDegree_exponent] at hh
    omega
  exact TieredSeparantLists.exists_supported_certificate hkD dom received hreceived
    cols hinj hy hdegree hweight φ (RatFunc.algebraMap_injective F) hstack hs

/-- Exact source dimension with scalar cutoff `a + D*t < L`. -/
def sourceCount (D L V : ℕ) (W K : ℕ → ℕ) : ℕ :=
  ∑ t ∈ range (V+1), (band t 0 (W t) (K t)).card * (L-D*t)

/-- Explicitly indexed source columns; no search or rank oracle is hidden here. -/
abbrev SourceIndex (D L V : ℕ) (W K : ℕ → ℕ) :=
  Σ t : Fin (V+1), ↥(band t.val 0 (W t.val) (K t.val)) × Fin (L-D*t.val)

private def sourceColumn {D L V : ℕ} {W K : ℕ → ℕ}
    (j : SourceIndex D L V W K) : SourceColumn 3 :=
  ⟨j.2.2.val,j.2.1.val 0,![j.2.1.val 1,j.2.1.val 2,j.2.1.val 3]⟩

private theorem source_total {D L V : ℕ} {W K : ℕ → ℕ}
    (j : SourceIndex D L V W K) : totalJetDegree (sourceColumn j).exponent = j.1.val := by
  rw [SourceColumn.totalJetDegree_exponent,Fin.sum_univ_three]
  simpa [sourceColumn,Nat.add_assoc] using ((mem_band _ _ _ _ _).mp j.2.1.property).1

private theorem source_extract {D L V : ℕ} {W K : ℕ → ℕ}
    (j : SourceIndex D L V W K) : extract (sourceColumn j).exponent = j.2.1.val := by
  ext i
  fin_cases i <;> simp [extract,exponent,sourceColumn,SourceColumn.exponent,
    Fin.sum_univ_three,Finsupp.single_apply]

private theorem source_injective (D L V : ℕ) (W K : ℕ → ℕ) :
    Function.Injective (sourceColumn (D:=D) (L:=L) (V:=V) (W:=W) (K:=K)) := by
  intro a b hab
  have he : a.2.1.val = b.2.1.val := by
    rw [← source_extract a,← source_extract b,hab]
  have ht : a.1 = b.1 := by
    apply Fin.ext
    rw [← source_total a,← source_total b,hab]
  rcases a with ⟨t,e,x⟩
  rcases b with ⟨t',e',x'⟩
  dsimp only at ht
  subst t'
  have he' : e = e' := Subtype.ext he
  subst e'
  have hx : x = x' := Fin.ext (congrArg SourceColumn.x hab)
  subst x'
  rfl

theorem source_card (D L V : ℕ) (W K : ℕ → ℕ) :
    Fintype.card (SourceIndex D L V W K) = sourceCount D L V W K := by
  simp only [SourceIndex,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun t => (band t 0 (W t) (K t)).card*(L-D*t)) (V+1)

/-- Production-usable interpolation count: the two finite sums alone suffice.
The returned equation keeps both nonrectangular caps after all specializations. -/
theorem certificate_of_counts {n A k D L m V ℓ : ℕ}
    (W K : ℕ → ℕ) (hW : Antitone W) (hK : Antitone K)
    (dom : Fin n ↪ F) (received : Fin n → Polynomial F)
    (hreceived : ∀ i, (received i).natDegree ≤ ℓ) (hL : L ≤ m*A) (hkD : k ≤ D+1)
    (hs : n*profile m V W K < sourceCount D L V W K) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k ℓ V 3
      (n*profile m V W K*(ℓ*V)/(sourceCount D L V W K-n*profile m V W K)) dom received,
      ∀ e ∈ cert.Q.support, fullDerivativeJetWeight e ≤ W (totalJetDegree e) ∧
        joint e ≤ K (totalJetDegree e) := by
  let cols := sourceColumn (D:=D) (L:=L) (V:=V) (W:=W) (K:=K)
  have hi (j : SourceIndex D L V W K) :
      fullDerivativeJetWeight (cols j).exponent ≤ W (totalJetDegree (cols j).exponent) := by
    rw [weight_extract,source_extract,source_total]
    exact ((mem_band _ _ _ _ _).mp j.2.1.property).2.2.1
  have hj (j : SourceIndex D L V W K) :
      joint (cols j).exponent ≤ K (totalJetDegree (cols j).exponent) := by
    rw [source_total,joint_eq]
    simpa [cols,sourceColumn,SourceColumn.exponent,Fin.sum_univ_three,Finsupp.single_apply]
      using ((mem_band _ _ _ _ _).mp j.2.1.property).2.2.2
  have ht (j : SourceIndex D L V W K) : totalJetDegree (cols j).exponent ≤ V := by
    rw [source_total]
    exact Nat.le_of_lt_succ j.1.isLt
  have hw (j : SourceIndex D L V W K) :
      (cols j).exponent.weight (differentialWeight D) < m*A := by
    apply (weight_differentialWeight_le (Nat.lt_succ_self D) _).trans_lt
    rw [source_total,SourceColumn.exponent_none,Nat.succ_sub_one]
    have h := j.2.2.isLt
    change j.2.2.val + D*j.1.val < m*A
    omega
  have result := certificate W K hW hK dom received hreceived cols
    (source_injective D L V W K) ht hi hj hw hkD (by rwa [source_card])
  rw [source_card] at result
  obtain ⟨cert,hcert⟩ := result
  refine ⟨cert,?_⟩
  intro e he
  obtain ⟨j,rfl⟩ := hcert e he
  exact ⟨hi j,hj j⟩

#print axioms source_card
#print axioms certificate_of_counts
#print axioms certificate
#print axioms joint_eq
#print axioms local_rank
end
end ProximityGap.ThirdJointInterpolationRank
