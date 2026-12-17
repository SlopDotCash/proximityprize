/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.StratifiedPolarIncidence
import ArkLib.Research.ProximityGap.Frontier.SparseWeightTaylor
import ArkLib.Research.ProximityGap.Frontier.StratifiedJetCount

/-! # Shared derivative strata with non-affine jet weights

Adapted from `StratifiedJetCount` (Proximity Prize Contributors).
The weighted lift and pinned local tests use `SparseWeightTaylor`.
The new ingredient is a shared hypersurface budget for all derivative charts.
The terminal derivative-zero family is excluded explicitly and can be counted
using the nonzero lower-order derivative descent; no resultant is required.
-/
set_option autoImplicit false
namespace ProximityGap.SparseStratifiedCount
open MvPolynomial PolynomialDifferential Finset
open ReedSolomon ReedSolomon.HiddenDerivative ShiftedPowerLift
open WeightedPinnedTaylor (rate rate_one_le)
open SparseWeightTaylor
noncomputable section
variable {F : Type*} [Field F] {r k n A J b : ℕ} {w : ℕ → ℕ}

/-- Exact sheet count of the finite shifted-power lift. -/
def multiplicity (r : ℕ) (w : ℕ → ℕ) : ℕ := ∏ i : Fin (r + 1), w i

theorem multiplicity_pos (r : ℕ) {w : ℕ → ℕ} (hw : ∀ i, 0 < w i) :
    0 < multiplicity r w := Finset.prod_pos (fun i _ => hw i)

private theorem iterate_weight_le (Q : DifferentialPolynomial F r)
    (w : JetVariable r → ℕ) (i : ℕ) :
    weightedTotalDegree w (jetDerivative Q (Fin.last r) i) ≤ weightedTotalDegree w Q := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [jetDerivative_succ]
    exact (weightedTotalDegree_pderiv_le w (some (Fin.last r)) _).trans ih

private theorem initial_zero_iterate (ξ : F) (Q : DifferentialPolynomial F r)
    (hQ : initialJetEquation ξ Q = 0) (i : ℕ) :
    initialJetEquation ξ (jetDerivative Q (Fin.last r) i) = 0 := by
  induction i with
  | zero => exact hQ
  | succ i ih =>
    rw [jetDerivative_succ, ← pderiv_initialJetEquation, ih, map_zero]

/-- All solutions on which the `c`-th derivative is nonzero share one
hypersurface budget. No irreducibility or resultant assumption is used.
The equation and every derivative may depend on the independent variable. -/
theorem nonterminal_closed [IsAlgClosed F] (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight w) ≤ J)
    (hpos : ∀ i, 0 < w i) (htrans : Transport w r b)
    (hcost : w 0 ≤ b + loss r J w)
    (hchar : ∀ i : Fin (r + 1), (weight w i : F) ≠ 0)
    (hM : (multiplicity r w : ℚ) ≤ rate n A k (cost r b J w))
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (c : ℕ) (T : Finset (Polynomial F))
    (hdeg : ∀ P ∈ T, P.degree < k)
    (hsol : ∀ P ∈ T, differentialSpecialization Q P = 0)
    (htail : ∀ P ∈ T,
      differentialSpecialization (jetDerivative Q (Fin.last r) c) P ≠ 0)
    (hA : ∀ P ∈ T, A ≤ {i | P.eval (dom i) = y i}.ncard) :
    (T.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight w)) : ℚ) *
      StratifiedPolarIncidence.price (rate n A k (cost r b J w))
        (loss r J w) r / multiplicity r w := by
  classical
  let H := fun i => jetDerivative Q (Fin.last r) i
  have hJi (i) : (H i).weightedTotalDegree (jetWeight w) ≤ J :=
    (iterate_weight_le Q _ i).trans hJ
  obtain ⟨ξ, hoff, hξ, hinj⟩ := StratifiedJetCount.separating_center H c dom T
  let jets := T.image (polynomialJet (d := r) ξ)
  have hcard : jets.card = T.card := card_image_iff.mpr hinj
  let R := rate n A k (cost r b J w)
  let E := loss r J w
  have hR : 1 ≤ R := rate_one_le hk hkA hAn ((hpos 0).trans_le (le_max_left _ _))
  have hp := StratifiedPolarIncidence.price_nonneg (zero_le_one.trans hR)
    (Nat.cast_nonneg E) r
  by_cases hn : T.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) (Nat.cast_nonneg _)
  obtain ⟨P₀, hP₀⟩ := hn
  have hc : 0 < c := by
    by_contra hc
    have he : c = 0 := by omega
    exact htail P₀ hP₀ (by simpa [he] using hsol P₀ hP₀)
  let last : Fin c := ⟨c - 1, by omega⟩
  have hlast : last.val + 1 = c := by dsimp [last]; omega
  let wt : Fin (r + 1) → ℕ := weight w
  have hwpos : ∀ i, 0 < wt i := fun i => hpos i
  obtain ⟨γ, U, _, hU, hm, hfib⟩ := exists_finite_lift wt hwpos hchar jets
  let π := powerMap wt γ
  let g := pullback wt γ (initialJetEquation ξ Q)
  let selectors : Fin c → MvPolynomial (Fin (r + 1)) F :=
    fun i => pullback wt γ (initialJetSeparant ξ (H i.val))
  let f := fun i => (X i ^ wt i + C (γ i) : MvPolynomial (Fin (r + 1)) F)
  have hf : ∀ i, (f i).totalDegree ≤ wt i := by
    intro i
    apply (totalDegree_add _ _).trans
    apply max_le <;> simp
  have hselector : ∀ i, (selectors i).totalDegree ≤ E := fun i =>
    (totalDegree_pullback_le wt γ _).trans (SparseWeightTaylor.sep ξ (H i.val) (hJi _))
  have hg : g ≠ 0 := by
    intro he
    have hzero := pullback_injective wt hwpos γ (he.trans (map_zero (pullback wt γ)).symm)
    have hz := initial_zero_iterate ξ Q hzero c
    have hv : (differentialSpecialization (H c) P₀).eval ξ = 0 := by
      rw [eval_differentialSpecialization, ← aeval_initialJetEquation, hz, map_zero]
    exact htail P₀ hP₀ ((hξ c le_rfl P₀ hP₀).mp hv)
  have hdeg_g : g.totalDegree ≤ Q.weightedTotalDegree (jetWeight w) :=
    (totalDegree_pullback_le wt γ _).trans (SparseWeightTaylor.initial ξ Q)
  have hex : ∀ x ∈ U, ∃ p ∈ T, polynomialJet (d := r) ξ p = π x :=
    fun x hx => mem_image.mp ((hm x).mp hx)
  choose! p hmem hjet using hex
  have heval (i : Fin c) (x) (hx : x ∈ U) :
      aeval x (selectors i) = (differentialSpecialization (H (i.val + 1)) (p x)).eval ξ := by
    have he : aeval x (selectors i) = aeval (π x) (initialJetSeparant ξ (H i.val)) :=
      eval_pullback wt γ x _
    rw [he, aeval_initialJetSeparant, ← hjet x hx, ← eval_differentialSpecialization]
    simp only [H, jetDerivative_succ]
  have hzero : ∀ x ∈ U, aeval x g = 0 := by
    intro x hx
    have he : aeval x g = aeval (π x) (initialJetEquation ξ Q) := eval_pullback wt γ x _
    rw [he, ← hjet x hx]
    exact aeval_initialJetEquation_polynomialJet ξ Q (p x) (hsol _ (hmem x hx))
  have hcover : ∀ x ∈ U, ∃ i, aeval x (selectors i) ≠ 0 := by
    intro x hx
    refine ⟨last, ?_⟩
    rw [heval last x hx, hlast]
    exact fun hz => htail (p x) (hmem x hx) ((hξ c le_rfl _ (hmem x hx)).mp hz)
  let rel := fun x i => (p x).eval (dom i) = y i
  have ht : ∀ i V, V ⊆ U → (∀ x ∈ V, StratifiedPolarIncidence.stratum selectors i x) →
      R < (V.card : ℚ) → LocalIncidence.LocalCuts rel A R V := by
    intro i V hV hstr hv
    have hv' : multiplicity r w < V.card := by exact_mod_cast hM.trans_lt hv
    have htwo : ∃ x ∈ V, ∃ z ∈ V, π x ≠ π z := by
      obtain ⟨x, hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hv')
      refine ⟨x, hx, ?_⟩
      by_contra! he
      have hs : V ⊆ U.filter (fun z => π z = π x) := by
        intro z hz
        exact mem_filter.mpr ⟨hV hz, (he z hz).symm⟩
      have hb := (card_le_card hs).trans (hfib (π x) ((hm x).mp (hV hx))).le
      exact hv'.not_ge hb
    refine SparseWeightTaylor.local_tests ξ (H i.val) (hJi _) htrans hcost f hf π
      (fun x P => eval_pullback wt γ x P) dom y hoff hkA hAn hbin p V ?_ htwo
    intro x hx
    have hpx := hmem x (hV hx)
    refine ⟨hjet x (hV hx), hdeg _ hpx, ?_, ?_⟩
    · by_cases hi : i.val = 0
      · simpa [H, hi] using hsol _ hpx
      let j : Fin c := ⟨i.val - 1, by omega⟩
      have hj : j < i := by dsimp [j]; exact Nat.sub_lt (Nat.pos_of_ne_zero hi) (by decide)
      have he := (hstr x hx).1 j hj
      rw [heval j x (hV hx)] at he
      have hjval : j.val + 1 = i.val := by dsimp [j]; omega
      rw [hjval] at he
      exact (hξ i.val (by omega) _ hpx).mp he
    · have he := (hstr x hx).2
      have he' : aeval x (selectors i) = aeval (π x) (initialJetSeparant ξ (H i.val)) :=
        eval_pullback wt γ x _
      rw [he', aeval_initialJetSeparant] at he
      exact he
  have hb := StratifiedPolarIncidence.hypersurface_card_le rel hR selectors hselector
    U g hg hzero hcover (fun x hx => hA _ (hmem x hx)) ht
  rw [Nat.card_fin, Nat.add_sub_cancel, hU, hcard, Nat.cast_mul] at hb
  apply (le_div_iff₀ (by exact_mod_cast multiplicity_pos r hpos :
    (0 : ℚ) < multiplicity r w)).mpr
  exact hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg_g) hp)

private theorem map_iterate {K : Type*} [Field K] (f : F →+* K)
    (Q : DifferentialPolynomial F r) (c : ℕ) :
    MvPolynomial.map f (jetDerivative Q (Fin.last r) c) =
      jetDerivative (MvPolynomial.map f Q) (Fin.last r) c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [jetDerivative_succ, map_separant, ih, jetDerivative_succ]

/-- The shared derivative-chart count over any field, using injective base change.
This counts actual polynomial solutions and agreements, without a geometric input. -/
theorem nonterminal (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight w) ≤ J)
    (hpos : ∀ i, 0 < w i) (htrans : Transport w r b)
    (hcost : w 0 ≤ b + loss r J w)
    (hchar : ∀ i : Fin (r + 1), (weight w i : F) ≠ 0)
    (hM : (multiplicity r w : ℚ) ≤ rate n A k (cost r b J w))
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (c : ℕ) (S : Finset (Polynomial F))
    (hdeg : ∀ P ∈ S, P.degree < k)
    (hsol : ∀ P ∈ S, differentialSpecialization Q P = 0)
    (htail : ∀ P ∈ S,
      differentialSpecialization (jetDerivative Q (Fin.last r) c) P ≠ 0)
    (hA : ∀ P ∈ S, A ≤ {i | P.eval (dom i) = y i}.ncard) :
    (S.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight w)) : ℚ) *
      StratifiedPolarIncidence.price (rate n A k (cost r b J w))
        (loss r J w) r / multiplicity r w := by
  classical
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  let D := dom.trans ⟨f, f.injective⟩
  let T := S.image (Polynomial.map f)
  have hb : ∀ i, r < i → i < k → (i.choose r : K) ≠ 0 := by
    intro i hri hik hz
    exact hbin i hri hik (f.injective (by simpa using hz))
  have he (w : JetVariable r → ℕ) :
      (MvPolynomial.map f Q).weightedTotalDegree w = Q.weightedTotalDegree w := by
    unfold weightedTotalDegree
    rw [MvPolynomial.support_map_of_injective Q f.injective]
  have hchar' : ∀ i : Fin (r + 1), (weight w i : K) ≠ 0 := by
    intro i hi
    exact hchar i (f.injective (by simpa using hi))
  have hbound := nonterminal_closed (MvPolynomial.map f Q)
    ((he _).le.trans hJ)
    hpos htrans hcost hchar' hM D (fun i => f (y i)) hk hkA hAn hb c T
    (by
      intro P hP
      obtain ⟨P, hp, rfl⟩ := mem_image.mp hP
      exact Polynomial.degree_map_le.trans_lt (hdeg P hp))
    (by
      intro P hP
      obtain ⟨P, hp, rfl⟩ := mem_image.mp hP
      rw [← map_differentialSpecialization, hsol P hp, Polynomial.map_zero])
    (by
      intro P hP
      obtain ⟨P, hp, rfl⟩ := mem_image.mp hP
      rw [← map_iterate]
      exact (map_differentialSpecialization_ne_zero_iff f.injective _ P).mpr (htail P hp))
    (by
      intro P hP
      obtain ⟨P, hp, rfl⟩ := mem_image.mp hP
      apply (hA P hp).trans
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro i hi
      change (P.map f).eval (f (dom i)) = f (y i)
      rw [Polynomial.eval_map_apply, show P.eval (dom i) = y i from hi])
  simpa only [T, card_image_of_injective _ (Polynomial.map_injective f f.injective), he]
    using hbound

#print axioms multiplicity_pos
#print axioms iterate_weight_le
#print axioms initial_zero_iterate
#print axioms nonterminal_closed
#print axioms map_iterate
#print axioms nonterminal
end
end ProximityGap.SparseStratifiedCount
