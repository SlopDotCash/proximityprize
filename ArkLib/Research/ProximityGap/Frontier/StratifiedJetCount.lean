/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.StratifiedPolarIncidence
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedCount

/-! # Counting all nonterminal derivative strata with one degree budget

The weighted lift and pinned local tests follow `WeightedPinnedCount`.
The new ingredient is a shared hypersurface budget for all derivative charts.
The terminal derivative-zero family is excluded explicitly and can be counted
using the nonzero lower-order derivative descent; no resultant is required.
-/
set_option autoImplicit false
namespace ProximityGap.StratifiedJetCount
open MvPolynomial PolynomialDifferential Finset
open ReedSolomon ReedSolomon.HiddenDerivative ShiftedPowerLift WeightedPinnedTaylor
noncomputable section
variable {F : Type*} [Field F] {r k n A ν W u b : ℕ}

/-- One centre preserves all specialization zero tests in a finite derivative
family, separates the listed polynomial values, and avoids the evaluation grid. -/
theorem separating_center [Infinite F] (H : ℕ → DifferentialPolynomial F r) (c : ℕ)
    (dom : Fin n ↪ F) (T : Finset (Polynomial F)) :
    ∃ ξ : F, (∀ i, dom i ≠ ξ) ∧
      (∀ i ≤ c, ∀ P ∈ T,
        (differentialSpecialization (H i) P).eval ξ = 0 ↔
          differentialSpecialization (H i) P = 0) ∧
      Set.InjOn (polynomialJet (d := r) ξ) (T : Set (Polynomial F)) := by
  classical
  let specs := (range (c + 1)).biUnion fun i => T.image (differentialSpecialization (H i))
  let diffs := (T ×ˢ T).image fun p => p.1 - p.2
  let grid := univ.image fun i => Polynomial.X - Polynomial.C (dom i)
  let tests := (specs ∪ diffs ∪ grid).filter (· ≠ 0)
  obtain ⟨ξ, hξ⟩ := Polynomial.exists_forall_eval_ne_zero tests id
    (fun q hq => (mem_filter.mp hq).2)
  refine ⟨ξ, ?_, ?_, ?_⟩
  · intro i hi
    have hmem : Polynomial.X - Polynomial.C (dom i) ∈ tests := by
      exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ i)),
        Polynomial.X_sub_C_ne_zero _⟩
    have hz := hξ _ hmem
    simp [hi] at hz
  · intro i hi P hP
    constructor
    · intro hz
      by_contra hn
      have hm : differentialSpecialization (H i) P ∈ tests := mem_filter.mpr
        ⟨mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
          ⟨i, mem_range.mpr (by omega), mem_image_of_mem _ hP⟩)), hn⟩
      exact hξ _ hm hz
    · intro hz
      rw [hz, Polynomial.eval_zero]
  · intro P hP Q hQ he
    by_contra hn
    have hm : P - Q ∈ tests := mem_filter.mpr
      ⟨mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(P,Q), mem_product.mpr ⟨hP,hQ⟩, rfl⟩)), sub_ne_zero.mpr hn⟩
    have he0 := congrFun he (0 : Fin (r + 1))
    have heval : P.eval ξ = Q.eval ξ := by
      simpa [polynomialJet, Polynomial.hasseJet] using he0
    exact hξ _ hm (by simpa only [id_eq, Polynomial.eval_sub, heval, sub_self])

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
    (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W)
    (hu : 0 < u) (hcost : u ≤ b + loss r u b ν W)
    (hchar : ∀ i : Fin (r + 1), (weight u b i : F) ≠ 0)
    (hM : (multiplicity r u b : ℚ) ≤ rate n A k (cost r u b ν W))
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (c : ℕ) (T : Finset (Polynomial F))
    (hdeg : ∀ P ∈ T, P.degree < k)
    (hsol : ∀ P ∈ T, differentialSpecialization Q P = 0)
    (htail : ∀ P ∈ T,
      differentialSpecialization (jetDerivative Q (Fin.last r) c) P ≠ 0)
    (hA : ∀ P ∈ T, A ≤ {i | P.eval (dom i) = y i}.ncard) :
    (T.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight u b)) : ℚ) *
      StratifiedPolarIncidence.price (rate n A k (cost r u b ν W))
        (loss r u b ν W) r / multiplicity r u b := by
  classical
  let H := fun i => jetDerivative Q (Fin.last r) i
  have hdi (i) : jetTotalDegree (H i) ≤ ν :=
    ((jetTotalDegree_jetDerivative_le_sub Q (Fin.last r) i).trans (Nat.sub_le _ _)).trans hd
  have hwi (i) : (H i).weightedTotalDegree (indexWeight (r + 1)) ≤ W :=
    (iterate_weight_le Q _ i).trans hw
  obtain ⟨ξ, hoff, hξ, hinj⟩ := separating_center H c dom T
  let J := T.image (polynomialJet (d := r) ξ)
  have hcard : J.card = T.card := card_image_iff.mpr hinj
  let R := rate n A k (cost r u b ν W)
  let E := loss r u b ν W
  have hR : 1 ≤ R := rate_one_le hk hkA hAn (hu.trans_le (le_max_left _ _))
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
  let w : Fin (r + 1) → ℕ := weight u b
  have hwpos : ∀ i, 0 < w i := fun i => Nat.add_pos_left hu _
  obtain ⟨γ, U, _, hU, hm, hfib⟩ := exists_finite_lift w hwpos hchar J
  let π := powerMap w γ
  let g := pullback w γ (initialJetEquation ξ Q)
  let selectors : Fin c → MvPolynomial (Fin (r + 1)) F :=
    fun i => pullback w γ (initialJetSeparant ξ (H i.val))
  let f := fun i => (X i ^ w i + C (γ i) : MvPolynomial (Fin (r + 1)) F)
  have hf : ∀ i, (f i).totalDegree ≤ w i := by
    intro i
    apply (totalDegree_add _ _).trans
    apply max_le <;> simp
  have hselector : ∀ i, (selectors i).totalDegree ≤ E := fun i =>
    (totalDegree_pullback_le w γ _).trans (sep ξ (H i.val) (hdi _) (hwi _) u b)
  have hg : g ≠ 0 := by
    intro he
    have hzero := pullback_injective w hwpos γ (he.trans (map_zero (pullback w γ)).symm)
    have hz := initial_zero_iterate ξ Q hzero c
    have hv : (differentialSpecialization (H c) P₀).eval ξ = 0 := by
      rw [eval_differentialSpecialization, ← aeval_initialJetEquation, hz, map_zero]
    exact htail P₀ hP₀ ((hξ c le_rfl P₀ hP₀).mp hv)
  have hdeg_g : g.totalDegree ≤ Q.weightedTotalDegree (jetWeight u b) :=
    (totalDegree_pullback_le w γ _).trans (initial ξ Q u b)
  have hex : ∀ x ∈ U, ∃ p ∈ T, polynomialJet (d := r) ξ p = π x :=
    fun x hx => mem_image.mp ((hm x).mp hx)
  choose! p hmem hjet using hex
  have heval (i : Fin c) (x) (hx : x ∈ U) :
      aeval x (selectors i) = (differentialSpecialization (H (i.val + 1)) (p x)).eval ξ := by
    have he : aeval x (selectors i) = aeval (π x) (initialJetSeparant ξ (H i.val)) :=
      eval_pullback w γ x _
    rw [he, aeval_initialJetSeparant, ← hjet x hx, ← eval_differentialSpecialization]
    simp only [H, jetDerivative_succ]
  have hzero : ∀ x ∈ U, aeval x g = 0 := by
    intro x hx
    have he : aeval x g = aeval (π x) (initialJetEquation ξ Q) := eval_pullback w γ x _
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
    have hv' : multiplicity r u b < V.card := by exact_mod_cast hM.trans_lt hv
    have htwo : ∃ x ∈ V, ∃ z ∈ V, π x ≠ π z := by
      obtain ⟨x, hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hv')
      refine ⟨x, hx, ?_⟩
      by_contra! he
      have hs : V ⊆ U.filter (fun z => π z = π x) := by
        intro z hz
        exact mem_filter.mpr ⟨hV hz, (he z hz).symm⟩
      have hb := (card_le_card hs).trans (hfib (π x) ((hm x).mp (hV hx))).le
      exact hv'.not_ge hb
    refine local_tests ξ (H i.val) (hdi _) (hwi _) u b hcost f hf π
      (fun x P => eval_pullback w γ x P) dom y hoff hkA hAn hbin p V ?_ htwo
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
        eval_pullback w γ x _
      rw [he', aeval_initialJetSeparant] at he
      exact he
  have hb := StratifiedPolarIncidence.hypersurface_card_le rel hR selectors hselector
    U g hg hzero hcover (fun x hx => hA _ (hmem x hx)) ht
  rw [Nat.card_fin, Nat.add_sub_cancel, hU, hcard, Nat.cast_mul] at hb
  apply (le_div_iff₀ (by exact_mod_cast multiplicity_pos r b hu :
    (0 : ℚ) < multiplicity r u b)).mpr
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
    (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W)
    (hu : 0 < u) (hcost : u ≤ b + loss r u b ν W)
    (hchar : ∀ i : Fin (r + 1), (weight u b i : F) ≠ 0)
    (hM : (multiplicity r u b : ℚ) ≤ rate n A k (cost r u b ν W))
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (c : ℕ) (S : Finset (Polynomial F))
    (hdeg : ∀ P ∈ S, P.degree < k)
    (hsol : ∀ P ∈ S, differentialSpecialization Q P = 0)
    (htail : ∀ P ∈ S,
      differentialSpecialization (jetDerivative Q (Fin.last r) c) P ≠ 0)
    (hA : ∀ P ∈ S, A ≤ {i | P.eval (dom i) = y i}.ncard) :
    (S.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight u b)) : ℚ) *
      StratifiedPolarIncidence.price (rate n A k (cost r u b ν W))
        (loss r u b ν W) r / multiplicity r u b := by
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
  have hchar' : ∀ i : Fin (r + 1), (weight u b i : K) ≠ 0 := by
    intro i hi
    exact hchar i (f.injective (by simpa using hi))
  have hbound := nonterminal_closed (MvPolynomial.map f Q)
    ((jetTotalDegree_map_eq f.injective Q).le.trans hd) ((he _).le.trans hw)
    hu hcost hchar' hM D (fun i => f (y i)) hk hkA hAn hb c T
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

#print axioms separating_center
#print axioms iterate_weight_le
#print axioms initial_zero_iterate
#print axioms nonterminal_closed
#print axioms map_iterate
#print axioms nonterminal
end
end ProximityGap.StratifiedJetCount
