/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PolynomialFlowCuts
import ArkLib.Research.ProximityGap.Frontier.WeightedFiberPricing
import ArkLib.Research.ProximityGap.Frontier.FiberCutIncidence

/-! # Agreement counts for polynomial differential systems

The proof adapts `WeightedPinnedFiniteMap`. A polynomial flow is parametrized
by its entire initial state, without a separant denominator or an initial
hypersurface price. Exact shifted-power lifts divide the incidence count by
the product of the state weights. The observed component must distinguish
the trajectories being counted.
-/
set_option autoImplicit false
namespace ProximityGap.PolynomialFlow
open MvPolynomial Finset WeightedPinnedTaylor ShiftedPowerLift
noncomputable section
variable {F σ : Type*} [Field F] [Fintype σ] {n A k : ℕ}

/-- Algebraically closed polynomial-flow count, with coordinate-degree guards
but no product-of-weights guard. -/
theorem count_closed [IsAlgClosed F]
    (V : σ → MvPolynomial (Option σ) F) (w : σ → ℕ) (c : ℕ)
    (hV : ∀ i, (V i).weightedTotalDegree (fun o : Option σ => o.elim 0 w) ≤ w i + c)
    (hw : ∀ i, 0 < w i) (hweights : ∀ i, (w i : F) ≠ 0) (i₀ : σ)
    (hcoord : ∀ i, (w i : ℚ) ≤ rate n A k (max (w i₀) c))
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ∀ j < k, (j.factorial : F) ≠ 0)
    (T : Finset (σ → Polynomial F))
    (hinj : Set.InjOn (fun z : σ → Polynomial F => z i₀) T)
    (hdeg : ∀ z ∈ T, (z i₀).degree < k)
    (hsol : ∀ z ∈ T, Trajectory V z)
    (hA : ∀ z ∈ T, A ≤ {j | (z i₀).eval (dom j) = y j}.ncard) :
    (T.card : ℚ) ≤ rate n A k (max (w i₀) c) ^ Fintype.card σ /
      (∏ i, w i : ℕ) := by
  classical
  obtain ⟨ξ, hξ⟩ := Infinite.exists_notMem_finset (univ.image dom)
  have hoff : ∀ j, dom j ≠ ξ := by
    intro j hj
    exact hξ (mem_image.mpr ⟨j, mem_univ _, hj⟩)
  let jets := T.image (fun z => fun i => (z i).eval ξ)
  have hcard : jets.card = T.card := by
    apply card_image_of_injOn
    intro z hz t ht he
    apply hinj hz ht
    exact component_eq_of_initial_eq ξ V (hsol z hz) (hsol t ht) i₀
      (hdeg z hz) (hdeg t ht) hchar he
  obtain ⟨γ, U, _, hU, hm, _⟩ := exists_finite_lift w hw hweights jets
  let π := powerMap w γ
  let f := fun i => (X i ^ w i + C (γ i) : MvPolynomial σ F)
  have hf : ∀ i, (f i).totalDegree ≤ w i := coordinate_degree_le w γ
  have hex : ∀ x ∈ U, ∃ z ∈ T, (fun i => (z i).eval ξ) = π x :=
    fun x hx => mem_image.mp ((hm x).mp hx)
  choose! z hmem hjet using hex
  let rel := fun x j => (z x i₀).eval (dom j) = y j
  let R := rate n A k (max (w i₀) c)
  have hR : 1 ≤ R := rate_one_le hk hkA hAn ((hw i₀).trans_le (le_max_left _ _))
  have ht : ∀ U' ⊆ U, (∃ x ∈ U', ∃ q ∈ U', π x ≠ π q) →
      LocalIncidence.LocalCuts rel A R U' := by
    intro U' hsub htwo
    apply local_tests ξ V w c hV i₀ f hf π (fun x p => eval_pullback w γ x p)
      dom y hoff hkA hAn hchar z U'
    · intro x hx
      exact ⟨hjet x (hsub hx), hdeg _ (hmem x (hsub hx)), hsol _ (hmem x (hsub hx))⟩
    · obtain ⟨x, hx, q, hq, hne⟩ := htwo
      refine ⟨x, hx, q, hq, ?_⟩
      intro he
      have hez := hinj (hmem x (hsub hx)) (hmem q (hsub hq)) he
      apply hne
      rw [← hjet x (hsub hx), ← hjet q (hsub hq), hez]
  have hbound := LocalIncidence.card_le_of_finite_map (P := ⊥) rel hR f
    (fun i => (Nat.cast_le.mpr (hf i)).trans (hcoord i))
    (coordinate_fiber_finite w hw γ) U (by simp [zeroLocus_bot])
    (fun x hx => hA _ (hmem x hx)) (by
      intro U' hsub htwo
      apply ht U' hsub
      simpa only [f, coordinate_evaluation] using htwo)
  rw [affineDegree_bot, natDegree_affineHilbertPolynomial_bot, one_mul,
    Nat.card_eq_fintype_card, hU, hcard, Nat.cast_mul] at hbound
  exact (le_div_iff₀ (by exact_mod_cast (prod_pos fun i _ => hw i) :
    (0 : ℚ) < (∏ i, w i : ℕ))).mpr hbound

omit [Fintype σ] in
/-- Base change preserves the polynomial system, including its independent variable. -/
theorem map_specialize {E : Type*} [Field E] (f : F →+* E)
    (z : σ → Polynomial F) (p : MvPolynomial (Option σ) F) :
    (aeval (state z) p).map f =
      aeval (state (fun i => (z i).map f)) (MvPolynomial.map f p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.map_mul, hp, MvPolynomial.map_X]
    cases i <;> simp [state]

omit [Fintype σ] in
theorem trajectory_map {E : Type*} [Field E] (f : F →+* E)
    (V : σ → MvPolynomial (Option σ) F) (z : σ → Polynomial F) (hz : Trajectory V z) :
    Trajectory (fun i => MvPolynomial.map f (V i)) (fun i => (z i).map f) := by
  intro i
  rw [Polynomial.derivative_map, hz i, map_specialize]

/-- Polynomial-flow agreement count over an arbitrary field. This theorem
counts actual polynomial trajectories and consumes no assumed incidence bound. -/
theorem count
    (V : σ → MvPolynomial (Option σ) F) (w : σ → ℕ) (c : ℕ)
    (hV : ∀ i, (V i).weightedTotalDegree (fun o : Option σ => o.elim 0 w) ≤ w i + c)
    (hw : ∀ i, 0 < w i) (hweights : ∀ i, (w i : F) ≠ 0) (i₀ : σ)
    (hcoord : ∀ i, (w i : ℚ) ≤ rate n A k (max (w i₀) c))
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ∀ j < k, (j.factorial : F) ≠ 0)
    (T : Finset (σ → Polynomial F))
    (hinj : Set.InjOn (fun z : σ → Polynomial F => z i₀) T)
    (hdeg : ∀ z ∈ T, (z i₀).degree < k)
    (hsol : ∀ z ∈ T, Trajectory V z)
    (hA : ∀ z ∈ T, A ≤ {j | (z i₀).eval (dom j) = y j}.ncard) :
    (T.card : ℚ) ≤ rate n A k (max (w i₀) c) ^ Fintype.card σ /
      (∏ i, w i : ℕ) := by
  classical
  let E := AlgebraicClosure F
  let f : F →+* E := algebraMap F E
  let lift : (σ → Polynomial F) → (σ → Polynomial E) := fun z i => (z i).map f
  let U := T.image lift
  let D := dom.trans ⟨f, f.injective⟩
  have hlinj : Function.Injective lift := by
    intro z t he
    funext i
    exact Polynomial.map_injective f f.injective (congrFun he i)
  have hV' (i : σ) : (MvPolynomial.map f (V i)).weightedTotalDegree
      (fun o : Option σ => o.elim 0 w) ≤ w i + c := by
    unfold weightedTotalDegree
    rw [MvPolynomial.support_map_of_injective _ f.injective]
    exact hV i
  have hweights' : ∀ i, (w i : E) ≠ 0 := by
    intro i he
    exact hweights i (f.injective (by simpa using he))
  have hchar' : ∀ j < k, (j.factorial : E) ≠ 0 := by
    intro j hj he
    exact hchar j hj (f.injective (by simpa using he))
  have hinj' : Set.InjOn (fun z : σ → Polynomial E => z i₀) U := by
    intro z hz t ht he
    obtain ⟨z, hzt, rfl⟩ := mem_image.mp hz
    obtain ⟨t, htt, rfl⟩ := mem_image.mp ht
    exact congrArg lift (hinj hzt htt (Polynomial.map_injective f f.injective he))
  have hdeg' : ∀ z ∈ U, (z i₀).degree < k := by
    intro z hz
    obtain ⟨z, hzt, rfl⟩ := mem_image.mp hz
    exact Polynomial.degree_map_le.trans_lt (hdeg z hzt)
  have hsol' : ∀ z ∈ U, Trajectory (fun i => MvPolynomial.map f (V i)) z := by
    intro z hz
    obtain ⟨z, hzt, rfl⟩ := mem_image.mp hz
    exact trajectory_map f V z (hsol z hzt)
  have hA' : ∀ z ∈ U, A ≤ {j | (z i₀).eval (D j) = f (y j)}.ncard := by
    intro z hz
    obtain ⟨z, hzt, rfl⟩ := mem_image.mp hz
    apply (hA z hzt).trans
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro j hj
    change ((z i₀).map f).eval (f (dom j)) = f (y j)
    rw [Polynomial.eval_map_apply, show (z i₀).eval (dom j) = y j from hj]
  have hb := count_closed (fun i => MvPolynomial.map f (V i)) w c hV' hw hweights' i₀
    hcoord D (fun j => f (y j)) hk hkA hAn hchar' U hinj' hdeg' hsol' hA'
  simpa only [U, card_image_of_injective T hlinj] using hb

#print axioms count_closed
#print axioms map_specialize
#print axioms trajectory_map
#print axioms count
end
end ProximityGap.PolynomialFlow
