/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PolynomialFlowTaylor

/-! # Pinned evaluation cuts for polynomial flows

The pin selection and short-incidence argument adapt `WeightedPinnedTests`.
The coefficient polynomials have no denominator, and one coefficient costs
`max (w i) c` when the vector field raises grade by c.
-/
set_option autoImplicit false
namespace ProximityGap.PolynomialFlow
open MvPolynomial Finset WeightedPinnedTaylor
noncomputable section
variable {F σ τ : Type*} [Field F] [Fintype σ] {n A k : ℕ}

def cut (ξ : F) (V : σ → MvPolynomial (Option σ) F) (i : σ)
    (l : ℕ) (a : Fin l → F) (d : F) : MvPolynomial σ F :=
  (∑ j, C (a j) * chart ξ V i j.val) + C d

theorem cut_degree (ξ : F) (V : σ → MvPolynomial (Option σ) F)
    (w : σ → ℕ) (c : ℕ)
    (hV : ∀ i, (V i).weightedTotalDegree (fun o : Option σ => o.elim 0 w) ≤ w i + c)
    (i : σ) {l : ℕ} (a : Fin l → F) (d : F)
    (f : σ → MvPolynomial τ F) (hf : ∀ j, (f j).totalDegree ≤ w j) :
    (aeval f (cut ξ V i l a d)).totalDegree ≤ l * max (w i) c := by
  unfold cut
  rw [map_add, map_sum, aeval_C, MvPolynomial.algebraMap_eq]
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro j _
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    have hp : (aeval f (chart ξ V i j.val)).totalDegree ≤
        (chart ξ V i j.val).weightedTotalDegree w := by
      rw [← weightedTotalDegree_one]
      apply weightedTotalDegree_aeval_le_of_le
      simpa only [weightedTotalDegree_one] using hf
    apply (hp.trans (chart_degree ξ V w c hV i j.val)).trans
    calc
      w i + j.val * c ≤ max (w i) c + j.val * max (w i) c :=
        Nat.add_le_add (le_max_left _ _) (Nat.mul_le_mul_left _ (le_max_right _ _))
      _ = (j.val + 1) * max (w i) c := by ring
      _ ≤ l * max (w i) c := Nat.mul_le_mul_right _ j.isLt
  · simp

theorem eval_cut (ξ : F) (V : σ → MvPolynomial (Option σ) F)
    (z : σ → Polynomial F) (hz : Trajectory V z) (i : σ)
    (hchar : ∀ j < k, (j.factorial : F) ≠ 0)
    {l : ℕ} (hl : l ≤ k) (a : Fin l → F) (d : F) :
    aeval (fun j => (z j).eval ξ) (cut ξ V i l a d) =
      (∑ j : Fin l, a j * (Polynomial.taylor ξ (z i)).coeff j.val) + d := by
  unfold cut
  simp only [map_add, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [eval_chart ξ V z hz i j.val (hchar j.val (j.isLt.trans_le hl))]

/-- Short evaluation tests on an arbitrary lifted family of polynomial trajectories. -/
theorem local_tests (ξ : F) (V : σ → MvPolynomial (Option σ) F)
    (w : σ → ℕ) (c : ℕ)
    (hV : ∀ i, (V i).weightedTotalDegree (fun o : Option σ => o.elim 0 w) ≤ w i + c)
    (i₀ : σ) (f : σ → MvPolynomial τ F) (hf : ∀ j, (f j).totalDegree ≤ w j)
    (π : (τ → F) → σ → F)
    (hπ : ∀ x (p : MvPolynomial σ F), aeval x (aeval f p) = aeval (π x) p)
    (dom : Fin n ↪ F) (y : Fin n → F) (hoff : ∀ i, dom i ≠ ξ)
    (hkA : k ≤ A) (hAn : A ≤ n) (hchar : ∀ j < k, (j.factorial : F) ≠ 0)
    (z : (τ → F) → σ → Polynomial F) (T : Finset (τ → F))
    (hT : ∀ x ∈ T, (fun j => (z x j).eval ξ) = π x ∧
      (z x i₀).degree < k ∧ Trajectory V (z x))
    (htwo : ∃ x ∈ T, ∃ q ∈ T, z x i₀ ≠ z q i₀) :
    LocalIncidence.LocalCuts (fun x j => (z x i₀).eval (dom j) = y j)
      A (rate n A k (max (w i₀) c)) T := by
  classical
  let pins := univ.filter fun j => ∀ x ∈ T, (z x i₀).eval (dom j) = y j
  have hpin (x) (hx : x ∈ T) (j) (hj : j ∈ pins) :
      (z x i₀).eval (dom j) = y j := (mem_filter.mp hj).2 x hx
  have hu : pins.card < k := by
    obtain ⟨x, hx, q, hq, hne⟩ := htwo
    by_contra! h
    apply hne
    exact Polynomial.eq_of_degree_sub_lt_of_eval_index_eq
      pins dom.injective.injOn ((Polynomial.degree_sub_le _ _).trans_lt
        ((max_lt (hT x hx).2.1 (hT q hq).2.1).trans_le (Nat.cast_le.mpr h)))
      (fun j hj => (hpin x hx j hj).trans (hpin q hq j hj).symm)
  let s := pins.image dom
  have hs : s.card = pins.card := card_image_of_injective pins dom.injective
  have hout : ξ ∉ s := by
    rintro h
    obtain ⟨j, _, he⟩ := mem_image.mp h
    exact hoff j he
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let vals : s → F := fun t => y (Function.invFun dom t.val)
  have hval (x) (hx : x ∈ T) (t : s) : (z x i₀).eval t.val = vals t := by
    obtain ⟨j, hj, he⟩ := mem_image.mp t.property
    unfold vals
    rw [← he, Function.leftInverse_invFun dom.injective j]
    exact hpin x hx j hj
  choose a d happ using fun j => PinnedTaylor.eval_affine k hout (dom j) vals
  refine ⟨pins, (k - s.card) * max (w i₀) c, fun j =>
    aeval f (cut ξ V i₀ (k - s.card) (a j) (d j - y j)), hu.trans_le hkA, ?_, ?_⟩
  · rw [hs, Fintype.card_fin]
    exact short_price hu hkA hAn
  intro j hj
  refine ⟨cut_degree ξ V w c hV i₀ _ _ f hf, ?_, ?_⟩
  · by_contra! h
    exact hj (mem_filter.mpr ⟨mem_univ _, h⟩)
  intro x hx
  obtain ⟨hjet, hdeg, hsol⟩ := hT x hx
  have he := eval_cut ξ V (z x) hsol i₀ hchar (Nat.sub_le k s.card) (a j) (d j - y j)
  rw [hjet] at he
  change (z x i₀).eval (dom j) = y j ↔ _
  rw [hπ, he, happ j (z x i₀) hdeg (hval x hx), ← add_sub_assoc, sub_eq_zero]

#print axioms cut_degree
#print axioms eval_cut
#print axioms local_tests
end
end ProximityGap.PolynomialFlow
