/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedTaylor

/-! # Weighted evaluation cuts on finite families of lifted jets -/
set_option autoImplicit false
namespace ProximityGap.WeightedPinnedTaylor
open MvPolynomial PolynomialDifferential Finset
noncomputable section
variable {F : Type*} [Field F] {r k n A ν W C : ℕ}

/-- The density price per dimension. -/
def rate (n A k C : ℕ) : ℚ := ((k * n * C : ℕ) : ℚ) / A

theorem rate_one_le (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n) (hC : 0 < C) :
    1 ≤ rate n A k C := by
  unfold rate
  apply (le_div_iff₀ (by exact_mod_cast hk.trans_le hkA : (0 : ℚ) < A)).mpr
  rw [one_mul]
  exact_mod_cast hAn.trans ((Nat.le_mul_of_pos_left n hk).trans
    (Nat.le_mul_of_pos_right _ hC))

theorem short_price {a : ℕ} (ha : a < k) (hkA : k ≤ A) (hAn : A ≤ n) :
    (((n - a) * ((k - a) * C) : ℕ) : ℚ) ≤
      rate n A k C * ((A - a : ℕ) : ℚ) := by
  unfold rate
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast (by omega : 0 < A) : (0 : ℚ) < A)]
  have h := PinnedTaylor.shortened_incidence ha.le hkA hAn
  have h' : (n - a) * ((k - a) * C) * A ≤ k * n * C * (A - a) := by
    calc
      _ = (k - a) * (n - a) * A * C := by ring
      _ ≤ k * n * (A - a) * C := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  exact_mod_cast h'

/-- Each lifted jet represents a solution of the same equation. Two distinct
images ensure fewer than k sites are shared, even when the lift has nontrivial fibres.
The set of pinned sites is chosen using just these solutions. -/
theorem local_tests (ξ : F) (Q : DifferentialPolynomial F r) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W) (u b : ℕ)
    (hcost : u ≤ b + loss r u b ν W)
    {τ : Type*} (f : Fin (r + 1) → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ weight u b i)
    (π : (τ → F) → Fin (r + 1) → F)
    (hπ : ∀ x (P : MvPolynomial (Fin (r + 1)) F), aeval x (aeval f P) = aeval (π x) P)
    (dom : Fin n ↪ F) (y : Fin n → F) (hoff : ∀ i, dom i ≠ ξ)
    (hkA : k ≤ A) (hAn : A ≤ n)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (p : (τ → F) → Polynomial F) (T : Finset (τ → F))
    (hT : ∀ x ∈ T, polynomialJet (d := r) ξ (p x) = π x ∧ (p x).degree < k ∧
      differentialSpecialization Q (p x) = 0 ∧
      jetEvaluation (separant Q (Fin.last r)) ξ (π x) ≠ 0)
    (htwo : ∃ x ∈ T, ∃ z ∈ T, π x ≠ π z) :
    LocalIncidence.LocalCuts (fun x i => (p x).eval (dom i) = y i)
      A (rate n A k (cost r u b ν W)) T := by
  classical
  let pins := univ.filter fun i => ∀ x ∈ T, (p x).eval (dom i) = y i
  have hpin (x) (hx : x ∈ T) (i) (hi : i ∈ pins) :
      (p x).eval (dom i) = y i := (mem_filter.mp hi).2 x hx
  have hu : pins.card < k := by
    obtain ⟨x, hx, z, hz, hne⟩ := htwo
    by_contra! h
    have heq : p x = p z := Polynomial.eq_of_degree_sub_lt_of_eval_index_eq
      pins dom.injective.injOn ((Polynomial.degree_sub_le _ _).trans_lt
        ((max_lt (hT x hx).2.1 (hT z hz).2.1).trans_le (Nat.cast_le.mpr h)))
      (fun i hi => (hpin x hx i hi).trans (hpin z hz i hi).symm)
    exact hne ((hT x hx).1.symm.trans ((congrArg (polynomialJet (d := r) ξ) heq).trans
      (hT z hz).1))
  let s := pins.image dom
  have hs : s.card = pins.card := card_image_of_injective pins dom.injective
  have hout : ξ ∉ s := by
    rintro h
    obtain ⟨i, _, he⟩ := mem_image.mp h
    exact hoff i he
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let vals : s → F := fun z => y (Function.invFun dom z.val)
  have hval (x) (hx : x ∈ T) (z : s) : (p x).eval z.val = vals z := by
    obtain ⟨i, hi, he⟩ := mem_image.mp z.property
    unfold vals
    rw [← he, Function.leftInverse_invFun dom.injective i]
    exact hpin x hx i hi
  choose w c happ using fun i => PinnedTaylor.eval_affine k hout (dom i) vals
  refine ⟨pins, (k - s.card) * cost r u b ν W, fun i =>
    aeval f (PinnedJetCuts.cut ξ Q (k - s.card) (w i) (c i - y i)),
    hu.trans_le hkA, ?_, ?_⟩
  · rw [hs, Fintype.card_fin]
    exact short_price hu hkA hAn
  intro i hi
  refine ⟨cut_degree ξ Q hd hw u b hcost _ _ f hf, ?_, ?_⟩
  · by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  intro x hx
  obtain ⟨hjet, hdeg, hsol, hsep⟩ := hT x hx
  have hsep' : jetEvaluation (separant Q (Fin.last r)) ξ (polynomialJet ξ (p x)) ≠ 0 :=
    hjet.symm ▸ hsep
  have he := PinnedJetCuts.eval_cut ξ Q (p x) hsol hsep' hbin
    (Nat.sub_le k s.card) (w i) (c i - y i)
  rw [hjet] at he
  change (p x).eval (dom i) = y i ↔ _
  rw [hπ, he, happ i (p x) hdeg (hval x hx), ← add_sub_assoc, sub_eq_zero]

#print axioms local_tests
end
end ProximityGap.WeightedPinnedTaylor
