/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedLocalTests
import ArkLib.Data.Polynomial.Differential.TaylorChartAlgebra
import ArkLib.Data.Polynomial.Differential.RationalTaylorBidegree
import ArkLib.Data.Polynomial.Differential.BaseChange
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaIncidence

/-! # Pinned agreement cuts in joint challenge and jet coordinates

For MCA the bad witnesses are pairs of a challenge `z` and a message `P` agreeing with
`u₀ + z u₁` on many sites. On a finite subfamily, pin the sites hit by every member.

* If fewer than `k` sites are pinned, `PinnedTaylor.eval_weights` writes every other evaluation
  as a combination of the first `l = k - #pins` Taylor coefficients and the pinned values. The
  pinned values are affine in the challenge, so the cleared cut `jointCut` has challenge degree
  `1 + (2l-1)h` and jet degree `1 + (2l-1)(v-1)`, hence bidegree at most
  `(l * max 1 (2h), l * unitCost v)` (`jointCut_mem`): degree `l` in that embedding.
* If at least `k` sites are pinned, all members lie on one affine message pair
  (`line_of_pins`), two members hitting a common site force the site to be pinned
  (`pinned_of_two_hits`), and a family whose members all hit some unpinned site has at most
  `n - #pins` members (`card_le_of_private_hits`).

No threshold is claimed here.
-/

set_option autoImplicit false

namespace ProximityGap.S16L27PinnedMca

open MvPolynomial PolynomialDifferential Finset

noncomputable section

variable {E : Type*} [Field E] {r : ℕ}

/-- The joint challenge and initial-jet point of a message at a challenge. -/
def jointPoint (ξ z : E) (P : Polynomial E) : Option (Fin (r + 1)) → E :=
  fun o => o.elim z (polynomialJet (d := r) ξ P)

@[simp] theorem jointPoint_none (ξ z : E) (P : Polynomial E) :
    jointPoint (r := r) ξ z P none = z := rfl

@[simp] theorem jointPoint_some (ξ z : E) (P : Polynomial E) (j : Fin (r + 1)) :
    jointPoint (r := r) ξ z P (some j) = polynomialJet (d := r) ξ P j := rfl

/-- `l` cleared Taylor numerators and a received term affine in the challenge. -/
def jointCut (ξ : E) (Q : DifferentialPolynomial (Polynomial E) r) (l : ℕ)
    (a : Fin l → E) (c₀ c₁ : E) : MvPolynomial (Option (Fin (r + 1))) E :=
  (∑ j : Fin l, C (a j) * jointCommonTaylorNumerator ξ Q (2 * l - 1) j) +
    (C c₀ + X none * C c₁) * jointInitialJetSeparant ξ Q ^ (2 * l - 1)

/-- Evaluating the joint cut specializes the challenge in the list cut. -/
theorem aeval_jointCut (ξ : E) (Q : DifferentialPolynomial (Polynomial E) r) (l : ℕ)
    (a : Fin l → E) (c₀ c₁ : E) (x : Option (Fin (r + 1)) → E) :
    aeval x (jointCut ξ Q l a c₀ c₁) =
      aeval (fun j => x (some j))
        (PinnedJetCuts.cut ξ (challengeSpecialization Q (x none)) l a (c₀ + x none * c₁)) := by
  simp only [jointCut, PinnedJetCuts.cut, map_add, map_sum, map_mul, map_pow, aeval_C,
    aeval_X, aeval_jointCommonTaylorNumerator, aeval_jointInitialJetSeparant,
    challengeSpecialization, Algebra.algebraMap_self_apply]

/-- A constant has bidegree zero. -/
theorem C_mem_restrictBidegree (c : E) :
    (C c : MvPolynomial (Option (Fin (r + 1))) E) ∈ restrictBidegree (Fin (r + 1)) E 0 0 := by
  rw [mem_restrictBidegree]
  intro m hm
  rw [mem_support_iff, coeff_C] at hm
  split_ifs at hm with h0
  · subst h0
    simp
  · exact absurd rfl hm

/-- Powers multiply bidegree bounds. -/
theorem pow_mem_restrictBidegree {p : MvPolynomial (Option (Fin (r + 1))) E} {a b : ℕ}
    (hp : p ∈ restrictBidegree (Fin (r + 1)) E a b) :
    ∀ m : ℕ, p ^ m ∈ restrictBidegree (Fin (r + 1)) E (m * a) (m * b)
  | 0 => by simpa using C_mem_restrictBidegree (r := r) (1 : E)
  | m + 1 => by
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact mul_mem_restrictBidegree (pow_mem_restrictBidegree hp m) hp

private theorem affine_mem (c₀ c₁ : E) :
    (C c₀ + X none * C c₁ : MvPolynomial (Option (Fin (r + 1))) E) ∈
      restrictBidegree (Fin (r + 1)) E 1 0 := by
  refine Submodule.add_mem _
    (mem_restrictBidegree_mono (C_mem_restrictBidegree c₀) (Nat.zero_le 1) le_rfl) ?_
  have hX : (X none : MvPolynomial (Option (Fin (r + 1))) E) ∈
      restrictBidegree (Fin (r + 1)) E 1 0 := by
    rw [mem_restrictBidegree]
    intro m hm
    rw [mem_support_iff, coeff_X] at hm
    split_ifs at hm with h0
    · subst h0
      simp [Finsupp.some_single_none]
    · exact absurd rfl hm
  simpa using mul_mem_restrictBidegree hX (C_mem_restrictBidegree (r := r) c₁)

private theorem unit_le (l x : ℕ) (hl : 0 < l) : 1 + (2 * l - 1) * x ≤ l * max 1 (2 * x) := by
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [max_eq_right (by omega)]
    have : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
    rw [this]
    nlinarith

/-- The joint cut has degree `l` in the `(max 1 (2h), unitCost v)` embedding. -/
theorem jointCut_mem (ξ : E) (Q : DifferentialPolynomial (Polynomial E) r) {h v l : ℕ}
    (hl : 0 < l) (hheight : CoeffNatDegreeLE Q h) (hjet : jetTotalDegree Q ≤ v)
    (a : Fin l → E) (c₀ c₁ : E) :
    jointCut ξ Q l a c₀ c₁ ∈ restrictBidegree (Fin (r + 1)) E
      (l * max 1 (2 * h)) (l * PinnedJetCuts.unitCost v) := by
  have hτ : TaylorExponentSufficient r l (2 * l - 1) := fun j => by have := j.isLt; omega
  have hN (j : Fin l) : jointCommonTaylorNumerator ξ Q (2 * l - 1) j ∈
      restrictBidegree (Fin (r + 1)) E ((2 * l - 1) * h) (1 + (2 * l - 1) * (v - 1)) :=
    commonTaylorNumeratorOver_mem_restrictBidegree ξ Q h v l (2 * l - 1) hτ hheight hjet j
  have hS := initialJetSeparant_mem_restrictBidegree ξ Q h v hheight hjet
  have hSpow := pow_mem_restrictBidegree hS (2 * l - 1)
  have hlast := mul_mem_restrictBidegree (affine_mem (r := r) c₀ c₁) hSpow
  have hA : (2 * l - 1) * h ≤ l * max 1 (2 * h) :=
    (Nat.le_add_left _ _).trans (unit_le l h hl)
  have hA' : 1 + (2 * l - 1) * h ≤ l * max 1 (2 * h) := unit_le l h hl
  have hB : 1 + (2 * l - 1) * (v - 1) ≤ l * PinnedJetCuts.unitCost v := unit_le l (v - 1) hl
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_) ?_
  · rw [C_mul']
    exact Submodule.smul_mem _ _ (mem_restrictBidegree_mono (hN j) hA hB)
  · exact mem_restrictBidegree_mono hlast (by simpa using hA')
      (by simp only [zero_add]; exact (Nat.le_add_left _ _).trans hB)

/-! ### Affine message pairs -/

/-- At least `k` common pins force an affine message pair. -/
theorem line_of_pins {n k : ℕ} (dom : Fin n ↪ E) (u₀ u₁ : Fin n → E) {U : Finset (Fin n)}
    (hU : k ≤ U.card) {z z' : E} (hzz : z ≠ z') {P P' : Polynomial E}
    (hP : P.degree < k) (hP' : P'.degree < k)
    (hPU : ∀ i ∈ U, P.eval (dom i) = u₀ i + z * u₁ i)
    (hP'U : ∀ i ∈ U, P'.eval (dom i) = u₀ i + z' * u₁ i) :
    (∀ i ∈ U, (Polynomial.C (z - z')⁻¹ * (P - P')).eval (dom i) = u₁ i) ∧
    ∀ (w : E) (W : Polynomial E), W.degree < k →
      (∀ i ∈ U, W.eval (dom i) = u₀ i + w * u₁ i) →
      W = P + Polynomial.C (w - z) * (Polynomial.C (z - z')⁻¹ * (P - P')) := by
  have hne : z - z' ≠ 0 := sub_ne_zero.mpr hzz
  have hD : ∀ i ∈ U, (Polynomial.C (z - z')⁻¹ * (P - P')).eval (dom i) = u₁ i := by
    intro i hi
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, hPU i hi, hP'U i hi]
    field_simp
    ring
  refine ⟨hD, fun w W hW hWU => ?_⟩
  have hdeg : (W - (P + Polynomial.C (w - z) * (Polynomial.C (z - z')⁻¹ * (P - P')))).degree <
      (U.card : WithBot ℕ) := by
    refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt (hW.trans_le ?_) ?_)
    · exact_mod_cast hU
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt (hP.trans_le (by exact_mod_cast hU)) ?_)
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    refine lt_of_le_of_lt (add_le_add Polynomial.degree_C_le
      ((Polynomial.degree_mul_le _ _).trans (add_le_add Polynomial.degree_C_le le_rfl))) ?_
    simp only [zero_add]
    exact ((Polynomial.degree_sub_le _ _).trans_lt (max_lt hP hP')).trans_le
      (by exact_mod_cast hU)
  apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq U dom.injective.injOn hdeg
  intro i hi
  rw [hWU i hi, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hD i hi, hPU i hi]
  ring

/-- Two members with different challenges hitting a site force every member of the pair's
family to hit it. -/
theorem pinned_of_two_hits {n k : ℕ} (dom : Fin n ↪ E) (u₀ u₁ : Fin n → E)
    {U : Finset (Fin n)} (hU : k ≤ U.card) {z z' : E} (hzz : z ≠ z') {P P' : Polynomial E}
    (hP : P.degree < k) (hP' : P'.degree < k)
    (hPU : ∀ i ∈ U, P.eval (dom i) = u₀ i + z * u₁ i)
    (hP'U : ∀ i ∈ U, P'.eval (dom i) = u₀ i + z' * u₁ i) {i : Fin n}
    (hi : P.eval (dom i) = u₀ i + z * u₁ i) (hi' : P'.eval (dom i) = u₀ i + z' * u₁ i)
    (w : E) (W : Polynomial E) (hW : W.degree < k)
    (hWU : ∀ j ∈ U, W.eval (dom j) = u₀ j + w * u₁ j) :
    W.eval (dom i) = u₀ i + w * u₁ i := by
  have hne : z - z' ≠ 0 := sub_ne_zero.mpr hzz
  rw [(line_of_pins dom u₀ u₁ hU hzz hP hP' hPU hP'U).2 w W hW hWU]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    hi, hi']
  field_simp
  ring

/-- If at least `k` sites are hit by every member, distinct challenges and a hit outside the
pins for every member give at most `n - #pins` members. -/
theorem card_le_of_private_hits {α : Type*} {n k : ℕ} (dom : Fin n ↪ E) (u₀ u₁ : Fin n → E)
    (zz : α → E) (pp : α → Polynomial E) (T : Finset α) (hz : Set.InjOn zz (T : Set α))
    (hdeg : ∀ y ∈ T, (pp y).degree < k)
    (U : Finset (Fin n)) (hUdef : ∀ i, i ∈ U ↔ ∀ y ∈ T, (pp y).eval (dom i) = u₀ i + zz y * u₁ i)
    (hU : k ≤ U.card)
    (hpriv : ∀ y ∈ T, ∃ i ∉ U, (pp y).eval (dom i) = u₀ i + zz y * u₁ i) :
    T.card ≤ n - U.card := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  have : Nonempty (Fin n) := ⟨(hpriv y₀ hy₀).choose⟩
  choose! f hfU hf using hpriv
  have hinj : Set.InjOn f (T : Set α) := by
    intro y hy y' hy' he
    by_contra hne
    have hzz : zz y ≠ zz y' := fun h => hne (hz hy hy' h)
    apply hfU y hy
    rw [hUdef]
    intro w hw
    exact pinned_of_two_hits dom u₀ u₁ hU hzz (hdeg y hy) (hdeg y' hy')
      (fun j hj => (hUdef j).mp hj y hy) (fun j hj => (hUdef j).mp hj y' hy')
      (hf y hy) (he ▸ hf y' hy') (zz w) (pp w) (hdeg w hw) (fun j hj => (hUdef j).mp hj w hw)
  have hmaps : ∀ y ∈ T, f y ∈ Uᶜ := fun y hy => mem_compl.mpr (hfU y hy)
  have := Finset.card_le_card_of_injOn f hmaps hinj
  rwa [card_compl, Fintype.card_fin] at this

end

end ProximityGap.S16L27PinnedMca

#print axioms ProximityGap.S16L27PinnedMca.aeval_jointCut
#print axioms ProximityGap.S16L27PinnedMca.jointCut_mem
#print axioms ProximityGap.S16L27PinnedMca.card_le_of_private_hits
