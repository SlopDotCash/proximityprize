/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PrescribedProductList

/-! # A list witness from any supplied common-product support family

The family is not required to be an entire product fiber. No field enumeration
or assumption about the maximum list size is used.
-/
set_option autoImplicit false
namespace ProximityGap.CommonProductWitness
open Finset Polynomial
variable {I F : Type*} [Fintype I] [Field F]

noncomputable def locator (D : I ↪ F) (T : Finset I) : F[X] :=
  ∏ i ∈ T, (X - C (D i))

/-- A common-product family of `(k+1)`-subsets supplies its full cardinality
as distinct codewords at `k+1` agreements. -/
theorem list_lower (D : I ↪ F) (hne : ∀ i, D i ≠ 0)
    (family : Finset (Finset I)) {k : ℕ} (hk : 0 < k)
    (size : ∀ T ∈ family, T.card = k + 1)
    (product : ∀ S ∈ family, ∀ T ∈ family, ∏ i ∈ S, D i = ∏ i ∈ T, D i) :
    (family.card : ℕ∞) ≤ Code.Lambda (ReedSolomon.code D k : Set (I → F))
      (((Fintype.card I - (k+1) : ℕ) : ℝ) / (Fintype.card I : ℝ)) := by
  classical
  by_cases empty : family = ∅
  · simp [empty]
  obtain ⟨S,hS⟩ := nonempty_iff_ne_empty.mpr empty
  let P := locator D S
  let delta (T : Finset I) := P - locator D T
  let center (i : I) := P.eval (D i) / D i
  let word (T : Finset I) (i : I) := (delta T).divX.eval (D i)
  have same {T : Finset I} (hT : T ∈ family) : (locator D S).eval 0 = (locator D T).eval 0 := by
    simp [locator, eval_prod, prod_neg, size _ hS, size _ hT, product S hS T hT]
  have hd {T : Finset I} (hT : T ∈ family) : (delta T).divX.natDegree < k := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    have bound : (delta T).natDegree ≤ k := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [show (delta T).coeff j = (locator D S).coeff j - (locator D T).coeff j by
        simp [delta,P], sub_eq_zero]
      have ds : (locator D S).natDegree = k + 1 := by simp [locator,size S hS]
      have dt : (locator D T).natDegree = k + 1 := by simp [locator,size T hT]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with he | he
      · subst j
        have ms : (locator D S).Monic := monic_prod_X_sub_C _ _
        have mt : (locator D T).Monic := monic_prod_X_sub_C _ _
        exact (ds ▸ ms.coeff_natDegree).trans (dt ▸ mt.coeff_natDegree).symm
      · rw [coeff_eq_zero_of_natDegree_lt (ds ▸ he), coeff_eq_zero_of_natDegree_lt (dt ▸ he)]
    omega
  have hag {T : Finset I} (hT : T ∈ family) (i : I) : word T i = center i ↔ i ∈ T := by
    have he : (locator D T).eval (D i) = 0 ↔ i ∈ T := by
      simp [locator, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, D.injective.eq_iff]
    have hzero : (delta T).coeff 0 = 0 := by
      simp [delta,P,coeff_zero_eq_eval_zero, same hT]
    have h := congrArg (eval (D i)) (divX_mul_X_add (delta T))
    rw [hzero, C_0, add_zero] at h
    simp only [eval_mul, eval_X, delta, eval_sub] at h
    dsimp [word,center,delta]
    rw [eq_div_iff (hne _), h, sub_eq_self, he]
  have hi : Set.InjOn word (↑family : Set (Finset I)) := by
    intro T hT V hV he
    ext i
    have h' := congrFun he i
    exact (hag hT i).symm.trans (h' ▸ hag hV i)
  have hmem : (↑(family.image word) : Set (I → F)) ⊆
      Code.closeCodewordsRel (ReedSolomon.code D k : Set (I → F)) center
      (((Fintype.card I - (k+1) : ℕ) : ℝ)/(Fintype.card I : ℝ)) := by
    rw [← Code.closeCodewords_eq_closeCodewordsRel]
    intro u hu
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hu
    refine ⟨ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval _
      (hd hT) (fun _ => rfl), ?_⟩
    rw [Code.mem_hammingBall_iff]
    have he : univ.filter (fun i => center i = word T i) = T := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact eq_comm.trans (hag hT i)
    have hh := card_filter_add_card_filter_not (s := (univ : Finset I))
      (p := fun i => center i = word T i)
    rw [he, size T hT, card_univ] at hh
    change (univ.filter fun i => center i ≠ word T i).card ≤ _
    exact Nat.le_of_eq (Nat.eq_sub_of_add_eq' hh)
  have bound := Code.encard_le_Lambda_of_subset_closeCodewordsRel hmem
  rwa [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hi] at bound

#print axioms list_lower
end ProximityGap.CommonProductWitness
