/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PunctureBudget
import ArkLib.Research.ProximityGap.Frontier.SameDomainListMca

/-! # Off-domain transfer with an in-domain collision deduction -/
set_option autoImplicit false
open Polynomial Finset Code
open scoped NNReal ENNReal
namespace ProximityGap.Puncture
variable {F I : Type} [Field F] [DecidableEq F] [Fintype F] [Fintype I] [DecidableEq I]

private def energy (P : Finset F[X]) (v : F[X] → F) :=
  ((P ×ˢ P).filter fun h => v h.1 = v h.2).card

private theorem triples (P : Finset F[X]) (v : F[X] → F) :
    3 * P.card ≤ energy P v + 2*(P.image v).card := by
  classical
  let img := P.image v
  have total : ∑ b ∈ img, (P.filter fun a => v a=b).card = P.card :=
    (card_eq_sum_card_fiberwise fun a ha => mem_image_of_mem _ ha).symm
  have sq : ((P ×ˢ P).filter (fun h => v h.1=v h.2)).card =
      ∑ b ∈ img, (P.filter fun a => v a=b).card^2 := by
    have eq : (P ×ˢ P).filter (fun h => v h.1=v h.2) = img.biUnion
        (fun b => (P.filter fun a => v a=b) ×ˢ (P.filter fun a => v a=b)) := by
      ext h
      simp only [img,mem_filter,mem_product,mem_biUnion,mem_image]
      constructor
      · rintro ⟨⟨h₁,h₂⟩,he⟩
        exact ⟨v h.1,⟨h.1,h₁,rfl⟩,⟨h₁,rfl⟩,h₂,he.symm⟩
      · rintro ⟨b,_,⟨h₁,he₁⟩,h₂,he₂⟩
        exact ⟨⟨h₁,h₂⟩,he₁.trans he₂.symm⟩
    rw [eq,card_biUnion (fun b _ c _ hbc => by
      apply disjoint_left.mpr
      intro p hp hq
      exact hbc ((mem_filter.mp (mem_product.mp hp).1).2.symm.trans
        (mem_filter.mp (mem_product.mp hq).1).2))]
    simp [pow_two]
  change 3 * P.card ≤ _ + 2 * img.card
  unfold energy
  rw [sq,← total, mul_sum, show img.card = ∑ _ ∈ img, 1 by simp, mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  have h (x : ℕ) : 3*x ≤ x^2+2*1 := by
    rcases le_or_gt x 1 with hx|hx
    · interval_cases x <;> decide
    nlinarith
  exact h _

private theorem total_energy (P : Finset F[X]) (E : Finset F) {d : ℕ}
    (hd : ∀ f ∈ P, f.natDegree ≤ d) :
    ∑ z ∈ E, energy P (fun f => f.eval z) ≤ P.card*E.card+P.card*(P.card-1)*d := by
  classical
  have sw : ∑ z ∈ E, energy P (fun f => f.eval z) =
      ∑ h ∈ P ×ˢ P, (E.filter fun z => h.1.eval z=h.2.eval z).card := by
    simp only [energy,card_filter]; rw [sum_comm]
  rw [sw,← diag_union_offDiag (s:=P),sum_union (disjoint_left.mpr (fun p hp hq =>
    (mem_offDiag.mp hq).2.2 (mem_diag.mp hp).2))]
  apply Nat.add_le_add
  · calc
      _ = ∑ _ ∈ P.diag, E.card := sum_congr rfl fun p hp => by simp [(mem_diag.mp hp).2]
      _ ≤ P.card*E.card := by simp
  · calc
      _ ≤ ∑ _ ∈ P.offDiag, d := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hf,hg,hne⟩ := mem_offDiag.mp hp
        refine le_trans ?_ (SameDomainListMca.collisions p.1 p.2 hne (hd _ hf) (hd _ hg))
        apply card_le_card_of_injOn some
        · exact fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
        exact fun _ _ _ _ h => Option.some.inj h
      _ = _ := by simp only [sum_const,smul_eq_mul,offDiag_card];rw [Nat.mul_sub,Nat.mul_one]

omit [Fintype F] [Fintype I] [DecidableEq I] in
private theorem rebate (D : I ↪ F) (P : Finset F[X]) (T : Finset I) (y : I → F)
    {u : ℕ} (ha : ∀ f ∈ P, u ≤ (T.filter fun i => y i = f.eval (D i)).card) :
    (P.card*u)^2 ≤ T.card * ∑ z ∈ T.map D, energy P (fun f => f.eval z) := by
  classical
  let L := fun i => P.filter fun f => y i = f.eval (D i)
  have hm : P.card*u ≤ ∑ i ∈ T, (L i).card := by
    have hh := sum_le_sum ha
    simp only [sum_const,smul_eq_mul,card_filter] at hh
    simp only [L,card_filter]
    rwa [sum_comm]
  rw [sum_map]
  calc
    _ ≤ (∑ i ∈ T, (L i).card)^2 := Nat.pow_le_pow_left hm _
    _ ≤ T.card * ∑ i ∈ T, (L i).card^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (R:=ℕ) T 1 (fun i => (L i).card)
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro i hi
      rw [pow_two, ← card_product]
      apply card_le_card
      intro p hp
      obtain ⟨a,b⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp b).1⟩,
        (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2⟩

omit [DecidableEq I] in
theorem image_gt (D : I ↪ F) (P : Finset F[X]) (T : Finset I) (y : I → F)
    {d u B : ℕ} (hd : ∀ f ∈ P, f.natDegree ≤ d)
    (ha : ∀ f ∈ P, u ≤ (T.filter fun i => y i = f.eval (D i)).card)
    (hr : room (Fintype.card I) (Fintype.card F) T.card d u P.card B) :
    ∃ z : F, (∀ i, D i ≠ z) ∧ B < (P.image fun f => f.eval z).card := by
  classical
  let A := (univ : Finset F) \ univ.map D
  have hA : A.card = Fintype.card F - Fintype.card I := by
    simp [A, card_sdiff_of_subset (Finset.subset_univ _)]
  have hdis : Disjoint (T.map D) A := by
    apply disjoint_left.mpr
    intro z hz hza
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact (mem_sdiff.mp hza).2 (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  by_contra! h
  have hL : A.card*(3*P.card) ≤ (∑ z ∈ A, energy P (fun f => f.eval z)) + A.card*(2*B) := by
    calc
      _ = ∑ _ ∈ A, 3*P.card := by simp
      _ ≤ ∑ z ∈ A, (energy P (fun f => f.eval z) + 2*B) := by
        apply sum_le_sum
        intro z hz
        exact (triples P (fun f => f.eval z)).trans (Nat.add_le_add_left
          (Nat.mul_le_mul_left 2 (h z (fun i hi =>
            (mem_sdiff.mp hz).2 (mem_map.mpr ⟨i,mem_univ _,hi⟩)))) _)
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul]
  have hub := total_energy P (T.map D ∪ A) hd
  rw [sum_union hdis,card_union_of_disjoint hdis,card_map] at hub
  unfold room at hr
  rw [← hA] at hr
  exact hr.not_ge (by
    linarith only [rebate D P T y ha,Nat.mul_le_mul_left T.card hL,
      Nat.mul_le_mul_left T.card hub])

open Classical in
/-- A common polynomial multiplier creates free hits on the complement of T.
Its degree is charged only against the code dimension, not the collision bound. -/
theorem bad_of_roots (D : I ↪ F) (P : Finset F[X]) (T : Finset I) (y : I → F)
    (H : F[X]) (δ : ℝ≥0) {k d u B : ℕ}
    (hk : 0 < k) (hdeg : H.natDegree+d ≤ k)
    (hH : ∀ i ∉ T, H.eval (D i) = 0) (hZ : ∀ z, (∀ i, D i ≠ z) → H.eval z ≠ 0)
    (hd : ∀ f ∈ P, f.natDegree ≤ d)
    (ha : ∀ f ∈ P, u ≤ (T.filter fun i => y i = f.eval (D i)).card)
    (ht : k < Fintype.card I - T.card + u)
    (hδ : (1-δ)*Fintype.card I ≤ ((Fintype.card I - T.card + u : ℕ) : ℝ≥0))
    (hr : room (Fintype.card I) (Fintype.card F) T.card d u P.card B) :
    ∃ v w : I → F, B <
      (univ.filter (mcaEvent (F:=F) (ReedSolomon.code D k : Set (I → F)) δ v w)).card := by
  classical
  obtain ⟨z,hz,hsize⟩ := image_gt D P T y hd ha hr
  let Y := fun i => H.eval (D i) * y i
  refine ⟨fun i => Y i * (D i-z)⁻¹,fun i => (D i-z)⁻¹,hsize.trans_le ?_⟩
  apply card_le_card_of_injOn (fun a : F => -(H.eval z*a))
  · intro a h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    let S := T.filter fun i => y i = f.eval (D i)
    have hdis : Disjoint (univ \ T) S := by
      exact disjoint_left.mpr fun i hi hs => (mem_sdiff.mp hi).2 (mem_filter.mp hs).1
    have hs : Fintype.card I - T.card + u ≤ ((univ \ T) ∪ S).card := by
      rw [card_union_of_disjoint hdis,card_sdiff_of_subset (subset_univ _),card_univ]
      exact Nat.add_le_add_left (ha f hf) _
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change mcaEvent _ _ _ _ (-(H.eval z * f.eval z))
    rw [← eval_mul]
    apply DeepListMcaTransfer.quotient_event D hk z hz Y (H*f)
      ((natDegree_mul_le).trans ((Nat.add_le_add_left (hd f hf) _).trans hdeg))
      ((univ \ T) ∪ S) δ (hδ.trans (by exact_mod_cast hs)) (ht.trans_le hs)
    intro i hi
    rcases mem_union.mp hi with h | h
    · simp [Y,hH i (mem_sdiff.mp h).2]
    · simp [Y,(mem_filter.mp h).2]
  · intro a _ b _ he
    exact mul_left_cancel₀ (hZ _ hz) (neg_injective he)

#print axioms bad_of_roots

open Classical in
/-- A scalar closed list on a single deletion forces a bad count on the full domain.
Here t is the punctured agreement threshold. -/
theorem bad_of_punctured_list {J : Type} [Fintype J] [DecidableEq J]
    (D : I ↪ F) (e : J ↪ I) (a : I) (hne : ∀ i, i ≠ a → ∃ j, e j = i)
    (δ : ℝ≥0) {k t B L : ℕ}
    (hk : 0 < k) (hkt : k < Fintype.card I - Fintype.card J + t)
    (ht : 0 < t) (htn : t ≤ Fintype.card J)
    (hδ : (1-δ)*Fintype.card I ≤ ((Fintype.card I - Fintype.card J + t : ℕ) : ℝ≥0))
    (hlist : (L : ℕ∞) < Lambda (ReedSolomon.code (e.trans D) k : Set (J → F))
      (((Fintype.card J - t : ℕ) : ℝ) / (Fintype.card J : ℝ)))
    (hr : room (Fintype.card I) (Fintype.card F) (Fintype.card J) (k-1) t (L+1) B) :
    ∃ v w : I → F, B <
      (univ.filter (mcaEvent (F:=F) (ReedSolomon.code D k : Set (I → F)) δ v w)).card := by
  classical
  letI : NeZero k := ⟨hk.ne'⟩
  let C₀ := (ReedSolomon.code (e.trans D) k : Set (J → F))
  let r := (((Fintype.card J - t : ℕ) : ℝ) / (Fintype.card J : ℝ))
  obtain ⟨u,W,hW,hlarge⟩ : ∃ (u : J → F) (W : Finset (J → F)),
      (∀ c ∈ W, c ∈ closeCodewordsRel C₀ u r) ∧ L < W.card := by
    by_contra! h
    exact (not_le_of_gt hlist) (Lambda_le_of_forall_finset_card_le fun u W hW => h u W hW)
  obtain ⟨V,hVW,hV⟩ := exists_subset_card_eq (show L+1 ≤ W.card by omega)
  have hclose (w : V) := hW w (hVW w.property)
  have hex (w : V) := ReedSolomon.mem_code_iff_eval_of_ne_zero.mp
    (mem_closeCodewordsRel_iff.mp (hclose w)).1
  choose rep hd he using hex
  let P := univ.image rep
  have hin : Function.Injective rep := by
    intro a b hab
    apply Subtype.ext
    funext i
    exact ((he a i).symm.trans (congrArg (eval ((e.trans D) i)) hab)).trans (he b i)
  have hP : P.card = L+1 := by simp [P,card_image_of_injective _ hin,hV]
  let y := Function.extend e u (fun _ => 0)
  refine bad_of_roots D P (univ.map e) y (X-C (D a)) δ (u:=t) (d:=k-1)
    hk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [natDegree_X_sub_C]; omega
  · intro i hi
    have hi' : i = a := by
      by_contra h
      obtain ⟨j,hj⟩ := hne i h
      exact hi (mem_map.mpr ⟨j,mem_univ _,hj⟩)
    simp [hi']
  · intro z hz
    simpa only [eval_sub,eval_X,eval_C] using sub_ne_zero.mpr (hz a).symm
  · intro f hf
    obtain ⟨w,_,rfl⟩ := mem_image.mp hf
    have := hd w
    omega
  · intro f hf
    obtain ⟨w,_,rfl⟩ := mem_image.mp hf
    let S := univ.filter (fun i => (w : J → F) i = u i)
    have hw := (mem_closeCodewordsRel_iff.mp (hclose w)).2
    have hn := ht.trans_le htn
    have hrad : r = 1 - (t : ℝ) / Fintype.card J := by
      dsimp [r]
      rw [Nat.cast_sub htn,sub_div,div_self (by exact_mod_cast hn.ne')]
    rw [hrad] at hw
    have htS : t ≤ S.card := by
      exact_mod_cast (relHammingDist_le_one_sub_div_iff hn).mp hw
    apply htS.trans
    apply card_le_card_of_injOn e _ e.injective.injOn
    intro i hi
    refine mem_filter.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    exact (e.injective.extend_apply u (fun _ => 0) i).trans
      ((mem_filter.mp hi).2.symm.trans (he w i).symm)
  · simpa only [card_map,card_univ] using hkt
  · simpa only [card_map,card_univ] using hδ
  · simpa only [card_map,card_univ,hP] using hr

#print axioms bad_of_punctured_list
end ProximityGap.Puncture
