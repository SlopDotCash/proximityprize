/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.DeepListMcaTransfer

/-! # Divide on the quotient, then pad the lift

An off-domain divided difference saves a full power fiber in the degree budget.
Averaging selects one fiber omitted by enough marked supports to use that saving
for extra agreements. See `docs/research/proximity-gap/padded-deep-mca.md`.
-/

set_option autoImplicit false
namespace ProximityGap.PaddedDeepMca
open Finset Polynomial Code ArkLib.ProximityGap.QuotientCore
open scoped NNReal ENNReal

variable {I J F : Type} [Fintype I] [Fintype J] [Field F]

/-- Select a common omitted coordinate while retaining a prescribed number of witnesses. -/
theorem reserve {α : Type} (P : Finset α) (S : α → Finset J) {t L : ℕ}
    (hs : ∀ f ∈ P, (S f).card = t)
    (h : Fintype.card J * L < P.card * (Fintype.card J - t)) :
    ∃ a : J, ∃ Q : Finset α, Q ⊆ P ∧ Q.card = L + 1 ∧ ∀ f ∈ Q, a ∉ S f := by
  classical
  have hex : ∃ a : J, L < (P.filter fun f => a ∉ S f).card := by
    by_contra! hh
    apply h.not_ge
    calc
      P.card * (Fintype.card J - t) = ∑ _f ∈ P, (Fintype.card J - t) := by simp
      _ = ∑ f ∈ P, (univ.filter fun a => a ∉ S f).card := by
        apply sum_congr rfl
        intro f hf
        rw [show (univ.filter fun a => a ∉ S f) = (S f)ᶜ by ext; simp, card_compl, hs f hf]
      _ = ∑ a : J, (P.filter fun f => a ∉ S f).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _a : J, L := sum_le_sum fun a _ => hh a
      _ = _ := by simp
  obtain ⟨a,ha⟩ := hex
  obtain ⟨Q,hQ,hc⟩ := exists_subset_card_eq (show L + 1 ≤ _ from ha)
  exact ⟨a,Q,hQ.trans (filter_subset _ _),hc,fun f hf => (mem_filter.mp (hQ hf)).2⟩

omit [Fintype J] in
private theorem fiber_card [DecidableEq J] (π : I → J) {m : ℕ}
    (hfib : ∀ j, (univ.filter fun i => π i = j).card = m) (S : Finset J) :
    (univ.filter fun i => π i ∈ S).card = S.card * m := by
  let T := univ.filter fun i => π i ∈ S
  have h := card_eq_sum_card_fiberwise (s := T) (t := S) (f := π)
    (fun i hi => (mem_filter.mp hi).2)
  refine h.trans ?_
  calc
    _ = ∑ _j ∈ S, m := by
      apply sum_congr rfl
      intro j hj
      rw [← hfib j]
      congr 1
      ext i
      simp only [T, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact hj
    _ = _ := by simp

omit [Fintype J] [Fintype I] in
/-- The padded direction has no degree-`<k` representative on a sufficiently large support. -/
theorem no_direction_nodal (D : I ↪ F) (Z R : Finset I) {m k : ℕ} (z : F)
    (hz : ∀ i, D i ^ m ≠ z) (hm : 0 < m) (hZ : Z.card < R.card) (hR : k + m ≤ R.card)
    (b : F[X]) (hb : b.natDegree < k)
    (h : ∀ i ∈ R, b.eval (D i) = (Lagrange.nodal Z D).eval (D i) * (D i ^ m - z)⁻¹) :
    False := by
  have he : b * (X ^ m - C z) = Lagrange.nodal Z D := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq R D.injective.injOn
    · apply degree_le_natDegree.trans_lt
      have hl := natDegree_mul_le (p := b) (q := X ^ m - C z)
      rw [natDegree_X_pow_sub_C] at hl
      exact_mod_cast (show (b * (X ^ m - C z)).natDegree < R.card by omega)
    · apply degree_le_natDegree.trans_lt
      rw [Lagrange.natDegree_nodal]
      exact_mod_cast (show Z.card < R.card by omega)
    · intro i hi
      rw [eval_mul, eval_sub, eval_pow, eval_X, eval_C, h i hi, mul_assoc,
        inv_mul_cancel₀ (sub_ne_zero.mpr (hz i)), mul_one]
  have hn : b * (X ^ m - C z) ≠ 0 := by rw [he]; exact Lagrange.nodal_ne_zero
  have hd := congrArg natDegree he
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    natDegree_X_pow_sub_C, Lagrange.natDegree_nodal] at hd
  have small : b.natDegree < Z.card := by omega
  apply left_ne_zero_of_mul hn
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Z D.injective.injOn
  · exact degree_le_natDegree.trans_lt (by exact_mod_cast small)
  · simp
  · intro i hi
    have node := congrArg (eval (D i)) he
    rw [eval_mul, eval_sub, eval_pow, eval_X, eval_C,
      Lagrange.eval_nodal_at_node (v := D) hi] at node
    rw [eval_zero]
    exact (mul_eq_zero.mp node).resolve_right (sub_ne_zero.mpr (hz i))

omit [Fintype J] [Fintype I] in
/-- The padded direction has no degree-`<k` representative on a sufficiently large support. -/
theorem no_direction (D : I ↪ F) (Z R : Finset I) {m k : ℕ} (z : F)
    (hz : ∀ i, D i ^ m ≠ z) (hZ : Z.card < m) (hR : k + m ≤ R.card)
    (b : F[X]) (hb : b.natDegree < k)
    (h : ∀ i ∈ R, b.eval (D i) = (Lagrange.nodal Z D).eval (D i) * (D i ^ m - z)⁻¹) :
    False := by
  exact no_direction_nodal D Z R z hz (by omega) (by omega) hR b hb h

omit [Fintype J] in
/-- On one marked support the folded polynomial fits, while the direction cannot fit. -/
theorem polynomial_witness_band [DecidableEq J] (D : I ↪ F) (E : J ↪ F) (π : I → J) {m j extra : ℕ}
    (hm : 0 < m) (hj : 0 < j) (hp : ∀ i, D i ^ m = E (π i))
    (hfib : ∀ a, (univ.filter fun i => π i = a).card = m)
    (a : J) (Z : Finset I) (hZ : Z ⊆ univ.filter fun i => π i = a)
    (hc : Z.card = m - 1 + extra) (z : F) (hz : ∀ i, E i ≠ z)
    (u : J → F) (f : F[X]) (hd : f.natDegree ≤ j) (S : Finset J)
    (ha : a ∉ S) (hs : j < S.card) (hfit : ∀ i ∈ S, u i = f.eval (E i)) :
    ∃ R : Finset I, R.card = S.card * m + (m - 1 + extra) ∧
      (∃ p : F[X], p.natDegree < j * m + extra ∧ ∀ i ∈ R,
        p.eval (D i) = (Lagrange.nodal Z D).eval (D i) * u (π i) * (D i ^ m - z)⁻¹ +
          -(f.eval z) * ((Lagrange.nodal Z D).eval (D i) * (D i ^ m - z)⁻¹)) ∧
      ¬ ∃ b : F[X], b.natDegree < S.card * m - 1 ∧ ∀ i ∈ R,
        b.eval (D i) = (Lagrange.nodal Z D).eval (D i) * (D i ^ m - z)⁻¹ := by
  classical
  let T := univ.filter fun i => π i ∈ S
  have dis : Disjoint T Z := by
    apply disjoint_left.mpr
    intro i hi hzi
    exact ha ((mem_filter.mp (hZ hzi)).2 ▸ (mem_filter.mp hi).2)
  have hcard : (T ∪ Z).card = S.card * m + (m - 1 + extra) := by
    rw [card_union_of_disjoint dis, hc, show T.card = S.card * m from fiber_card π hfib S]
  have hne (i : I) : D i ^ m ≠ z := by rw [hp]; exact hz (π i)
  obtain ⟨q,hq⟩ := quotient_exists f z m
  have hqd := quotient_natDegree_le (r := j + 1) hm (by omega) (by simpa using hd) hq
  have hdeg : (Lagrange.nodal Z D * q).natDegree < j * m + extra := by
    have hmul := natDegree_mul_le (p := Lagrange.nodal Z D) (q := q)
    rw [Lagrange.natDegree_nodal, hc] at hmul
    have hdim : j * m = (j-1)*m + m := by
      rw [← Nat.succ_mul, show (j-1).succ = j by omega]
    rw [show j + 1-2 = j-1 by omega] at hqd
    omega
  refine ⟨T ∪ Z, hcard, ⟨_, hdeg, ?_⟩, ?_⟩
  · intro i hi
    rw [eval_mul]
    rcases mem_union.mp hi with hi | hi
    · have he := congrArg (eval (D i)) hq
      simp only [eval_sub, eval_C, eval_mul, eval_comp, eval_pow, eval_X] at he
      rw [hfit _ (mem_filter.mp hi).2, ← hp i]
      field_simp [sub_ne_zero.mpr (hne i)]
      linear_combination -(Lagrange.nodal Z D).eval (D i) * he
    · simp [Lagrange.eval_nodal_at_node (v := D) hi]
  · rintro ⟨b,hb,he⟩
    have hpos := Nat.mul_pos (hj.trans hs) hm
    refine no_direction_nodal D Z (T ∪ Z) z hne hm (by omega) ?_ b hb he
    rw [hcard]
    omega

omit [Fintype J] in
/-- Specialize the support obstruction to the original dimension. -/
theorem polynomial_witness [DecidableEq J] (D : I ↪ F) (E : J ↪ F) (π : I → J) {m j : ℕ}
    (hm : 0 < m) (hj : 0 < j) (hp : ∀ i, D i ^ m = E (π i))
    (hfib : ∀ a, (univ.filter fun i => π i = a).card = m)
    (a : J) (Z : Finset I) (hZ : Z ⊆ univ.filter fun i => π i = a)
    (hc : Z.card = m - 1) (z : F) (hz : ∀ i, E i ≠ z)
    (u : J → F) (f : F[X]) (hd : f.natDegree ≤ j) (S : Finset J)
    (ha : a ∉ S) (hs : j < S.card) (hfit : ∀ i ∈ S, u i = f.eval (E i)) :
    ∃ R : Finset I, R.card = S.card * m + (m - 1) ∧
      (∃ p : F[X], p.natDegree < j * m ∧ ∀ i ∈ R,
        p.eval (D i) = (Lagrange.nodal Z D).eval (D i) * u (π i) * (D i ^ m - z)⁻¹ +
          -(f.eval z) * ((Lagrange.nodal Z D).eval (D i) * (D i ^ m - z)⁻¹)) ∧
      ¬ ∃ b : F[X], b.natDegree < j * m ∧ ∀ i ∈ R,
        b.eval (D i) = (Lagrange.nodal Z D).eval (D i) * (D i ^ m - z)⁻¹ := by
  obtain ⟨R,hR,hp',hne⟩ := polynomial_witness_band D E π (extra := 0) hm hj hp hfib a Z hZ hc z hz u f hd
    S ha hs hfit
  refine ⟨R,hR,hp',?_⟩
  rintro ⟨b,hb,he⟩
  have bound := Nat.mul_le_mul_right m hs
  rw [Nat.succ_mul] at bound
  exact hne ⟨b, by omega, he⟩

variable [Fintype F]

/-- A marked list on the smaller domain gives many distinct challenges on a single
line upstairs. All conclusions are expressed directly as polynomial identities on sites. -/
theorem marked_band {α : Type} [Fintype α] [DecidableEq J] (D : I ↪ F) (E : J ↪ F) (π : I → J)
    {m j t L B extra : ℕ} (hextra : extra ≤ 1) (hm : 0 < m) (hj : 0 < j) (ht : j < t)
    (hp : ∀ i, D i ^ m = E (π i)) (hfib : ∀ a, (univ.filter fun i => π i = a).card = m)
    (u : J → F) (rep : α → F[X]) (hin : Function.Injective rep)
    (hd : ∀ w, (rep w).natDegree < j + 1) (S : α → Finset J)
    (hS : ∀ w, (S w).card = t) (hfit : ∀ w, ∀ i ∈ S w, u i = (rep w).eval (E i))
    (hkeep : Fintype.card J * L < Fintype.card α * (Fintype.card J - t))
    (hroom : j * (L + 1).choose 2 < (Fintype.card F - Fintype.card J) * (L + 1 - B)) :
    ∃ (v₀ v₁ : I → F) (vals : Finset F), B < vals.card ∧ ∀ γ ∈ vals,
      ∃ R : Finset I, R.card = t * m + (m - 1 + extra) ∧
      (∃ p : F[X], p.natDegree < j * m + extra ∧ ∀ i ∈ R, p.eval (D i) = v₀ i + γ * v₁ i) ∧
      ¬ ∃ b : F[X], b.natDegree < t * m - 1 ∧ ∀ i ∈ R, b.eval (D i) = v₁ i := by
  classical
  obtain ⟨a,Q,_,hQ,ha⟩ := reserve univ S (fun w _ => hS w) (L := L)
    (by rw [card_univ]; exact hkeep)
  obtain ⟨Z,hZ,hc⟩ := exists_subset_card_eq (show m - 1 + extra ≤ (univ.filter fun i => π i = a).card by
    rw [hfib]; omega)
  let P := Q.image rep
  have hP : P.card = L + 1 := (card_image_of_injective _ hin).trans hQ
  have hdeg (f : F[X]) (hf : f ∈ P) : f.natDegree ≤ j := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hf
    exact Nat.le_of_lt_succ (hd w)
  obtain ⟨z,hz,hsep⟩ := DeepListMcaTransfer.exists_deep_image_gt E P hdeg (B := B)
    (by rw [hP]; exact hroom)
  let vals := (P.image (fun f => f.eval z)).map (Equiv.neg F).toEmbedding
  let v₀ := fun i => (Lagrange.nodal Z D).eval (D i) * u (π i) * (D i ^ m - z)⁻¹
  let v₁ := fun i => (Lagrange.nodal Z D).eval (D i) * (D i ^ m - z)⁻¹
  refine ⟨v₀,v₁,vals,by simpa [vals] using hsep, ?_⟩
  intro γ hγ
  obtain ⟨_,himg,rfl⟩ := mem_map.mp hγ
  obtain ⟨_,hf,rfl⟩ := mem_image.mp himg
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hf
  have h := polynomial_witness_band D E π (extra := extra) hm hj hp hfib a Z hZ hc z hz u (rep w)
    (Nat.le_of_lt_succ (hd w)) (S w) (ha w hw) (by rw [hS]; exact ht) (hfit w)
  rw [hS] at h
  exact h


/-- The dimension-jm version of the marked list construction. -/
theorem marked {α : Type} [Fintype α] [DecidableEq J] (D : I ↪ F) (E : J ↪ F) (π : I → J)
    {m j t L B : ℕ} (hm : 0 < m) (hj : 0 < j) (ht : j < t)
    (hp : ∀ i, D i ^ m = E (π i)) (hfib : ∀ a, (univ.filter fun i => π i = a).card = m)
    (u : J → F) (rep : α → F[X]) (hin : Function.Injective rep)
    (hd : ∀ w, (rep w).natDegree < j + 1) (S : α → Finset J)
    (hS : ∀ w, (S w).card = t) (hfit : ∀ w, ∀ i ∈ S w, u i = (rep w).eval (E i))
    (hkeep : Fintype.card J * L < Fintype.card α * (Fintype.card J - t))
    (hroom : j * (L + 1).choose 2 < (Fintype.card F - Fintype.card J) * (L + 1 - B)) :
    ∃ (v₀ v₁ : I → F) (vals : Finset F), B < vals.card ∧ ∀ γ ∈ vals,
      ∃ R : Finset I, R.card = t * m + (m - 1) ∧
      (∃ p : F[X], p.natDegree < j * m ∧ ∀ i ∈ R, p.eval (D i) = v₀ i + γ * v₁ i) ∧
      ¬ ∃ b : F[X], b.natDegree < j * m ∧ ∀ i ∈ R, b.eval (D i) = v₁ i := by
  obtain ⟨v₀,v₁,vals,hsep,hvals⟩ := marked_band D E π (extra := 0) (by decide) hm hj ht hp hfib u rep hin hd S hS hfit
    hkeep hroom
  refine ⟨v₀,v₁,vals,hsep,fun γ hγ => ?_⟩
  obtain ⟨R,hR,hp',hne⟩ := hvals γ hγ
  refine ⟨R,hR,hp',?_⟩
  rintro ⟨b,hb,he⟩
  have bound := Nat.mul_le_mul_right m ht
  rw [Nat.succ_mul] at bound
  exact hne ⟨b, by omega, he⟩

#print axioms marked

/-- A quotient list in dimension `j + 1` forces an MCA failure in every dimension
from `j*m + extra` to `t*m - 1`, inclusive. The extra degree buys the whole reserved fiber.
The two integer inequalities pay respectively for a reserved fiber and evaluation collisions. -/
theorem transfer_padded [Nonempty I] [DecidableEq J] (D : I ↪ F) (E : J ↪ F) (π : I → J)
    {m j t A L B k extra : ℕ} (hextra : extra ≤ 1) (hm : 0 < m) (hj : 0 < j) (ht : j < t) (htn : t ≤ Fintype.card J)
    (hp : ∀ i, D i ^ m = E (π i)) (hfib : ∀ a, (univ.filter fun i => π i = a).card = m)
    (hlist : (A : ℕ∞) < Lambda (ReedSolomon.code E (j + 1) : Set (J → F))
      (((Fintype.card J - t : ℕ) : ℝ) / (Fintype.card J : ℝ)))
    (hkeep : Fintype.card J * L < (A + 1) * (Fintype.card J - t))
    (hroom : j * (L + 1).choose 2 < (Fintype.card F - Fintype.card J) * (L + 1 - B))
    (lo : j*m + extra ≤ k) (hi : k < t*m)
    (δ : ℝ≥0) (hδ : (1 - δ) * Fintype.card I ≤ ((t * m + (m - 1 + extra) : ℕ) : ℝ≥0)) :
    ((B + 1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ := by
  classical
  let C := (ReedSolomon.code E (j + 1) : Set (J → F))
  let r := (((Fintype.card J-t : ℕ) : ℝ)/(Fintype.card J:ℝ))
  obtain ⟨u,W,hW,hlarge⟩ : ∃ (u : J → F) (W : Finset (J → F)),
      (∀ c ∈ W, c ∈ closeCodewordsRel C u r) ∧ A < W.card := by
    by_contra! h
    exact (not_le_of_gt hlist) (Lambda_le_of_forall_finset_card_le fun u W hW => h u W hW)
  obtain ⟨V,hVW,hV⟩ := exists_subset_card_eq (show A + 1 ≤ W.card by omega)
  have hclose (w : V) := hW w (hVW w.property)
  have hex (w : V) := ReedSolomon.mem_code_iff_eval_of_ne_zero.mp
    (mem_closeCodewordsRel_iff.mp (hclose w)).1
  choose rep hd he using hex
  have hin : Function.Injective rep := by
    intro a b hab
    apply Subtype.ext
    funext i
    exact ((he a i).symm.trans (congrArg (eval (E i)) hab)).trans (he b i)
  have support (w : V) : ∃ S : Finset J, S.card = t ∧ ∀ i ∈ S, u i = (rep w).eval (E i) := by
    have hw := (mem_closeCodewordsRel_iff.mp (hclose w)).2
    have hn := lt_of_lt_of_le (Nat.zero_lt_of_lt ht) htn
    have hr : r = 1 - (t : ℝ) / Fintype.card J := by
      dsimp [r]
      rw [Nat.cast_sub htn,sub_div,div_self (by exact_mod_cast hn.ne')]
    rw [hr] at hw
    have htS : t ≤ (univ.filter fun i => (w : J → F) i = u i).card := by
      exact_mod_cast (relHammingDist_le_one_sub_div_iff hn).mp hw
    obtain ⟨S,hS,hs⟩ := exists_subset_card_eq htS
    exact ⟨S,hs,fun i hi => (mem_filter.mp (hS hi)).2.symm.trans (he w i).symm⟩
  choose S hS hfit using support
  obtain ⟨v₀,v₁,vals,hsep,hvals⟩ := marked_band D E π hextra hm hj ht hp hfib u rep hin hd S hS hfit
    (L := L) (B := B) (by rw [Fintype.card_coe,hV]; exact hkeep) hroom
  have lo := MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set
    (ReedSolomon.code D k : Set (I → F)) δ ![v₀,v₁] vals (by
      intro γ hγ
      obtain ⟨R,hR,⟨p,hp',heval⟩,hne⟩ := hvals γ hγ
      refine ⟨R, by rwa [hR], ⟨fun i => p.eval (D i),
        ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval _ (hp'.trans_le lo)
          (fun _ => rfl), ?_⟩, ?_⟩
      · intro i hi
        exact heval i hi
      · rintro ⟨_,_,v,hv,hjoint⟩
        let : NeZero k := ⟨((Nat.mul_pos hj hm).trans_le (by omega : j*m ≤ k)).ne'⟩
        obtain ⟨b,hb,he'⟩ := ReedSolomon.mem_code_iff_eval_of_ne_zero.mp hv
        exact hne ⟨b,by omega,fun i hi => (he' i).trans (hjoint i hi).2⟩)
  apply le_trans _ lo
  apply ENNReal.div_le_div_right
  exact_mod_cast (show B + 1 ≤ vals.card from hsep)

/-- A quotient list in dimension `j + 1` forces an MCA failure in every dimension
from `j*m` to `t*m - 1`, inclusive.
The two integer inequalities pay respectively for a reserved fiber and evaluation collisions. -/
theorem transfer_band [Nonempty I] [DecidableEq J] (D : I ↪ F) (E : J ↪ F) (π : I → J)
    {m j t A L B k : ℕ} (hm : 0 < m) (hj : 0 < j) (ht : j < t) (htn : t ≤ Fintype.card J)
    (hp : ∀ i, D i ^ m = E (π i)) (hfib : ∀ a, (univ.filter fun i => π i = a).card = m)
    (hlist : (A : ℕ∞) < Lambda (ReedSolomon.code E (j + 1) : Set (J → F))
      (((Fintype.card J - t : ℕ) : ℝ) / (Fintype.card J : ℝ)))
    (hkeep : Fintype.card J * L < (A + 1) * (Fintype.card J - t))
    (hroom : j * (L + 1).choose 2 < (Fintype.card F - Fintype.card J) * (L + 1 - B))
    (lo : j*m ≤ k) (hi : k < t*m)
    (δ : ℝ≥0) (hδ : (1 - δ) * Fintype.card I ≤ ((t * m + (m - 1) : ℕ) : ℝ≥0)) :
    ((B + 1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ :=
  transfer_padded D E π (extra := 0) (by decide) hm hj ht htn hp hfib hlist hkeep hroom
    lo hi δ hδ

#print axioms transfer_padded
#print axioms transfer_band

/-- A quotient list in dimension `j + 1` forces an MCA failure in dimension `jm`.
The two integer inequalities pay respectively for a reserved fiber and evaluation collisions. -/
theorem transfer [Nonempty I] [DecidableEq J] (D : I ↪ F) (E : J ↪ F) (π : I → J)
    {m j t A L B : ℕ} (hm : 0 < m) (hj : 0 < j) (ht : j < t) (htn : t ≤ Fintype.card J)
    (hp : ∀ i, D i ^ m = E (π i)) (hfib : ∀ a, (univ.filter fun i => π i = a).card = m)
    (hlist : (A : ℕ∞) < Lambda (ReedSolomon.code E (j + 1) : Set (J → F))
      (((Fintype.card J - t : ℕ) : ℝ) / (Fintype.card J : ℝ)))
    (hkeep : Fintype.card J * L < (A + 1) * (Fintype.card J - t))
    (hroom : j * (L + 1).choose 2 < (Fintype.card F - Fintype.card J) * (L + 1 - B))
    (δ : ℝ≥0) (hδ : (1 - δ) * Fintype.card I ≤ ((t * m + (m - 1) : ℕ) : ℝ≥0)) :
    ((B + 1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) (ReedSolomon.code D (j * m) : Set (I → F)) δ := by
  exact transfer_band D E π hm hj ht htn hp hfib hlist hkeep hroom le_rfl
    (Nat.mul_lt_mul_of_pos_right ht hm) δ hδ

#print axioms transfer
end ProximityGap.PaddedDeepMca
