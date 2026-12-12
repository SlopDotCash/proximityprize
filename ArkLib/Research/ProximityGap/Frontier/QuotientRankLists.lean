/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.Polynomial.FiniteDomainQuotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Counting supports by the rank of simultaneous fibre moments

Each qualifying set of columns admits a dependence with no zero coefficients.
Delete a column appearing in one such set and contract the same column in the
sets that contain it. Both smaller problems retain the same rank surplus.
-/

namespace ProximityGap.QuotientRankLists

open Finset Module Submodule

variable {F I V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [DecidableEq I]

def cols (v : I → V) (S : Finset I) : Submodule F V := span F (v '' (S : Set I))

omit [FiniteDimensional F V] [DecidableEq I] in
theorem col_mem (v : I → V) {S : Finset I} {x : I} (hx : x ∈ S) :
    v x ∈ cols (F := F) v S := subset_span ⟨_, hx, rfl⟩

omit [FiniteDimensional F V] [DecidableEq I] in
theorem cols_mono (v : I → V) {S T : Finset I} (h : S ⊆ T) :
    cols (F := F) v S ≤ cols v T := span_mono (Set.image_mono h)

omit [FiniteDimensional F V] in
theorem cols_insert (v : I → V) (S : Finset I) (x : I) :
    cols (F := F) v (insert x S) = span F {v x} ⊔ cols v S := by
  simp only [cols, coe_insert, Set.image_insert_eq, span_insert]

/-- Each set is cyclic in the represented matroid modulo U.
No girth hypothesis or restriction on the field characteristic is needed. -/
theorem cyclic_bound (v : I → V) (S : Finset I) (A : Finset (Finset I))
    (U : Submodule F V) (j R : ℕ)
    (hr : finrank F U + j + R ≤ finrank F (U ⊔ cols v S : Submodule F V) + 1)
    (ha : ∀ T ∈ A, T ⊆ S ∧ T.card = j ∧
      ∀ x ∈ T, v x ∈ U ⊔ cols v (T.erase x)) :
    A.card ≤ (S.card - R).choose j := by
  induction S using Finset.strongInductionOn generalizing A U j with
  | _ S ih =>
    cases j with
    | zero =>
      have h : A ⊆ ({∅} : Finset (Finset I)) := by
        intro T hT
        exact mem_singleton.mpr (card_eq_zero.mp (ha T hT).2.1)
      simpa using card_le_card h
    | succ j =>
      by_cases empty : A = ∅
      · simp [empty]
      obtain ⟨T, ht⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by rw [(ha T ht).2.1]; omega)
      have xs := (ha T ht).1 hx
      let Y := S.erase x
      have sub : Y ⊂ S := erase_ssubset xs
      have dep : v x ∈ U ⊔ cols v Y := by
        exact (sup_le_sup_left (cols_mono v (erase_subset_erase x (ha T ht).1)) U)
          ((ha T ht).2.2 x hx)
      have total : U ⊔ cols v S = U ⊔ cols v Y := by
        have hS : S = insert x Y := (insert_erase xs).symm
        rw [hS, cols_insert, sup_left_comm, sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr dep)]
      rw [total] at hr
      have hdim : finrank F (U ⊔ cols v Y : Submodule F V) ≤ finrank F U + Y.card := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U (cols v Y)
        have h' : finrank F (cols (F := F) v Y) ≤ Y.card := by
          classical
          unfold cols
          rw [← coe_image]
          exact (finrank_span_finset_le_card (R := F) (Y.image v)).trans card_image_le
        omega
      have del := ih Y sub (A.filter fun t => x ∉ t) U (j+1) hr
        (by
          intro t ht
          obtain ⟨h, hxt⟩ := mem_filter.mp ht
          exact ⟨subset_erase.mpr ⟨(ha t h).1,hxt⟩, (ha t h).2⟩)
      let W := U ⊔ span F {v x}
      have hw : finrank F W ≤ finrank F U + 1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U (span F {v x})
        have h' : finrank F (span F {v x}) ≤ 1 := by
          rw [← Finset.coe_singleton]
          exact (finrank_span_finset_le_card (R := F) ({v x} : Finset V)).trans (by simp)
        unfold W
        omega
      have hw' : W ⊔ cols v Y = U ⊔ cols v Y := by
        unfold W
        rw [sup_assoc, ← cols_insert, show insert x Y = S from insert_erase xs, total]
      let B := A.filter fun t => x ∈ t
      have inj : Set.InjOn (fun t => Finset.erase t x) (B : Set (Finset I)) := by
        intro t ht t' ht' he
        simpa only [insert_erase (mem_filter.mp ht).2, insert_erase (mem_filter.mp ht').2] using
          congrArg (fun t => insert x t) he
      have con := ih Y sub (B.image fun t => t.erase x) W j (by rw [hw']; omega)
        (by
          intro t ht
          obtain ⟨b, hb, rfl⟩ := mem_image.mp ht
          obtain ⟨hb', hxb⟩ := mem_filter.mp hb
          refine ⟨erase_subset_erase x (ha b hb').1, ?_, ?_⟩
          · rw [card_erase_of_mem hxb, (ha b hb').2.1, Nat.succ_sub_one]
          · intro z hz
            have hxz : x ∈ b.erase z := mem_erase.mpr ⟨(mem_erase.mp hz).1.symm, hxb⟩
            unfold W
            rw [sup_assoc, ← cols_insert, erase_right_comm, insert_erase hxz]
            exact (ha b hb').2.2 z (mem_of_mem_erase hz))
      rw [card_image_of_injOn inj] at con
      have sz : S.card - R = (Y.card - R) + 1 := by
        have := card_pos.mpr (show S.Nonempty from ⟨x, xs⟩)
        have h : Y.card = S.card - 1 := card_erase_of_mem xs
        omega
      rw [sz, Nat.choose_succ_succ', ← card_filter_add_card_filter_not (fun t => x ∈ t)]
      exact Nat.add_le_add con del

omit [FiniteDimensional F V] in
/-- Convert a dependence supported exactly on T to the span condition. -/
theorem mem_rest (v : I → V) (T : Finset I) (c : I → F)
    (hc : ∀ x ∈ T, c x ≠ 0) (he : ∑ x ∈ T, c x • v x = 0)
    (x : I) (hx : x ∈ T) : v x ∈ cols (F := F) v (T.erase x) := by
  let U := cols (F := F) v (T.erase x)
  have hs : ∑ y ∈ T.erase x, c y • v y ∈ U :=
    U.sum_mem fun y hy => U.smul_mem _ (col_mem v hy)
  rw [← add_sum_erase T _ hx] at he
  have h := U.smul_mem (c x)⁻¹ (U.neg_mem hs)
  rw [← eq_neg_of_add_eq_zero_left he, inv_smul_smul₀ (hc x hx)] at h
  exact h

/-- Global list bound. An index may be any kind of candidate, including a
vector of polynomials. Only uniqueness on j sites and the dependencies matter. -/
theorem moment_count {A : Type} (v : I → V) (S : Finset I) (L : Finset A)
    (good : A → Finset I) (j R : ℕ)
    (rank : j + R ≤ finrank F (cols (F := F) v S) + 1)
    (sub : ∀ a ∈ L, good a ⊆ S)
    (uniq : ∀ a ∈ L, ∀ b ∈ L, ∀ T : Finset I, T.card = j →
      T ⊆ good a → T ⊆ good b → a = b)
    (dep : ∀ a ∈ L, ∀ T : Finset I, T.card = j → T ⊆ good a →
      ∃ c : I → F, (∀ x ∈ T, c x ≠ 0) ∧ ∑ x ∈ T, c x • v x = 0) :
    ∑ a ∈ L, (good a).card.choose j ≤ (S.card - R).choose j := by
  classical
  let sets := fun a => (good a).powersetCard j
  have dis : (L : Set A).PairwiseDisjoint sets := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro T ht hu
    obtain ⟨ht', hsz⟩ := mem_powersetCard.mp ht
    exact ne (uniq a ha b hb T hsz ht' (mem_powersetCard.mp hu).1)
  have h := cyclic_bound v S (L.biUnion sets) (⊥ : Submodule F V) j R
    (by
      rw [finrank_bot, zero_add]
      exact rank.trans (Nat.add_le_add_right (Submodule.finrank_mono le_sup_right) 1)) (by
      intro T ht
      obtain ⟨a, ha, ht⟩ := mem_biUnion.mp ht
      obtain ⟨hs, hj⟩ := mem_powersetCard.mp ht
      obtain ⟨c, hc, he⟩ := dep a ha T hj hs
      refine ⟨hs.trans (sub a ha), hj, ?_⟩
      intro x hx
      exact (le_sup_right : cols (F := F) v (T.erase x) ≤ (⊥ : Submodule F V) ⊔ _)
        (mem_rest v T c hc he x hx))
  rw [card_biUnion dis] at h
  simpa only [sets, card_powersetCard] using h

open Polynomial

noncomputable def weight (a : I → F) (T : Finset I) (i : I) : F :=
  (∏ z ∈ T.erase i, (a i - a z))⁻¹

theorem weight_ne {a : I → F} (ha : Function.Injective a) (T : Finset I) (i : I) :
    weight a T i ≠ 0 := by
  apply inv_ne_zero
  apply prod_ne_zero_iff.mpr
  intro z hz
  exact sub_ne_zero.mpr (ha.ne (mem_erase.mp hz).1.symm)

theorem lagrange_zero {a : I → F} (ha : Function.Injective a)
    (T : Finset I) (P : F[X]) (hP : P.natDegree + 1 < T.card) :
    ∑ i ∈ T, weight a T i * P.eval (a i) = 0 := by
  have h := Lagrange.coeff_eq_sum (s := T) (v := a) (P := P) ha.injOn
    (degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree < T.card by omega)))
  rw [coeff_eq_zero_of_natDegree_lt (by omega)] at h
  simpa only [weight, div_eq_mul_inv, mul_comm] using h.symm

variable {J : Type} [Fintype J] [DecidableEq J]

theorem split_weight (a : I → F) (D : I × J → F)
    (hf : ∀ i k t, (∏ z : J, (D (i,k) - D (t,z))) = a i - a t)
    (T : Finset I) (i : I) (hi : i ∈ T) (k : J) :
    weight D (T ×ˢ univ) (i,k) =
      weight a T i * weight (fun z => D (i,z)) univ k := by
  have split : (T ×ˢ (univ : Finset J)).erase (i,k) =
      ((T.erase i) ×ˢ univ) ∪ (({i} : Finset I) ×ˢ (univ.erase k)) := by
    ext ⟨x,y⟩
    simp only [mem_erase, mem_product, mem_univ, mem_union, mem_singleton]
    grind
  have dis : Disjoint ((T.erase i) ×ˢ (univ : Finset J))
      (({i} : Finset I) ×ˢ (univ.erase k)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_erase.mp (mem_product.mp hx).1).1 (mem_singleton.mp (mem_product.mp hy).1)
  unfold weight
  rw [split, prod_union dis, prod_product, prod_product, prod_singleton, mul_inv]
  simp only [hf]

omit [DecidableEq I] [DecidableEq J] in
/-- A complete power fibre has vanisher X^h - a. -/
theorem fibre_prod (a : I → F) (D : I × J ↪ F)
    (hp : ∀ i k, D (i,k) ^ Fintype.card J = a i) (hh : 0 < Fintype.card J) (i : I) (k : J)
    (t : I) : (∏ z : J, (D (i,k) - D (t,z))) = a i - a t := by
  let P : F[X] := ∏ z : J, (X - C (D (t,z)))
  let Q : F[X] := X ^ Fintype.card J - C (a t)
  have hP : P.IsMonicOfDegree (Fintype.card J) :=
    ⟨by simp [P], monic_prod_X_sub_C _ _⟩
  have hQ : Q.IsMonicOfDegree (Fintype.card J) :=
    ⟨natDegree_X_pow_sub_C _, monic_X_pow_sub_C _ hh.ne'⟩
  have eq : P = Q := by
    apply sub_eq_zero.mp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun z : J => D (t,z))
      (fun _ _ he => (Prod.mk.inj (D.injective he)).2)
    · intro z
      simp only [eval_sub, Q, eval_pow, eval_X, hp, eval_C, sub_self, sub_zero, P, eval_prod]
      exact prod_eq_zero (mem_univ z) (by simp)
    · exact hP.natDegree_sub_lt hh.ne' hQ
  simpa only [P, Q, eval_prod, eval_sub, eval_X, eval_C, eval_pow, hp] using
    congrArg (Polynomial.eval (D (i,k))) eq

/-- The Vandermonde rows followed by the simultaneous moments of an
arbitrary received word, using the intrinsic Lagrange weights on each fibre. -/
noncomputable def column (a : I → F) (D : I × J → F) (w : I × J → F)
    (j u : ℕ) (i : I) : Fin (j-1) ⊕ Fin u → F
  | .inl r => a i ^ r.val
  | .inr l => ∑ k : J, weight (fun z => D (i,z)) univ k * (D (i,k)^l.val * w (i,k))

theorem dependence (a : I ↪ F) (D : I × J ↪ F) (w : I × J → F)
    (hp : ∀ i k, D (i,k) ^ Fintype.card J = a i) {j d : ℕ}
    (hd : d < j * Fintype.card J)
    (T : Finset I) (ht : T.card = j) (P : F[X]) (hP : P.natDegree < d)
    (hit : ∀ i ∈ T, ∀ k, P.eval (D (i,k)) = w (i,k)) :
    ∑ i ∈ T, weight a T i • column a D w j (j * Fintype.card J - d) i = 0 := by
  funext r
  rw [Finset.sum_apply]
  cases r with
  | inl l =>
    have h : (X ^ l.val : F[X]).natDegree + 1 < T.card := by
      rw [natDegree_X_pow, ht]; omega
    simpa only [Pi.smul_apply, smul_eq_mul, column, Pi.zero_apply, eval_pow, eval_X] using
      lagrange_zero a.injective T _ h
  | inr l =>
    have hh : 0 < Fintype.card J := Nat.pos_of_ne_zero (fun h => by simp [h] at hd)
    have deg : (X ^ l.val * P).natDegree + 1 < (T ×ˢ (univ : Finset J)).card := by
      rw [card_product, ht, card_univ]
      apply lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le _)
      rw [natDegree_X_pow]
      omega
    have hz := lagrange_zero D.injective _ _ deg
    rw [sum_product] at hz
    refine Eq.trans (sum_congr rfl ?_) hz
    intro i hi
    simp only [Pi.smul_apply, smul_eq_mul, column, mul_sum, eval_mul, eval_pow, eval_X,
      hit i hi, split_weight a D (fibre_prod a D hp hh) T i hi, mul_assoc]

/-- Arbitrary-centre quotient-fibre inequality. The candidate parameter may
include auxiliary data, provided the polynomial determines the candidate. -/
theorem list_bound {A : Type} (a : I ↪ F) (D : I × J ↪ F) (w : I × J → F)
    (hp : ∀ i k, D (i,k) ^ Fintype.card J = a i) (S : Finset I)
    (L : Finset A) (P : A → F[X]) (good : A → Finset I) (j d R : ℕ)
    (hd : d < j * Fintype.card J) (hinj : Set.InjOn P (L : Set A))
    (hP : ∀ f ∈ L, (P f).natDegree < d)
    (sub : ∀ f ∈ L, good f ⊆ S)
    (hit : ∀ f ∈ L, ∀ i ∈ good f, ∀ k, (P f).eval (D (i,k)) = w (i,k))
    (rank : j + R ≤ finrank F (cols (F := F)
      (column a D w j (j * Fintype.card J - d)) S) + 1) :
    ∑ f ∈ L, (good f).card.choose j ≤ (S.card - R).choose j := by
  apply moment_count _ S L good j R rank sub
  · intro f hf g hg T ht hf' hg'
    apply hinj hf hg
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun p : T × J => D (p.1.val,p.2))
    · intro x y he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (D.injective he)
      exact Prod.ext (Subtype.ext h₁) h₂
    · intro x
      exact (hit f hf _ (hf' x.1.prop) _).trans (hit g hg _ (hg' x.1.prop) _).symm
    · rw [Fintype.card_prod, Fintype.card_coe, ht]
      exact lt_trans (max_lt (hP f hf) (hP g hg)) hd
  · intro f hf T ht hs
    exact ⟨weight a T, fun i _ => weight_ne a.injective _ i,
      dependence a D w hp hd T ht (P f) (hP f hf) (fun i hi => hit f hf i (hs hi))⟩

#print axioms list_bound


/-- Interleaved version. Every channel uses the same dependence coefficients,
so we stack all channels and charge for the rank of the combined columns. -/
theorem interleaved_bound {K : Type} [Fintype K] (a : I ↪ F) (D : I × J ↪ F)
    (w : K → I × J → F) (hp : ∀ i k, D (i,k) ^ Fintype.card J = a i)
    (S : Finset I) (L : Finset (K → F[X])) (good : (K → F[X]) → Finset I)
    (j d R : ℕ) (hd : d < j * Fintype.card J)
    (deg : ∀ f ∈ L, ∀ c, (f c).natDegree < d)
    (sub : ∀ f ∈ L, good f ⊆ S)
    (hit : ∀ f ∈ L, ∀ i ∈ good f, ∀ c k, (f c).eval (D (i,k)) = w c (i,k))
    (rank : j + R ≤ finrank F (cols (F := F)
      (fun i c => column a D (w c) j (j * Fintype.card J - d) i) S) + 1) :
    ∑ f ∈ L, (good f).card.choose j ≤ (S.card - R).choose j := by
  apply moment_count _ S L good j R rank sub
  · intro f hf g hg T ht hf' hg'
    funext c
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun p : T × J => D (p.1.val,p.2))
    · intro x y he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (D.injective he)
      exact Prod.ext (Subtype.ext h₁) h₂
    · intro x
      exact (hit f hf _ (hf' x.1.prop) c _).trans (hit g hg _ (hg' x.1.prop) c _).symm
    · rw [Fintype.card_prod, Fintype.card_coe, ht]
      exact lt_trans (max_lt (deg f hf c) (deg g hg c)) hd
  · intro f hf T ht hs
    refine ⟨weight a T, fun i _ => weight_ne a.injective _ i, ?_⟩
    funext c
    rw [Finset.sum_apply]
    exact dependence a D (w c) hp hd T ht (f c) (deg f hf c)
      (fun i hi => hit f hf i (hs hi) c)

#print axioms interleaved_bound
variable [DecidableEq F]

/-- Ordinary fibres where every unmasked coordinate agrees. -/
noncomputable def goodFibres (D : I × J → F) (S : Finset I)
    (w : F → F) (B : Finset F) (P : F[X]) : Finset I := by
  classical
  exact S.filter fun i => ∀ k, D (i,k) ∉ B → P.eval (D (i,k)) = w (D (i,k))

/-- The transformed word uses only the centre, the shared hits and the mask. -/
noncomputable def masked (w : F → F) (C B : Finset F) (x : F) : F :=
  (Lagrange.nodal B id).eval x *
    ((w x - (Lagrange.interpolate C id w).eval x) / (Lagrange.nodal C id).eval x)

/-- The global upper bound after shortening at C and masking B.
The centre is arbitrary. The ordinary fibres need only avoid C. -/
theorem masked_bound (a : I ↪ F) (D : I × J ↪ F)
    (hp : ∀ i k, D (i,k) ^ Fintype.card J = a i)
    (S : Finset I) (C B : Finset F) (w : F → F)
    (L : Finset F[X]) (j k R : ℕ)
    (hc : C.card < k) (hd : k - C.card + B.card < j * Fintype.card J)
    (avoid : ∀ i ∈ S, ∀ z, D (i,z) ∉ C)
    (deg : ∀ f ∈ L, f.natDegree < k)
    (fixed : ∀ f ∈ L, ∀ x ∈ C, f.eval x = w x)
    (rank : j + R ≤ finrank F (cols (F := F)
      (column a D (masked w C B ∘ D) j (j * Fintype.card J - (k - C.card + B.card))) S) + 1) :
    ∑ f ∈ L, (goodFibres D S w B f).card.choose j ≤ (S.card - R).choose j := by
  let f₀ := Lagrange.interpolate C id w
  let Z := Lagrange.nodal C id
  let H := Lagrange.nodal B id
  let Q (f : F[X]) := (f - f₀) /ₘ Z
  have rel (f) (hf : f ∈ L) : Z * Q f = f - f₀ := by
    have dv : Z ∣ f - f₀ := by
      apply zeroOn_iff_nodal_dvd.mp
      intro x hx
      rw [eval_sub, fixed f hf x hx, sub_eq_zero]
      exact (Lagrange.eval_interpolate_at_node w Function.injective_id.injOn hx).symm
    obtain ⟨g, hg⟩ := dv
    unfold Q
    rw [hg, mul_divByMonic_cancel_left _ (show Z.Monic from Lagrange.nodal_monic)]
  have df : f₀.natDegree < k := by
    have h : f₀.natDegree ≤ C.card - 1 :=
      natDegree_le_of_degree_le (Lagrange.degree_interpolate_le w Function.injective_id.injOn)
    omega
  refine list_bound a D (masked w C B ∘ D) hp S L (fun f => H * Q f)
    (goodFibres D S w B) j (k - C.card + B.card) R hd ?_ ?_ ?_ ?_ rank
  · intro f hf g hg eq
    have hq : Q f = Q g := mul_left_cancel₀ (show H ≠ 0 from Lagrange.nodal_ne_zero) eq
    exact sub_left_inj.mp (show f - f₀ = g - f₀ by rw [← rel f hf, ← rel g hg, hq])
  · intro f hf
    have h := natDegree_sub_le f f₀ |>.trans_lt (max_lt (deg f hf) df)
    apply lt_of_le_of_lt natDegree_mul_le
    unfold H Q Z
    rw [Lagrange.natDegree_nodal, natDegree_divByMonic _ Lagrange.nodal_monic,
      Lagrange.natDegree_nodal]
    omega
  · intro f _
    exact filter_subset _ _
  · intro f hf i hi z
    unfold goodFibres at hi
    obtain ⟨hs, he⟩ := mem_filter.mp hi
    simp only [eval_mul, Function.comp_apply, masked]
    by_cases hb : D (i,z) ∈ B
    · have hz : (Lagrange.nodal B id).eval (D (i,z)) = 0 :=
        Lagrange.eval_nodal_at_node (v := id) hb
      simp [H, hz]
    · apply congrArg ((H.eval (D (i,z))) * ·)
      have hz : Z.eval (D (i,z)) ≠ 0 := Lagrange.eval_nodal_not_at_node
        (fun _ h heq => avoid i hs z (heq.symm ▸ h))
      apply (eq_div_iff hz).mpr
      have h := congrArg (Polynomial.eval (D (i,z))) (rel f hf)
      rw [eval_mul, eval_sub, he z hb] at h
      rw [mul_comm]
      exact h

#print axioms masked_bound

/-- Each member with at least t good fibres contributes at least t.choose j. -/
theorem many_hits {A : Type} (L : Finset A) (good : A → Finset I) (j t : ℕ)
    (ht : ∀ f ∈ L, t ≤ (good f).card) :
    L.card * t.choose j ≤ ∑ f ∈ L, (good f).card.choose j := by
  simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum (s := L) (fun f hf => Nat.choose_le_choose j (ht f hf)))

/-- The sponsor configurations (ordinary sites, test size, maximum surplus). -/
def sponsor (s j r : ℕ) : Prop :=
  (s = 254 ∧ j = 130 ∧ r = 85) ∨ (s = 511 ∧ j = 132 ∧ r = 340) ∨
  (s = 255 ∧ j = 33 ∧ r = 49) ∨ (s = 511 ∧ j = 33 ∧ r = 305)

def blsBudget : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513 / 2 ^ 128

theorem sponsor_arithmetic {s j r : ℕ} (pr : sponsor s j r) :
    (s - (r + 1)).choose j ≤ blsBudget ∧ blsBudget < (s - r).choose j := by
  rcases pr with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

/-- Over-budget lists with the indicated shared hits and nearly full fibres
force low rank of the matrix of the fixed centre. No rank input is needed. -/
theorem sponsor_rank (a : I ↪ F) (D : I × J ↪ F)
    (hp : ∀ i k, D (i,k) ^ Fintype.card J = a i)
    (S : Finset I) (C B : Finset F) (w : F → F)
    (L : Finset F[X]) (j k r : ℕ)
    (hc : C.card < k) (hd : k - C.card + B.card < j * Fintype.card J)
    (avoid : ∀ i ∈ S, ∀ z, D (i,z) ∉ C)
    (deg : ∀ f ∈ L, f.natDegree < k)
    (fixed : ∀ f ∈ L, ∀ x ∈ C, f.eval x = w x)
    (pr : sponsor S.card j r) (large : blsBudget < L.card)
    (hits : ∀ f ∈ L, j ≤ (goodFibres D S w B f).card) :
    finrank F (cols (F := F)
      (column a D (masked w C B ∘ D) j (j * Fintype.card J - (k - C.card + B.card))) S) + 1
      ≤ j + r := by
  by_contra! high
  have bound := masked_bound a D hp S C B w L j k (r + 1) hc hd avoid deg fixed
    (by rw [← Nat.add_assoc]; exact high)
  have h := many_hits L (goodFibres D S w B) j j hits
  rw [Nat.choose_self, mul_one] at h
  exact large.not_ge (h.trans (bound.trans (sponsor_arithmetic pr).1))

#print axioms sponsor_rank

#print axioms cyclic_bound
end ProximityGap.QuotientRankLists
