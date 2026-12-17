/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # The sharp eight-site cubic list in characteristic three

For every set of eight distinct points, the largest list of cubics with
at least five agreements has size at most eight. In characteristic three
equality holds on the eighth roots of unity. The word is the fifth power.
Its eight decoders come from a single factorization and the construction
works over extension fields. This is a local list statement.
-/

set_option autoImplicit false
noncomputable section
open Polynomial Finset

namespace ProximityGap.SixteenCubicCharacteristicThree

private theorem packing {I K : Type*} [DecidableEq K] (L : Finset I) (S : Finset K)
    (hS : S.card = 8) (M : I → Finset K) (sub : ∀ f ∈ L, M f ⊆ S)
    (size : ∀ f ∈ L, (M f).card = 3)
    (cross : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (M f ∩ M g).card ≤ 1) :
    L.card ≤ 8 := by
  classical
  have bound (x : K) (hx : x ∈ S) : (L.filter (fun f => x ∈ M f)).card ≤ 3 := by
    let incident := L.filter (fun f => x ∈ M f)
    have dis : (incident : Set I).PairwiseDisjoint (fun f => (M f).erase x) := by
      intro f hf g hg hfg
      obtain ⟨hf, hxf⟩ := mem_filter.mp hf
      obtain ⟨hg, hxg⟩ := mem_filter.mp hg
      apply disjoint_left.mpr
      intro y hyf hyg
      obtain ⟨hne, hyf⟩ := mem_erase.mp hyf
      have hpair : ({y, x} : Finset K) ⊆ M f ∩ M g := by
        simpa only [insert_subset_iff, singleton_subset_iff] using
          And.intro (mem_inter.mpr ⟨hyf, (mem_erase.mp hyg).2⟩) (mem_inter.mpr ⟨hxf, hxg⟩)
      have hh := (card_le_card hpair).trans (cross f hf g hg hfg)
      simp [hne] at hh
    have inside : incident.biUnion (fun f => (M f).erase x) ⊆ S.erase x := by
      intro y hy
      obtain ⟨f, hf, hy⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp hy).1, sub f (mem_filter.mp hf).1 (mem_erase.mp hy).2⟩
    have deg (f : I) (hf : f ∈ incident) : ((M f).erase x).card = 2 := by
      obtain ⟨hf, hh⟩ := mem_filter.mp hf
      rw [card_erase_of_mem hh, size f hf]
    have h := card_le_card inside
    rw [card_biUnion dis, card_erase_of_mem hx, hS, sum_congr rfl deg, sum_const,
      smul_eq_mul] at h
    change incident.card ≤ 3
    omega
  have count (f : I) (hf : f ∈ L) : (S.filter (fun x => x ∈ M f)).card = 3 := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (sub f hf), size f hf]
  have h := sum_le_sum bound
  simp_rw [card_filter] at h
  rw [sum_comm] at h
  simp_rw [← card_filter] at h
  rw [sum_congr rfl count, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hS] at h
  omega

variable {F : Type*} [Field F] [DecidableEq F]

/-- The upper bound needs neither a smooth domain nor a characteristic assumption. -/
theorem eight_upper (S : Finset F) (hS : S.card = 8) (w : F → F) (L : Finset F[X])
    (deg : ∀ f ∈ L, f.natDegree ≤ 3)
    (hits : ∀ f ∈ L, 5 ≤ (S.filter fun x => f.eval x = w x).card) : L.card ≤ 8 := by
  classical
  have choose_hits (f : F[X]) (hf : f ∈ L) :
      ∃ A : Finset F, A ⊆ S ∧ A.card = 5 ∧ ∀ x ∈ A, f.eval x = w x := by
    obtain ⟨A, hs, hc⟩ := exists_subset_card_eq (hits f hf)
    exact ⟨A, fun _ hx => (mem_filter.mp (hs hx)).1, hc,
      fun _ hx => (mem_filter.mp (hs hx)).2⟩
  let A (f : F[X]) := if h : f ∈ L then (choose_hits f h).choose else ∅
  have spec (f : F[X]) (hf : f ∈ L) :
      A f ⊆ S ∧ (A f).card = 5 ∧ ∀ x ∈ A f, f.eval x = w x := by
    simpa only [A, dite_eq_left hf] using (choose_hits f hf).choose_spec
  apply packing L S hS (fun f => S \ A f) (fun _ _ => sdiff_subset)
  · intro f hf
    obtain ⟨hs, hc, _⟩ := spec f hf
    rw [card_sdiff_of_subset hs, hS, hc]
  intro f hf g hg hfg
  obtain ⟨sf, cf, ef⟩ := spec f hf
  obtain ⟨sg, cg, eg⟩ := spec g hg
  have hcap : (A f ∩ A g).card ≤ 3 := by
    by_contra! h
    exact hfg (eq_of_natDegree_lt_card_of_eval_eq' f g (A f ∩ A g)
      (fun i hi => (ef i (mem_inter.mp hi).1).trans (eg i (mem_inter.mp hi).2).symm)
      (lt_of_le_of_lt (max_le (deg f hf) (deg g hg)) h))
  have hcard := card_union_add_card_inter (A f) (A g)
  have comp : (S \ A f) ∩ (S \ A g) = S \ (A f ∪ A g) := by
    ext x
    simp only [mem_inter, mem_sdiff, mem_union]
    tauto
  rw [comp, card_sdiff_of_subset (union_subset sf sg)]
  omega

/-- The cubic with the three exceptional sites on a trace line. -/
def decoder (a : F) : F[X] :=
  C (a ^ 2) * X ^ 3 - C (a ^ 3) * X ^ 2 - C (a ^ 4) * X - C (a ^ 5)

omit [DecidableEq F] in
theorem degree_bound (a : F) : (decoder a).natDegree ≤ 3 := by
  unfold decoder
  compute_degree!

omit [DecidableEq F] in
theorem factorization (h3 : (3 : F) = 0) (a x : F) :
    (x ^ 3 + a ^ 2 * x - a ^ 3) * (x ^ 5 - (decoder a).eval x) = x ^ 8 - a ^ 8 := by
  simp only [decoder, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination (a ^ 5 * x ^ 3) * h3

omit [DecidableEq F] in
private theorem roots_bound (p : F[X]) (n : ℕ) (hp : p ≠ 0) (hd : p.natDegree ≤ n)
    (S : Finset F) (he : ∀ x ∈ S, p.eval x = 0) : S.card ≤ n := by
  by_contra! h
  exact hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p S he (hd.trans_lt h))

theorem five_upper (S : Finset F) (f : F[X]) (hf : f.natDegree ≤ 3) :
    (S.filter (fun x => f.eval x = x ^ 5)).card ≤ 5 := by
  apply roots_bound (X ^ 5 - f) 5
  · intro h
    have hh := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_X_pow] at hh
    omega
  · exact (natDegree_sub_le _ _).trans (max_le (by simp) (by omega))
  · intro x hx
    simp only [eval_sub, eval_pow, eval_X, (mem_filter.mp hx).2, sub_self]

theorem exact_hits (h3 : (3 : F) = 0) (S : Finset F) (hS : S.card = 8)
    (roots : ∀ x ∈ S, x ^ 8 = 1) (a : F) (ha : a ∈ S) :
    (S.filter (fun x => (decoder a).eval x = x ^ 5)).card = 5 := by
  let T := S.filter (fun x => ¬ (decoder a).eval x = x ^ 5)
  have ht : T.card ≤ 3 := by
    apply roots_bound (X ^ 3 + C (a ^ 2) * X - C (a ^ 3)) 3
    · intro h
      have e := congrArg (fun p : F[X] => p.coeff 3) h
      simp only [coeff_sub, coeff_add, coeff_C_mul_X, coeff_X_pow, coeff_C, coeff_zero] at e
      norm_num at e
    · compute_degree!
    · intro x hx
      obtain ⟨hx, hn⟩ := mem_filter.mp hx
      have eq := factorization h3 a x
      rw [roots x hx, roots a ha, sub_self] at eq
      simpa only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] using
        (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr (Ne.symm hn))
  have part := card_filter_add_card_filter_not (s := S) (fun x => (decoder a).eval x = x ^ 5)
  have hu := five_upper S _ (degree_bound a)
  dsimp only [T] at ht
  omega

omit [DecidableEq F] in
private theorem parameter_unique {a b : F} (ha : a ^ 8 = 1) (h : decoder a = decoder b) :
    a = b := by
  have h₂ : a ^ 2 = b ^ 2 := by
    have e := congrArg (fun p : F[X] => p.coeff 3) h
    simp only [decoder, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at e
    simpa using e
  have h₃ : a ^ 3 = b ^ 3 := by
    have e := congrArg (fun p : F[X] => p.coeff 2) h
    simp only [decoder, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at e
    simpa using e
  have hn : a ≠ 0 := by
    intro hz
    simp [hz] at ha
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  calc
    a ^ 2 * a = a ^ 3 := by ring
    _ = b ^ 3 := h₃
    _ = b ^ 2 * b := by ring
    _ = a ^ 2 * b := by rw [h₂]

/-- Exactly eight distinct cubics attain five hits. Every cubic with at least
five hits on this word occurs in the displayed family. -/
theorem exact_list (h3 : (3 : F) = 0) (S : Finset F) (hS : S.card = 8)
    (roots : ∀ x ∈ S, x ^ 8 = 1) :
    (S.image decoder).card = 8 ∧ ∀ f : F[X],
      f ∈ S.image decoder ↔ f.natDegree ≤ 3 ∧
        5 ≤ (S.filter (fun x => f.eval x = x ^ 5)).card := by
  classical
  have hc : (S.image decoder).card = 8 :=
    (card_image_iff.mpr (fun a ha _ _ h => parameter_unique (roots a ha) h)).trans hS
  have sound (f : F[X]) (hf : f ∈ S.image decoder) :
      f.natDegree ≤ 3 ∧ 5 ≤ (S.filter (fun x => f.eval x = x ^ 5)).card := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
    exact ⟨degree_bound a, (exact_hits h3 S hS roots a ha).ge⟩
  refine ⟨hc, fun f => ⟨sound f, fun hf => ?_⟩⟩
  by_contra hn
  have h := eight_upper S hS (fun x => x ^ 5) (insert f (S.image decoder))
    (fun g hg => (mem_insert.mp hg).elim (fun e => e.symm ▸ hf.1) (fun h => (sound g h).1))
    (fun g hg => (mem_insert.mp hg).elim (fun e => e.symm ▸ hf.2) (fun h => (sound g h).2))
  rw [card_insert_of_notMem hn, hc] at h
  omega

#print axioms eight_upper
#print axioms factorization
#print axioms five_upper
#print axioms exact_hits
#print axioms exact_list

end ProximityGap.SixteenCubicCharacteristicThree
