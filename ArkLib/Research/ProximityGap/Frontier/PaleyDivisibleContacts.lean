/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Max
import Mathlib.FieldTheory.Finite.Basic

/-!
# Simultaneous restrictions on the column set of a Paley rectangle

On the Boolean cube, extending a solution of polynomial equations over a finite
field to a maximal solution leaves at most (field size - 1) times the sum of
the degrees unselected. The auxiliary field can differ from the label field.
-/

namespace ProximityGap.PaleyDivisibleContacts

open Finset MvPolynomial

variable {α ι K : Type*} [DecidableEq α] [Field K]

/-- Coordinates of the Boolean vertex of a set of labels. -/
def vertex (S : Finset α) (i : α) : K := if i ∈ S then 1 else 0

private theorem alternating (S V : Finset α) (P : MvPolynomial α K)
    (h : P.totalDegree < V.card) :
    ∑ T ∈ V.powerset, (-1 : K) ^ T.card * eval (vertex (S ∪ T)) P = 0 := by
  classical
  simp_rw [eval_eq, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro d hd
  have hcard : d.support.card ≤ P.totalDegree := by
    refine le_trans ?_ (le_totalDegree hd)
    simp only [Finsupp.sum]
    calc
      _ = ∑ _i ∈ d.support, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  obtain ⟨i, hi, hout⟩ : ∃ i ∈ V, i ∉ d.support := by
    by_contra! hsub
    exact (not_le.mpr h) ((card_le_card hsub).trans hcard)
  conv_lhs => arg 1; rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase i V), ← sum_add_distrib]
  apply sum_eq_zero
  intro T hT
  have hiT : i ∉ T := fun ht => notMem_erase i V (mem_powerset.mp hT ht)
  have eq : (∏ j ∈ d.support, vertex (K := K) (S ∪ insert i T) j ^ d j) =
      ∏ j ∈ d.support, vertex (S ∪ T) j ^ d j := by
    refine prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := by rintro rfl; contradiction
    simp [vertex, hji]
  rw [eq, card_insert_of_notMem hiT, pow_succ, mul_neg_one, neg_mul, add_neg_cancel]

/-- A maximal Boolean solution misses at most the degree of its indicator. -/
theorem extend [Fintype K] (V : Finset α) (I : Finset ι) (P : ι → MvPolynomial α K)
    (hzero : ∀ i ∈ I, eval 0 (P i) = 0) :
    ∃ S ⊆ V, V.card ≤ S.card + (Fintype.card K - 1) * (∑ i ∈ I, (P i).totalDegree) ∧
      ∀ i ∈ I, eval (vertex S) (P i) = 0 := by
  classical
  let good (S : Finset α) := ∀ i ∈ I, eval (vertex S) (P i) = 0
  have he : (V.powerset.filter good).Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    have h : vertex (K := K) (∅ : Finset α) = 0 := by ext; simp [vertex]
    simpa only [good, h] using hzero
  obtain ⟨S, hS, hm⟩ := exists_max_image _ card he
  obtain ⟨hs, hg⟩ := mem_filter.mp hS
  have hsv := mem_powerset.mp hs
  refine ⟨S, hsv, ?_, hg⟩
  let q := Fintype.card K - 1
  let F : MvPolynomial α K := ∏ i ∈ I, (1 - P i ^ q)
  have hf : F.totalDegree ≤ q * ∑ i ∈ I, (P i).totalDegree := by
    refine (totalDegree_finsetProd I _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_pow _ _))
  have hq : q ≠ 0 := Nat.sub_ne_zero_of_lt (Fintype.one_lt_card)
  have hval : eval (vertex S) F = 1 := by
    simp only [F, map_prod, map_sub, map_one, map_pow]
    exact prod_eq_one fun i hi => by rw [hg i hi, zero_pow hq, sub_zero]
  by_contra! h
  have hd : F.totalDegree < (V \ S).card := by
    rw [card_sdiff_of_subset hsv]
    unfold q at hf
    omega
  have ha := alternating S (V \ S) F hd
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at ha
  · simp [hval] at ha
  intro T ht hne
  have ht' := mem_powerset.mp ht
  have hbad : ¬good (S ∪ T) := by
    intro hu
    have hh := hm (S ∪ T) (mem_filter.mpr
      ⟨mem_powerset.mpr (union_subset hsv (ht'.trans sdiff_subset)), hu⟩)
    have hdis : Disjoint S T := disjoint_sdiff.mono_right ht'
    rw [card_union_of_disjoint hdis] at hh
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    omega
  obtain ⟨i, hi, hne'⟩ : ∃ i ∈ I, eval (vertex (S ∪ T)) (P i) ≠ 0 := by
    by_contra! h
    exact hbad h
  simp only [F, map_prod, map_sub, map_one, map_pow]
  rw [prod_eq_zero hi (by rw [show eval (vertex (S ∪ T)) (P i) ^ q = 1 from
    FiniteField.pow_card_sub_one_eq_one _ hne', sub_self]), mul_zero]

/-- Kill a prescribed family of linear statistics by deleting at most
(field size - 1) columns for each statistic. -/
theorem statistics [Fintype K] (V : Finset α) (I : Finset ι) (f : ι → α → K) :
    ∃ S ⊆ V, V.card ≤ S.card + (Fintype.card K - 1) * I.card ∧
      ∀ i ∈ I, ∑ b ∈ S, f i b = 0 := by
  classical
  let P (i : ι) : MvPolynomial α K := ∑ b ∈ V, C (f i b) * X b
  have hp : ∀ i ∈ I, eval 0 (P i) = 0 := by simp [P]
  obtain ⟨S, hs, hc, hg⟩ := extend V I P hp
  refine ⟨S, hs, hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _), ?_⟩
  · calc
      _ ≤ ∑ _i ∈ I, 1 := by
        refine sum_le_sum fun i _ => totalDegree_finsetSum_le fun b _ => ?_
        exact (totalDegree_mul _ _).trans (by simp)
      _ = _ := by simp
  intro i hi
  have h := hg i hi
  simpa [P, vertex, ← sum_filter, inter_eq_right.mpr hs] using h

/-- With the constant feature included, the restricted row space, including
the all-ones row, is totally isotropic for the auxiliary dot product. -/
theorem isotropic [Fintype K] (V : Finset α) (I : Finset ι) (f : ι → α → K) :
    ∃ S ⊆ V, V.card ≤ S.card + (Fintype.card K - 1) * I.card ^ 2 ∧
      ∀ i ∈ I, ∀ j ∈ I, ∑ b ∈ S, f i b * f j b = 0 := by
  obtain ⟨S, hs, hc, hg⟩ := statistics V (I ×ˢ I) (fun ij b => f ij.1 b * f ij.2 b)
  rw [card_product, ← sq] at hc
  exact ⟨S, hs, hc, fun i hi j hj => hg (i, j) (mem_product.mpr ⟨hi, hj⟩)⟩

/-- Restrict labelled copies, then count how many survive at each label.
Taking the field of labels itself as K allows genuine arithmetic restrictions
on short sets even when a Boolean bound would be empty. -/
theorem multiplicities [Fintype K] (V : Finset α) (I : Finset ι) (f : ι → α → K)
    (M : ℕ) :
    ∃ w : α → ℕ, (∀ b, w b ≤ M) ∧
      V.card * M ≤ (∑ b ∈ V, w b) + (Fintype.card K - 1) * I.card ∧
      ∀ i ∈ I, ∑ b ∈ V, (w b : K) * f i b = 0 := by
  classical
  obtain ⟨S, hs, hc, hg⟩ := statistics (V ×ˢ range M) I (fun i z => f i z.1)
  let W (b : α) := S.filter fun z => z.1 = b
  have hmap : ∀ z ∈ S, z.1 ∈ V := fun z hz => (mem_product.mp (hs hz)).1
  refine ⟨fun b => (W b).card, ?_, ?_, ?_⟩
  · intro b
    rw [← card_range M]
    apply card_le_card_of_injOn Prod.snd
    · exact fun z hz => (mem_product.mp (hs (mem_filter.mp hz).1)).2
    · intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  · have he : S.card = ∑ b ∈ V, (W b).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ hz => hmap _ hz)
    rw [card_product, card_range, he] at hc
    exact hc
  intro i hi
  have he := sum_fiberwise_of_maps_to' (g := Prod.fst) hmap (f i)
  simp only [sum_const, nsmul_eq_mul] at he
  exact he.trans (hg i hi)

#print axioms multiplicities
#print axioms extend
#print axioms statistics
#print axioms isotropic

end ProximityGap.PaleyDivisibleContacts
