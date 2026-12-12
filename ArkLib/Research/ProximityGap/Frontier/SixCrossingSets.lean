/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SixCrossingCounts
import Mathlib.Data.Fintype.EquivFin

/-!
# Six crossings among eleven four-element subsets of sixteen sites

The incidence identities and pencil argument of
`docs/research/proximity-gap/six-crossings.md`.
-/

namespace ProximityGap.SixCrossingSets
open Finset

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (S : I → Finset A)

private def pencil (a : A) := univ.filter fun i => a ∈ S i
private def misses (i : I) := univ.filter fun j => S i ∩ S j = ∅
private def through (i j : I) := (S i ∩ S j).biUnion (pencil S)

omit [DecidableEq I] in
private theorem transpose (f : A → ℕ) :
    (∑ i, ∑ a ∈ S i, f a) = ∑ a, (pencil S a).card * f a := by
  calc
    _ = ∑ i, ∑ a, if a ∈ S i then f a else 0 := by simp
    _ = _ := by rw [sum_comm]; simp [← sum_filter, pencil]

omit [Fintype A] in
private theorem row (sz : ∀ i, (S i).card = 4)
    (lin : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (P : Finset I) (i : I) :
    (∑ a ∈ S i, (P ∩ pencil S a).card) + (P ∩ misses S i).card =
      P.card + if i ∈ P then 3 else 0 := by
  have count : (∑ a ∈ S i, (P ∩ pencil S a).card) = ∑ j ∈ P, (S i ∩ S j).card := by
    calc
      _ = ∑ a ∈ S i, ∑ j ∈ P, if a ∈ S j then 1 else 0 := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_boole, Nat.cast_id]
        congr 1
        ext
        simp [pencil]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_boole, Nat.cast_id]
        congr 1
  have hm : (P ∩ misses S i).card = ∑ j ∈ P, if S i ∩ S j = ∅ then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext
    simp [misses]
  rw [count, hm, ← sum_add_distrib]
  calc
    _ = ∑ j ∈ P, (1 + if i = j then 3 else 0) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        have ne : S i ≠ ∅ := card_pos.mp (by rw [sz]; decide) |>.ne_empty
        simp [sz, ne]
      · have := lin i j h
        simp only [ite_eq_right h, ← card_eq_zero]
        split <;> omega
    _ = _ := by simp [sum_add_distrib]

private theorem budget (n : Fintype.card I = 11) (m : Fintype.card A = 16)
    (sz : ∀ i, (S i).card = 4) (lin : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) :
    (∑ i, (misses S i).card) +
      2 * (univ.filter fun a => (pencil S a).card = 4).card +
      6 * (univ.filter fun a => (pencil S a).card = 5).card ≤ 30 := by
  have marks := transpose S (fun _ => 1)
  simp [sz, n] at marks
  have rows := sum_congr (s₁ := univ) rfl fun i _ => row S sz lin univ i
  simp only [univ_inter, card_univ, n, mem_univ, ite_true, sum_add_distrib,
    transpose, sum_const, Nat.nsmul_eq_mul] at rows
  have bound := sum_le_sum (s := univ) fun a _ => show
      5 * (pencil S a).card + 2 * (if (pencil S a).card = 4 then 1 else 0) +
        6 * (if (pencil S a).card = 5 then 1 else 0) ≤
      (pencil S a).card * (pencil S a).card + 6 by
    generalize (pencil S a).card = d
    by_cases h : d ≥ 6
    · have := Nat.mul_le_mul_right d (show 5 ≤ d by omega)
      split_ifs <;> omega
    · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases this with e|e|e|e|e|e <;> rw [e] <;> decide
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id,
    sum_const, card_univ, m, Nat.nsmul_eq_mul] at bound
  omega

private def good : Prop :=
  ∃ i j, i ≠ j ∧ (misses S i ∪ misses S j).card + (through S i j).card ≤ 5

omit [Fintype A] in
private theorem common (lin : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {i j : I} (h : i ≠ j) {a : A} (ha : a ∈ S i ∩ S j) :
    through S i j = pencil S a := by
  have e : S i ∩ S j = {a} := eq_singleton_iff_unique_mem.mpr
    ⟨ha, fun b hb => card_le_one.mp (lin i j h) b hb a ha⟩
  simp [through, e]

private theorem small (n : Fintype.card I = 11) (m : Fintype.card A = 16)
    (sz : ∀ i, (S i).card = 4) (lin : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (cap : ∀ a, (pencil S a).card ≤ 4) : good S := by
  let R := univ.filter fun a => (pencil S a).card = 4
  let B := R.biUnion (pencil S)
  let v := fun i j => if i = j then 0 else (through S i j).card
  have symm (i j) : j ∈ misses S i ↔ i ∈ misses S j := by simp [misses, inter_comm]
  have loop (i) : i ∉ misses S i := by simp [misses, ← card_eq_zero, sz]
  have edge (i j) (h : j ∈ misses S i) : v i j = 0 := by
    simp [v, through, (mem_filter.mp h).2]
  have vb (i j) : v i j ≤ 4 ∧ (v i j = 4 → i ∈ B) := by
    by_cases e : i = j
    · simp [v, e]
    by_cases h : S i ∩ S j = ∅
    · simp [v, through, h]
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr h
    simp only [v, ite_eq_right e, common S lin e ha]
    exact ⟨cap a, fun q => mem_biUnion.mpr
      ⟨a, mem_filter.mpr ⟨mem_univ _, q⟩, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp ha).1⟩⟩⟩
  have size : B.card ≤ 4 * R.card := by
    refine card_biUnion_le.trans ?_
    rw [Nat.mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun a _ => cap a
  have high (i) : 2 ≤ (misses S i).card + (S i ∩ R).card := by
    have h := row S sz lin univ i
    simp [n] at h
    have b := sum_le_sum (s := S i) fun a _ => show
        (pencil S a).card ≤ 3 + (if a ∈ R then 1 else 0) by
      have := cap a
      simp only [R, mem_filter, mem_univ, true_and]
      split <;> omega
    simp only [sum_add_distrib, sum_const, sz, Nat.nsmul_eq_mul, sum_boole,
      Nat.cast_id, filter_mem_eq_inter] at b
    omega
  have zero (i) (h : (misses S i).card = 0) : 2 ≤ R.card := by
    have := high i
    have := card_le_card (inter_subset_right (s₁ := S i) (s₂ := R))
    omega
  have one (i) (h : (misses S i).card = 1) : i ∈ B := by
    have := high i
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (S i ∩ R).card by omega)
    exact mem_biUnion.mpr ⟨a, (mem_inter.mp ha).2,
      mem_filter.mpr ⟨mem_univ _, (mem_inter.mp ha).1⟩⟩
  have b := budget S n m sz lin
  obtain ⟨i, j, ne, p⟩ := SixCrossingCounts.four n (misses S) v symm loop edge
    (fun i j => (vb i j).1) R.card B size (fun i j => (vb i j).2) zero one
    (le_trans (Nat.le_add_right _ _) b)
  refine ⟨i, j, ne, ?_⟩
  simp only [v, ite_eq_right ne] at p
  have := card_union_add_card_inter (misses S i) (misses S j)
  omega

private theorem packing (m : Fintype.card A = 16) (sz : ∀ i, (S i).card = 4)
    (lin : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (a : A) :
    (pencil S a).card ≤ 5 ∧ ((pencil S a).card = 5 →
      ∀ b, b ≠ a → (pencil S a ∩ pencil S b).card = 1) := by
  let U := (pencil S a).biUnion fun i => (S i).erase a
  have uniq (i j) (hi : i ∈ pencil S a) (hj : j ∈ pencil S a)
      (b) (hb : b ≠ a) (bi : b ∈ S i) (bj : b ∈ S j) : i = j := by
    by_contra e
    exact hb (card_le_one.mp (lin i j e) b (mem_inter.mpr ⟨bi, bj⟩) a
      (mem_inter.mpr ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩))
  have hd : (pencil S a : Set I).PairwiseDisjoint (fun i => (S i).erase a) := by
    intro i hi j hj ne
    refine disjoint_left.mpr fun b bi bj => ne (uniq i j hi hj b
      (mem_erase.mp bi).1 (mem_erase.mp bi).2 (mem_erase.mp bj).2)
  have cu : U.card = (pencil S a).card * 3 := by
    unfold U
    rw [card_biUnion hd, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => by rw [card_erase_of_mem (mem_filter.mp hi).2, sz]
  have sub : U ⊆ univ.erase a := by
    intro b hb
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
    exact mem_erase.mpr ⟨(mem_erase.mp hi).1, mem_univ _⟩
  have c : (univ.erase a).card = 15 := by simp [m]
  have := card_le_card sub
  refine ⟨by omega, fun e b hb => ?_⟩
  have cover := eq_of_subset_of_card_le sub (by omega)
  have bu : b ∈ U := cover.symm ▸ mem_erase.mpr ⟨hb, mem_univ _⟩
  obtain ⟨i, hi, bi⟩ := mem_biUnion.mp bu
  refine Nat.le_antisymm (card_le_one.mpr ?_) (card_pos.mpr
    ⟨i, mem_inter.mpr ⟨hi, mem_filter.mpr ⟨mem_univ _, (mem_erase.mp bi).2⟩⟩⟩)
  intro j hj k hk
  exact uniq j k (mem_inter.mp hj).1 (mem_inter.mp hk).1 b hb
    (mem_filter.mp (mem_inter.mp hj).2).2 (mem_filter.mp (mem_inter.mp hk).2).2

omit [Fintype I] [DecidableEq I] in
private theorem reindex {P : Finset I} {k : ℕ} (e : Fin k ≃ ↥P) (f : I → ℕ) :
    (∑ j, f (e j)) = ∑ i ∈ P, f i := by
  exact (Equiv.sum_comp e fun j => f j.val).trans (sum_attach P f)

private theorem large (n : Fintype.card I = 11) (m : Fintype.card A = 16)
    (sz : ∀ i, (S i).card = 4) (lin : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (a : A) (ha : (pencil S a).card = 5) : good S := by
  let P := pencil S a
  let Q := Pᶜ
  have hq : Q.card = 6 := by simp [Q, P, card_compl, ha, n]
  let p := (equivFinOfCardEq ha).symm
  let q := (equivFinOfCardEq hq).symm
  have one (j : Fin 6) : (P ∩ misses S (q j)).card = 1 := by
    have out : (q j).val ∉ P := mem_compl.mp (q j).property
    have h := row S sz lin P (q j)
    have eq : (∑ b ∈ S (q j), (P ∩ pencil S b).card) = 4 := by
      rw [← sz (q j), card_eq_sum_ones (S (q j))]
      refine sum_congr rfl fun b hb => (packing S m sz lin a).2 ha b ?_
      rintro rfl
      exact out (mem_filter.mpr ⟨mem_univ _, hb⟩)
    rw [eq, ite_eq_right out, show P.card = 5 from ha] at h
    omega
  have single (j : Fin 6) : ∃ i : Fin 5, P ∩ misses S (q j) = {(p i).val} := by
    obtain ⟨i, hi⟩ := card_eq_one.mp (one j)
    have mem : i ∈ P := (mem_inter.mp (show i ∈ P ∩ misses S (q j) by simp [hi])).1
    exact ⟨p.symm ⟨i, mem⟩, by simp [hi]⟩
  let miss := fun j => Classical.choose (single j)
  have spec (j) : P ∩ misses S (q j) = {(p (miss j)).val} := Classical.choose_spec (single j)
  have link (i j) : (q j).val ∈ misses S (p i) ↔ miss j = i := by
    have pp : (p i).val ∈ P := (p i).property
    rw [show (q j).val ∈ misses S (p i) ↔ (p i).val ∈ P ∩ misses S (q j) by
      simp [pp, misses, inter_comm], spec, mem_singleton]
    exact ⟨fun e => (p.injective (Subtype.ext e)).symm, fun e => by rw [e]⟩
  have sub (i) : misses S (p i) ⊆ Q := by
    intro j hj
    refine mem_compl.mpr fun hjp => ?_
    have mem : a ∈ S (p i) ∩ S j :=
      mem_inter.mpr ⟨(mem_filter.mp (p i).property).2, (mem_filter.mp hjp).2⟩
    exact (nonempty_iff_ne_empty.mp ⟨a, mem⟩) (mem_filter.mp hj).2
  have deg (i) : (misses S (p i)).card = (univ.filter fun j => miss j = i).card := by
    calc
      _ = ∑ j ∈ Q, if j ∈ misses S (p i) then 1 else 0 := by
        rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr (sub i)]
      _ = _ := by
        rw [← reindex q]
        simp [link]
  have total : (∑ i ∈ P, (misses S i).card) = 6 := by
    rw [← reindex p]
    simp only [deg, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    simp
  have lim : (∑ j, (misses S (q j)).card) ≤ 18 := by
    have b := budget S n m sz lin
    have pos : 0 < (univ.filter fun b => (pencil S b).card = 5).card :=
      card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    have eq := sum_union (show Disjoint P Q from disjoint_compl_right) (f := fun i => (misses S i).card)
    rw [show P ∪ Q = univ by simp [Q], total] at eq
    rw [reindex q (fun i => (misses S i).card)]
    omega
  rcases SixCrossingCounts.five miss (fun j => (misses S (q j)).card) lim with h | h
  · obtain ⟨i, k, ne, hi, hk⟩ := h
    have e : (p i).val ≠ (p k).val := fun eq => ne (p.injective (Subtype.ext eq))
    have mem : a ∈ S (p i) ∩ S (p k) :=
      mem_inter.mpr ⟨(mem_filter.mp (p i).property).2, (mem_filter.mp (p k).property).2⟩
    refine ⟨_, _, e, ?_⟩
    rw [common S lin e mem, ha]
    have := card_union_le (misses S (p i)) (misses S (p k))
    rw [(deg i).trans hi, (deg k).trans hk] at this
    omega
  · obtain ⟨j, hj⟩ := h
    have dis := (mem_filter.mp ((link (miss j) j).mpr rfl)).2
    have ne : (p (miss j)).val ≠ (q j).val := fun eq =>
      mem_compl.mp (q j).property (eq ▸ (p (miss j)).property)
    refine ⟨_, _, ne, ?_⟩
    simp [through, dis]
    have := card_union_le (misses S (p (miss j))) (misses S (q j))
    rw [deg, add_comm] at this
    exact this.trans hj

/-- Among eleven four-element sets on sixteen sites whose pairwise intersections
have size at most one, some pair admits at least six other sets meeting the two
at distinct sites. The sites may include unused ones. -/
theorem six_crossings (n : Fintype.card I = 11) (m : Fintype.card A = 16)
    (sz : ∀ i, (S i).card = 4) (lin : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) :
    ∃ i j, i ≠ j ∧ ∃ K : Finset I, 6 ≤ K.card ∧ ∀ k ∈ K, k ≠ i ∧ k ≠ j ∧
      ∃ a ∈ S i ∩ S k, ∃ b ∈ S j ∩ S k, a ≠ b := by
  have g : good S := by
    by_cases h : ∃ a, (pencil S a).card = 5
    · obtain ⟨a, ha⟩ := h
      exact large S n m sz lin a ha
    · apply small S n m sz lin
      intro a
      have := (packing S m sz lin a).1
      have ne : (pencil S a).card ≠ 5 := fun e => h ⟨a, e⟩
      omega
  obtain ⟨i, j, ne, h⟩ := g
  let E := misses S i ∪ misses S j ∪ through S i j
  have ce : E.card ≤ 5 := (card_union_le _ _).trans h
  refine ⟨i, j, ne, Eᶜ, by rw [card_compl, n]; omega, ?_⟩
  intro k hk
  have out := mem_compl.mp hk
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr (show S i ∩ S k ≠ ∅ from
    fun e => out (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, e⟩))))
  obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr (show S j ∩ S k ≠ ∅ from
    fun e => out (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e⟩))))
  have excl (c : A) (ci : c ∈ S i) (cj : c ∈ S j) (ck : c ∈ S k) : False :=
    out (mem_union_right _ (mem_biUnion.mpr
      ⟨c, mem_inter.mpr ⟨ci, cj⟩, mem_filter.mpr ⟨mem_univ _, ck⟩⟩))
  obtain ⟨ai, ak⟩ := mem_inter.mp ha
  obtain ⟨bj, bk⟩ := mem_inter.mp hb
  exact ⟨fun e => excl b (e ▸ bk) bj bk, fun e => excl a ai (e ▸ ak) ak,
    a, ha, b, hb, fun e => excl b (e ▸ ai) bj bk⟩

#print axioms six_crossings

end ProximityGap.SixCrossingSets
