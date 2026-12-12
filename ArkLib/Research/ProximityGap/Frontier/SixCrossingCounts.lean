/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.ByContra

/-!
# Six crossings from disjointness statistics

The two cases in `docs/research/proximity-gap/six-crossings.md`. The inputs are
row statistics of the marked sets, including the total degree budget. The
conversion from marks to those statistics and from the resulting pair to
crossing messages is external.
-/

namespace ProximityGap.SixCrossingCounts
open Finset

/-- Each outside row misses exactly one of the five rows through the site.
Either two pencil rows miss nobody or a disjoint pair has degree sum at most five.
The outside degree budget is 24 minus the six pencil incidences. -/
theorem five (miss : Fin 6 → Fin 5) (s : Fin 6 → ℕ)
    (budget : ∑ j, s j ≤ 18) :
    let r := fun i => (univ.filter fun j => miss j = i).card
    (∃ i k, i ≠ k ∧ r i = 0 ∧ r k = 0) ∨ ∃ j, s j + r (miss j) ≤ 5 := by
  intro r
  by_contra! bad
  have total : ∑ i, r i = 6 := by
    simp only [r, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    simp
  let Z := univ.filter fun i => r i = 0
  have hz : Z.card ≤ 1 := by
    refine card_le_one.mpr fun i hi k hk => ?_
    exact of_not_not fun h => bad.1 i k h (mem_filter.mp hi).2 (mem_filter.mp hk).2
  have bound (i) : r i ≤ 3 := by
    have h := sum_le_sum (s := univ) (fun j _ => show
        (if j = i then r i else 0) + 1 ≤ r j + (if r j = 0 then 1 else 0) +
          (if j = i then 1 else 0) by
      by_cases e : j = i <;> simp [e]; split <;> omega)
    simp [sum_add_distrib, total] at h
    unfold Z at hz
    omega
  have sq := sum_le_sum (s := univ) (fun i _ => show
      r i * r i + 3 ≤ 4 * r i + 3 * (if r i = 0 then 1 else 0) by
    have h := bound i
    have : r i = 0 ∨ r i = 1 ∨ r i = 2 ∨ r i = 3 := by omega
    rcases this with e|e|e|e <;> rw [e] <;> decide)
  simp only [sum_add_distrib, ← mul_sum, total, sum_boole, Nat.cast_id] at sq
  simp at sq
  have eq : (∑ j, r (miss j)) = ∑ i, r i * r i := by
    rw [← sum_fiberwise_of_maps_to (t := univ) (fun j _ => mem_univ (miss j))]
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = ∑ _j ∈ univ.filter (fun j => miss j = i), r i :=
        sum_congr rfl fun j hj => congrArg r (mem_filter.mp hj).2
      _ = _ := by simp [r]
  have lower := sum_le_sum (s := univ) (fun j _ => show 6 ≤ s j + r (miss j) from bad.2 j)
  simp [sum_add_distrib, eq] at lower
  unfold Z at hz
  omega

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem highCount (N : I → Finset I) (symm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (X : Finset I) :
    (∑ i, (N i ∩ X).card) = ∑ i, if i ∈ X then (N i).card else 0 := by
  calc
    _ = ∑ i, ∑ j ∈ X, if i ∈ N j then 1 else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext j
      simp [symm i j, and_comm]
    _ = _ := by rw [sum_comm, ← sum_filter]; simp

set_option maxHeartbeats 1600000 in
/-- With multiplicities at most four, `N` records disjoint neighbours, and
`v` is zero on edges and the shared multiplicity on other distinct pairs.
There are `r` sites of multiplicity four and `B` consists of rows touching them.
The output bounds the excluded rows by five, counting common misses only once. -/
theorem four (n : Fintype.card I = 11) (N : I → Finset I) (v : I → I → ℕ)
    (symm : ∀ i j, j ∈ N i ↔ i ∈ N j) (loop : ∀ i, i ∉ N i)
    (edge : ∀ i j, j ∈ N i → v i j = 0) (cap : ∀ i j, v i j ≤ 4)
    (r : ℕ) (B : Finset I) (size : B.card ≤ 4 * r)
    (touch : ∀ i j, v i j = 4 → i ∈ B)
    (zero : ∀ i, (N i).card = 0 → 2 ≤ r)
    (one : ∀ i, (N i).card = 1 → i ∈ B)
    (budget : (∑ i, (N i).card) + 2 * r ≤ 30) :
    ∃ i j, i ≠ j ∧ (N i).card + (N j).card + v i j ≤ 5 + (N i ∩ N j).card := by
  by_contra! bad
  have adjacent (i j) (h : j ∈ N i) : 6 ≤ (N i).card + (N j).card := by
    have hne : i ≠ j := by rintro rfl; exact loop i h
    have := bad i j hne
    rw [edge i j h] at this
    omega
  let Z := univ.filter fun i => (N i).card = 0
  let O := univ.filter fun i => (N i).card = 1
  let P := univ.filter fun i => (N i).card = 2
  let T := univ.filter fun i => (N i).card = 3
  let X := univ.filter fun i => 4 ≤ (N i).card
  let Y := univ.filter fun i => 5 ≤ (N i).card
  have hz : Z.card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    have := cap i j
    by_contra h
    have := bad i j h
    omega
  have hzero : 0 < Z.card → 2 ≤ r ∧ O.card = 0 := by
    intro h
    obtain ⟨i, hi⟩ := card_pos.mp h
    have a := (mem_filter.mp hi).2
    refine ⟨zero i a, ?_⟩
    by_contra h'
    obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero h')
    have b := (mem_filter.mp hj).2
    have hne : i ≠ j := by rintro rfl; omega
    have := cap i j
    have := bad i j hne
    omega
  have ho := card_le_card (show O ⊆ B from fun i hi => one i (mem_filter.mp hi).2)
  have yx : Y ⊆ X := fun j hj =>
    mem_filter.mpr ⟨mem_univ _, le_trans (by decide : 4 ≤ 5) (mem_filter.mp hj).2⟩
  have hy := card_le_card yx
  -- Distinct degree-one rows use distinct high neighbours.
  let A := Y.filter fun j => ∃ i ∈ O, j ∈ N i
  have ay : A ⊆ Y := filter_subset _ _
  have oa : O.card ≤ A.card := by
    suffices O.card ≤ (A.powersetCard 1).card by simpa [card_powersetCard] using this
    refine card_le_card_of_injOn N ?_ ?_
    · intro i hi
      have a := (mem_filter.mp hi).2
      refine mem_powersetCard.mpr ⟨?_, a⟩
      intro j hj
      have := adjacent i j hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, i, hi, hj⟩
    · intro i hi j _ e
      by_contra h
      have a := (mem_filter.mp hi).2
      have := cap i j
      have q := bad i j h
      rw [← e, inter_self] at q
      omega
  have low (i) (a : (N i).card ≤ 2) : N i ⊆ X := by
    intro j hj
    have := adjacent i j hj
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  -- Outside B each degree-two row needs a fresh pair avoiding A.
  have pairs : (P \ B).card ≤ ((X \ A).card).choose 2 := by
    rw [← card_powersetCard]
    refine card_le_card_of_injOn N ?_ ?_
    · intro i hi
      obtain ⟨p, nb⟩ := mem_sdiff.mp hi
      have a := (mem_filter.mp p).2
      refine mem_powersetCard.mpr ⟨?_, a⟩
      intro k hk
      refine mem_sdiff.mpr ⟨low i a.le hk, ?_⟩
      intro h
      obtain ⟨j, hj, hk'⟩ := (mem_filter.mp h).2
      have b := (mem_filter.mp hj).2
      have hne : i ≠ j := by rintro rfl; omega
      have pos : 0 < (N i ∩ N j).card := card_pos.mpr ⟨k, mem_inter.mpr ⟨hk, hk'⟩⟩
      have := bad i j hne
      have := cap i j
      exact nb (touch i j (by omega))
    · intro i hi j _ e
      obtain ⟨p, nb⟩ := mem_sdiff.mp hi
      have a := (mem_filter.mp p).2
      by_contra h
      have q := bad i j h
      rw [← e, inter_self] at q
      have := cap i j
      exact nb (touch i j (by omega))
  -- Count rows, then count degrees from below in two ways.
  have rows := sum_congr (s₁ := univ) rfl fun i _ => show
      (if (N i).card = 0 then 1 else 0) + (if (N i).card = 1 then 1 else 0) +
      (if (N i).card = 2 then 1 else 0) + (if (N i).card = 3 then 1 else 0) +
      (if 4 ≤ (N i).card then 1 else 0) = 1 by split_ifs <;> omega
  simp [sum_add_distrib, n, -Finset.card_eq_zero] at rows
  change Z.card + O.card + P.card + T.card + X.card = 11 at rows
  have lower := sum_le_sum (s := univ) fun i _ => show
      3 + (if 4 ≤ (N i).card then 1 else 0) + (if 5 ≤ (N i).card then 1 else 0) ≤
      (N i).card + 3 * (if (N i).card = 0 then 1 else 0) +
      2 * (if (N i).card = 1 then 1 else 0) + (if (N i).card = 2 then 1 else 0) by
    split_ifs <;> omega
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id] at lower
  simp only [sum_const, card_univ, n, Nat.nsmul_eq_mul] at lower
  change 33 + X.card + Y.card ≤ (∑ i, (N i).card) + 3 * Z.card + 2 * O.card + P.card at lower
  have three (i) (h : (N i).card = 3) (ht : T.card = 2) : 1 ≤ (N i ∩ X).card := by
    by_contra contra
    have sub : N i ⊆ T := by
      intro j hj
      have := adjacent i j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra ne
      have hjx : j ∈ X := mem_filter.mpr ⟨mem_univ _, by omega⟩
      exact contra (card_pos.mpr ⟨j, mem_inter.mpr ⟨hj, hjx⟩⟩)
    have := card_le_card sub
    omega
  have upper := sum_le_sum (s := univ) fun i _ => show
      3 + (if (N i).card = 2 then 1 else 0) +
      (if T.card = 2 then 1 else 0) * (if (N i).card = 3 then 1 else 0) +
      (if i ∈ X then (N i).card else 0) ≤
      (N i).card + (N i ∩ X).card + 3 * (if (N i).card = 0 then 1 else 0) +
      (if (N i).card = 1 then 1 else 0) + 3 * (if 4 ≤ (N i).card then 1 else 0) by
    have hl (a : (N i).card ≤ 2) : (N i ∩ X).card = (N i).card := by
      rw [inter_eq_left.mpr (low i a)]
    have ht := three i
    simp only [show i ∈ X ↔ 4 ≤ (N i).card by simp [X]]
    split_ifs <;> omega
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, highCount N symm X] at upper
  simp only [sum_const, card_univ, n, Nat.nsmul_eq_mul] at upper
  have ax := card_sdiff_add_card_eq_card (Subset.trans ay yx)
  have p := card_le_card_sdiff_add_card (s := P) (t := B)
  have a := card_le_card ay
  change 33 + P.card + (if T.card = 2 then 1 else 0) * T.card +
    (∑ i, if i ∈ X then (N i).card else 0) ≤
    (∑ i, (N i).card) + (∑ i, if i ∈ X then (N i).card else 0) +
      3 * Z.card + O.card + 3 * X.card at upper
  have cases : (r = 0 ∧ X.card = 4 ∧ 7 ≤ P.card) ∨
      (r = 1 ∧ X.card = 3 ∧ 2 ≤ O.card ∧ 5 ≤ P.card) := by
    have o : O.card ≤ Y.card := oa.trans a
    have z : Z.card = 0 ∨ (2 ≤ r ∧ O.card = 0) := or_iff_not_imp_left.mpr fun h =>
      hzero (Nat.pos_of_ne_zero h)
    split at upper <;> simp only [one_mul, zero_mul] at upper <;> omega
  rcases cases with ⟨hr, hx, hp⟩ | ⟨hr, hx, h1, hp⟩
  · have e : (X \ A).card ≤ 4 := by omega
    have lim := Nat.choose_le_choose 2 e
    have : Nat.choose 4 2 = 6 := by decide
    omega
  · have e : (X \ A).card < 2 := by omega
    rw [Nat.choose_eq_zero_of_lt e] at pairs
    omega

#print axioms five
#print axioms four
end ProximityGap.SixCrossingCounts
