/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Successive pair counts for dimension-two correlated agreement

At each stage take a pair of sites with as many remaining labels as possible.
Their common core can be removed at the cost of just one hit per other label.
An integer recurrence records necessary conditions on the next stage.
-/

set_option autoImplicit false
open Finset
namespace ProximityGap.PairDeletion

/-- Guaranteed size of the removed core. -/
def drop (n t r : ℕ) : ℕ :=
  if r ≤ 1 then 2 else max 2 (t - (n - t) / (r - 1))

private def pairs (n : ℕ) : ℕ := n * (n - 1) / 2

/-- The arguments are the hit requirement, site bound, pair bound and population. -/
def possible : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | t + 1, n, limit, m =>
    if m = 0 then true
    else if n < t + 1 then false
    else if t = 0 then true
    else (List.range (limit + 1)).any fun r =>
      decide (0 < r ∧ r ≤ m ∧ m * pairs (t+1) ≤ pairs n * r) &&
      possible t (n - drop n (t+1) r) r (m-r)

private theorem floor_bound {n t r d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n)
    (fresh : r * (t - d) ≤ n - d) : drop n t r ≤ d := by
  unfold drop
  split
  · exact hd
  · rename_i hr
    apply max_le hd
    by_cases h : t ≤ d
    · exact (Nat.sub_le _ _).trans h
    · have step : (t - d) * (r-1) ≤ n-t := by
        have he : r * (t - d) = (t - d) * (r-1) + (t - d) := by
          rw [← Nat.mul_succ, show (r - 1).succ = r by omega, Nat.mul_comm]
        omega
      have := (Nat.le_div_iff_mul_le (by omega : 0 < r-1)).mpr step
      omega

variable {I J : Type} [DecidableEq I]

/-- The common hit of any two distinct labels through a given site pair
is a hit for every label through that pair. -/
def Rectangles (S : J → Finset I) : Prop :=
  ∀ P : Finset I, P.card = 2 → ∀ a b c, a ≠ b →
    P ⊆ S a → P ⊆ S b → P ⊆ S c → S a ∩ S b ⊆ S c

def through (S : J → Finset I) (A : Finset J) (P : Finset I) : Finset J :=
  A.filter fun j => P ⊆ S j

private theorem popular (S : J → Finset I) (A : Finset J) (D : Finset I)
    (n t : ℕ) (hn : D.card ≤ n) (ht : 2 ≤ t) (ha : A.Nonempty)
    (hits : ∀ j ∈ A, t ≤ (D ∩ S j).card) :
    ∃ P ∈ D.powersetCard 2,
      A.card * pairs t ≤ pairs n * (through S A P).card ∧
      ∀ Q ∈ D.powersetCard 2, (through S A Q).card ≤ (through S A P).card := by
  classical
  obtain ⟨j,hj⟩ := ha
  have hp := ht.trans ((hits j hj).trans (card_le_card inter_subset_left))
  have hne : (D.powersetCard 2).Nonempty := by
    rw [← card_pos, card_powersetCard]
    exact Nat.choose_pos hp
  obtain ⟨P,hP,hm⟩ :=
    (D.powersetCard 2).exists_max_image (fun Q => (through S A Q).card) hne
  refine ⟨P,hP,?_,hm⟩
  have h (a : J) :
      ((D.powersetCard 2).filter fun T => T ⊆ S a) = (D ∩ S a).powersetCard 2 := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  have ht' : pairs t = t.choose 2 := (Nat.choose_two_right t).symm
  have hn' : pairs n = n.choose 2 := (Nat.choose_two_right n).symm
  rw [ht', hn']
  calc
    _ = ∑ _a ∈ A, t.choose 2 := by simp
    _ ≤ ∑ a ∈ A, ((D.powersetCard 2).filter fun T => T ⊆ S a).card := by
      apply sum_le_sum
      intro a ha'
      rw [h, card_powersetCard]
      exact Nat.choose_le_choose _ (hits a ha')
    _ = ∑ T ∈ D.powersetCard 2, (through S A T).card := by
      simp only [through, card_filter]
      rw [sum_comm]
    _ ≤ ∑ _T ∈ D.powersetCard 2, (through S A P).card := sum_le_sum hm
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hn)

private theorem fresh_bound (S : J → Finset I) (D C : Finset I) (W : Finset J) (t : ℕ)
    (sub : C ⊆ D) (hits : ∀ j ∈ W, t ≤ (D ∩ S j).card)
    (pin : ∀ i ∈ D \ C, ∀ a ∈ W, ∀ b ∈ W, i ∈ S a → i ∈ S b → a = b) :
    W.card * (t - C.card) ≤ D.card - C.card := by
  classical
  have ht (a : J) (ha : a ∈ W) : t - C.card ≤ ((D \ C).filter fun i => i ∈ S a).card := by
    rw [show ((D \ C).filter fun i => i ∈ S a) = (D ∩ S a) \ C by ext; simp; tauto]
    exact (Nat.sub_le_sub_right (hits a ha) C.card).trans (le_card_sdiff _ _)
  calc
    _ = ∑ _a ∈ W, (t - C.card) := by simp
    _ ≤ ∑ a ∈ W, ((D \ C).filter fun i => i ∈ S a).card := sum_le_sum ht
    _ = ∑ i ∈ D \ C, (W.filter fun a => i ∈ S a).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _i ∈ D \ C, 1 := by
      apply sum_le_sum
      intro i hi
      apply card_le_one.mpr
      intro a ha b hb
      exact pin i hi a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
    _ = _ := by simp [card_sdiff_of_subset sub]

/-- An incidence family satisfying the rectangle condition survives the recurrence. -/
theorem necessary (S : J → Finset I) (rect : Rectangles S) (t n limit : ℕ)
    (D : Finset I) (A : Finset J) (hn : D.card ≤ n)
    (hits : ∀ j ∈ A, t ≤ (D ∩ S j).card)
    (occ : ∀ P ∈ D.powersetCard 2, (through S A P).card ≤ limit) :
    possible t n limit A.card = true := by
  classical
  induction t generalizing n limit D A with
  | zero => rfl
  | succ t ih =>
    rw [possible]
    by_cases ha : A.card = 0
    · simp [ha]
    have hne := card_pos.mp (Nat.pos_of_ne_zero ha)
    obtain ⟨x,hx⟩ := hne
    have htn := (hits x hx).trans ((card_le_card inter_subset_left).trans hn)
    simp only [ha, Nat.not_lt.mpr htn, ↓reduceIte]
    by_cases tz : t = 0
    · simp [tz]
    rw [ite_eq_right tz]
    obtain ⟨P,hP,rich,best⟩ := popular S A D n (t+1) hn (by omega) ⟨x,hx⟩ hits
    let W := through S A P
    let C := D.filter fun i => ∀ j ∈ W, i ∈ S j
    have wc : W ⊆ A := filter_subset _ _
    have wr : 0 < W.card := by
      have nonzero := Nat.mul_pos (Nat.pos_of_ne_zero ha)
        (show 0 < pairs (t+1) by
          rw [pairs, ← Nat.choose_two_right]
          exact Nat.choose_pos (by omega))
      by_contra! zero
      have eq : (through S A P).card = 0 := Nat.le_zero.mp zero
      rw [eq, Nat.mul_zero] at rich
      exact Nat.not_le_of_lt nonzero rich
    have sub : C ⊆ D := filter_subset _ _
    have pc : P ⊆ C := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_powersetCard.mp hP).1 hi,
        fun _ hj => (mem_filter.mp hj).2 hi⟩
    have hc : 2 ≤ C.card := (mem_powersetCard.mp hP).2 ▸ card_le_card pc
    have pin : ∀ i ∈ D \ C, ∀ a ∈ W, ∀ b ∈ W, i ∈ S a → i ∈ S b → a = b := by
      intro i hi a h₁ b h₂ hia hib
      obtain ⟨hid,hic⟩ := mem_sdiff.mp hi
      by_contra ne
      apply hic
      refine mem_filter.mpr ⟨hid, ?_⟩
      intro l hl
      exact rect P (mem_powersetCard.mp hP).2 a b l ne
        (mem_filter.mp h₁).2 (mem_filter.mp h₂).2 (mem_filter.mp hl).2
        (mem_inter.mpr ⟨hia,hib⟩)
    have expense := fresh_bound S D C W (t+1) sub (fun a h => hits a (wc h)) pin
    have minSize := floor_bound (t := t+1) hc ((card_le_card sub).trans hn)
      (expense.trans (Nat.sub_le_sub_right hn _))
    have away (j : J) (hj : j ∈ A \ W) : (C ∩ S j).card ≤ 1 := by
      by_contra! large
      obtain ⟨Q,hQ,cQ⟩ := exists_subset_card_eq (show 2 ≤ (C ∩ S j).card by omega)
      have q : Q ∈ D.powersetCard 2 :=
        mem_powersetCard.mpr ⟨hQ.trans (inter_subset_left.trans sub),cQ⟩
      have hsub : W ⊆ through S A Q := by
        intro l hl
        refine mem_filter.mpr ⟨wc hl, fun i hi => ?_⟩
        exact (mem_filter.mp (mem_inter.mp (hQ hi)).1).2 l hl
      have eq := eq_of_subset_of_card_le hsub (best Q q)
      apply (mem_sdiff.mp hj).2
      rw [eq]
      exact mem_filter.mpr ⟨(mem_sdiff.mp hj).1, hQ.trans inter_subset_right⟩
    apply List.any_eq_true.mpr
    refine ⟨W.card,List.mem_range.mpr (Nat.lt_succ_of_le (occ P hP)),?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨wr,card_le_card wc,rich⟩, ?_⟩
    rw [← card_sdiff_of_subset wc]
    apply ih _ _ (D \ C) (A \ W)
    · rw [card_sdiff_of_subset sub]
      exact (Nat.sub_le_sub_right hn _).trans (Nat.sub_le_sub_left minSize _)
    · intro j hj
      have e : (D \ C) ∩ S j = (D ∩ S j) \ (C ∩ S j) := by ext; simp; tauto
      rw [e]
      have h := hits j (mem_sdiff.mp hj).1
      exact le_trans (by have := away j hj; omega : t ≤ (D ∩ S j).card - (C ∩ S j).card)
        (le_card_sdiff _ _)
    · intro Q hQ
      apply le_trans _ (best Q (mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp hQ).1.trans sdiff_subset, (mem_powersetCard.mp hQ).2⟩))
      exact card_le_card (filter_subset_filter _ sdiff_subset)

/- Error counts zero through ten on the sixteen-site affine code. -/
set_option maxHeartbeats 1600000 in
-- Reduce the entire eleven-row recursion in a single kernel check.
theorem sixteen :
    possible 6 16 11 34 = false ∧
    possible 7 16 10 21 = false ∧
    possible 8 16 9 19 = false ∧
    possible 9 16 8 17 = false ∧
    possible 10 16 7 8 = false ∧
    possible 11 16 6 7 = false ∧
    possible 12 16 5 6 = false ∧
    possible 13 16 4 5 = false ∧
    possible 14 16 3 4 = false ∧
    possible 15 16 2 3 = false ∧
    possible 16 16 1 2 = false := by
  decide +kernel

set_option maxHeartbeats 2400000 in
-- The bottom end of this interval uses a larger recursion tree.
theorem thirty_two_low :
    possible 9 32 24 97 = false ∧
    possible 10 32 23 70 = false ∧
    possible 11 32 22 67 = false := by
  decide +kernel

set_option maxHeartbeats 1600000 in
-- The table has twenty agreement requirements on the same domain.
theorem thirty_two_high :
    possible 13 32 20 41 = false ∧
    possible 14 32 19 39 = false ∧
    possible 15 32 18 37 = false ∧
    possible 16 32 17 35 = false ∧
    possible 17 32 16 33 = false ∧
    possible 18 32 15 16 = false ∧
    possible 19 32 14 15 = false ∧
    possible 20 32 13 14 = false ∧
    possible 21 32 12 13 = false ∧
    possible 22 32 11 12 = false ∧
    possible 23 32 10 11 = false ∧
    possible 24 32 9 10 = false ∧
    possible 25 32 8 9 = false ∧
    possible 26 32 7 8 = false ∧
    possible 27 32 6 7 = false ∧
    possible 28 32 5 6 = false ∧
    possible 29 32 4 5 = false ∧
    possible 30 32 3 4 = false ∧
    possible 31 32 2 3 = false ∧
    possible 32 32 1 2 = false := by
  decide +kernel

/-- A failing upper test at a smaller pair limit forces a large common
part. Retain a prescribed number of the labels avoiding the chosen pair. -/
theorem remove_large (S : J → Finset I) (rect : Rectangles S)
    (D : Finset I) (A : Finset J) (t n q m : ℕ)
    (hn : D.card ≤ n) (hits : ∀ j ∈ A, t ≤ (D ∩ S j).card)
    (occ : ∀ P ∈ D.powersetCard 2, (through S A P).card ≤ 21)
    (fail : possible t n q A.card = false) (space : m + 21 ≤ A.card)
    (large : ∀ r, q < r → r ≤ 21 → 11 ≤ drop n t r) :
    ∃ C ⊆ D, ∃ B ⊆ A, 11 ≤ C.card ∧ B.card = m ∧
      ∀ j ∈ B, (C ∩ S j).card ≤ 1 := by
  classical
  have ex : ∃ P ∈ D.powersetCard 2, q < (through S A P).card := by
    by_contra! small
    have h := necessary S rect t n q D A hn hits small
    rw [fail] at h
    contradiction
  obtain ⟨Q,hQ,positive⟩ := ex
  obtain ⟨P,hP,best⟩ := (D.powersetCard 2).exists_max_image
    (fun T => (through S A T).card) ⟨Q,hQ⟩
  let W := through S A P
  let C := D.filter fun i => ∀ j ∈ W, i ∈ S j
  have wc : W ⊆ A := filter_subset _ _
  have sub : C ⊆ D := filter_subset _ _
  have pc : P ⊆ C := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_powersetCard.mp hP).1 hi,
      fun _ hj => (mem_filter.mp hj).2 hi⟩
  have hc : 2 ≤ C.card := (mem_powersetCard.mp hP).2 ▸ card_le_card pc
  have pin : ∀ i ∈ D \ C, ∀ a ∈ W, ∀ b ∈ W, i ∈ S a → i ∈ S b → a = b := by
    intro i hi a h₁ b h₂ hia hib
    obtain ⟨hid,hic⟩ := mem_sdiff.mp hi
    by_contra ne
    apply hic
    refine mem_filter.mpr ⟨hid, ?_⟩
    intro l hl
    exact rect P (mem_powersetCard.mp hP).2 a b l ne
      (mem_filter.mp h₁).2 (mem_filter.mp h₂).2 (mem_filter.mp hl).2
      (mem_inter.mpr ⟨hia,hib⟩)
  have expense := fresh_bound S D C W t sub (fun a h => hits a (wc h)) pin
  have minSize := floor_bound (t := t) hc ((card_le_card sub).trans hn)
    (expense.trans (Nat.sub_le_sub_right hn _))
  have uw : W.card ≤ 21 := occ P hP
  have size := (large W.card (positive.trans_le (best Q hQ)) uw).trans minSize
  obtain ⟨B,hB,cB⟩ := exists_subset_card_eq
    (show m ≤ (A \ W).card by rw [card_sdiff_of_subset wc]; omega)
  refine ⟨C,sub,B,hB.trans sdiff_subset,size,cB,?_⟩
  intro j hj
  by_contra! more
  obtain ⟨U,hU,cU⟩ := exists_subset_card_eq (show 2 ≤ (C ∩ S j).card by omega)
  have hu : U ∈ D.powersetCard 2 :=
    mem_powersetCard.mpr ⟨hU.trans (inter_subset_left.trans sub),cU⟩
  have hsub : W ⊆ through S A U := by
    intro l hl
    refine mem_filter.mpr ⟨wc hl, fun i hi => ?_⟩
    exact (mem_filter.mp (mem_inter.mp (hU hi)).1).2 l hl
  have eq := eq_of_subset_of_card_le hsub (best U hu)
  apply (mem_sdiff.mp (hB hj)).2
  rw [eq]
  exact mem_filter.mpr ⟨(mem_sdiff.mp (hB hj)).1, hU.trans inter_subset_right⟩

/-- If twelve labels meet the same ten sites, and each has just one
further hit in an eleven-set, all twelve use the same further hit. -/
private theorem common (S : J → Finset I) (rect : Rectangles S) (A : Finset J)
    (card : A.card = 12) (P C : Finset I) (hp : P.card = 2) (hc : C.card = 11)
    (all : ∀ j ∈ A, P ⊆ S j) (one : ∀ j ∈ A, (C ∩ S j).card = 1) :
    ∀ a ∈ A, ∀ b ∈ A, C ∩ S a ⊆ S b := by
  classical
  have witness : ∀ j : A, ∃ i, C ∩ S j.val = {i} :=
    fun j => card_eq_one.mp (one j.val j.property)
  choose f hf using witness
  have hfx (j : A) : f j ∈ C ∩ S j.val := by simp [hf j]
  have notinj : ¬ Function.Injective f := by
    intro bad
    have bound := card_le_card_of_injOn (s := (univ : Finset A)) (t := C)
      (f := f) (fun j _ => (mem_inter.mp (hfx j)).1) bad.injOn
    rw [card_univ, Fintype.card_coe, card, hc] at bound
    omega
  obtain ⟨j,l,he,hne⟩ := Function.not_injective_iff.mp notinj
  have fixed (a : J) (ha : a ∈ A) : f j ∈ S a :=
    rect P hp j.val l.val a (fun h => hne (Subtype.ext h))
      (all _ j.property) (all _ l.property) (all a ha)
      (mem_inter.mpr ⟨(mem_inter.mp (hfx j)).2,he.symm ▸ (mem_inter.mp (hfx l)).2⟩)
  intro a ha b hb i hi
  have hv : i = f j := card_le_one.mp (le_of_eq (one a ha)) i hi (f j)
    (mem_inter.mpr ⟨(mem_inter.mp (hfx j)).1, fixed a ha⟩)
  exact hv.symm ▸ fixed b hb

/-- The larger bound at twelve hits on 32 sites. The ordinary test
loses the interactions with the two sets of eleven deleted sites. -/
theorem no_fifty_four (S : J → Finset I) (rect : Rectangles S)
    (D : Finset I) (A : Finset J) (hn : D.card = 32) (ha : A.card = 54)
    (hits : ∀ j ∈ A, 12 ≤ (D ∩ S j).card)
    (occ : ∀ P ∈ D.powersetCard 2, (through S A P).card ≤ 21)
    (apart : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ D ∩ S a ⊆ S b) : False := by
  classical
  obtain ⟨C,hC,B,hB,cC,cB,oneC⟩ := remove_large S rect D A 12 32 17 33 (le_of_eq hn)
    hits occ (by rw [ha]; decide +kernel) (by omega) (by
      intro r h u
      have hh : r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 := by omega
      rcases hh with rfl | rfl | rfl | rfl <;> decide)
  have n' : (D \ C).card ≤ 21 := by rw [card_sdiff_of_subset hC,hn]; omega
  have hits' (j : J) (hj : j ∈ B) : 11 ≤ ((D \ C) ∩ S j).card := by
    rw [show (D \ C) ∩ S j = (D ∩ S j) \ (C ∩ S j) by ext; simp; tauto]
    have lo := hits j (hB hj)
    have hi := oneC j hj
    exact le_trans (by omega : 11 ≤ (D ∩ S j).card - (C ∩ S j).card) (le_card_sdiff _ _)
  have occ' : ∀ P ∈ (D \ C).powersetCard 2, (through S B P).card ≤ 21 := by
    intro P hP
    apply le_trans _ (occ P (mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp hP).1.trans sdiff_subset, (mem_powersetCard.mp hP).2⟩))
    exact card_le_card (filter_subset_filter _ hB)
  obtain ⟨E,hE,K,hK,cE,cK,oneE⟩ := remove_large S rect (D \ C) B 11 21 16 12 n'
    hits' occ' (by rw [cB]; decide +kernel) (by omega) (by
      intro r h u
      have hh : r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 := by omega
      rcases hh with rfl | rfl | rfl | rfl | rfl <;> decide)
  let U := (D \ C) \ E
  have cardU : U.card = 32 - C.card - E.card := by
    unfold U
    rw [card_sdiff_of_subset hE, card_sdiff_of_subset hC, hn]
  have decomp (j : J) : (D ∩ S j).card =
      (C ∩ S j).card + (E ∩ S j).card + (U ∩ S j).card := by
    have h₁ : C ∩ S j ⊆ D ∩ S j := inter_subset_inter_right hC
    have h₂ : E ∩ S j ⊆ (D ∩ S j) \ (C ∩ S j) := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_inter.mp hi
      obtain ⟨hd,hc⟩ := mem_sdiff.mp (hE h1)
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hd,h2⟩,fun h => hc (mem_inter.mp h).1⟩
    have rem : U ∩ S j = ((D ∩ S j) \ (C ∩ S j)) \ (E ∩ S j) := by
      ext; simp [U]; tauto
    rw [rem, card_sdiff_of_subset h₂, card_sdiff_of_subset h₁]
    have h1 := card_le_card h₁
    have h2 := card_le_card h₂
    rw [card_sdiff_of_subset h₁] at h2
    omega
  have parts (j : J) (hj : j ∈ K) :
      (C ∩ S j).card = 1 ∧ (E ∩ S j).card = 1 ∧ U ⊆ S j := by
    have u := card_le_card (inter_subset_left : U ∩ S j ⊆ U)
    have m := hits j (hB (hK hj))
    have x := oneC j (hK hj)
    have y := oneE j hj
    have f := decomp j
    refine ⟨by omega,by omega,?_⟩
    have eq := eq_of_subset_of_card_le (inter_subset_left : U ∩ S j ⊆ U) (by omega)
    exact eq ▸ (inter_subset_right : U ∩ S j ⊆ S j)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < K.card by omega)
  have size : U.card = 10 := by
    have f := decomp i
    have h := hits i (hB (hK hi))
    have u := card_le_card (inter_subset_left : U ∩ S i ⊆ U)
    obtain ⟨x,y,_⟩ := parts i hi
    omega
  obtain ⟨P,hP,cP⟩ := exists_subset_card_eq (show 2 ≤ U.card by omega)
  have hp (a : J) (ha' : a ∈ K) : P ⊆ S a := hP.trans (parts a ha').2.2
  have x := common S rect K cK P C cP (by omega) hp (fun a h => (parts a h).1) i hi j hj
  have y := common S rect K cK P E cP (by omega) hp (fun a h => (parts a h).2.1) i hi j hj
  apply apart i (hB (hK hi)) j (hB (hK hj)) ne
  intro v hv
  obtain ⟨hd,hs⟩ := mem_inter.mp hv
  by_cases h : v ∈ C
  · exact x (mem_inter.mpr ⟨h,hs⟩)
  by_cases r : v ∈ E
  · exact y (mem_inter.mpr ⟨r,hs⟩)
  exact (parts j hj).2.2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hd,h⟩,r⟩)

#print axioms no_fifty_four
#print axioms sixteen
#print axioms thirty_two_low
#print axioms thirty_two_high
#print axioms necessary
end ProximityGap.PairDeletion
