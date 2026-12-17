/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous exclusion by disjoint swaps

A test specifies two positions and which of the two possible placements
to use. At most sixteen tests touch a given test. A candidate for an
accidental joint interpolation is excluded by many tests. Greedy
selection suffices even with a strict limit on how many sites move.
-/

set_option autoImplicit false
namespace ProximityGap.McaOrbitSwaps
open Finset

variable {I T : Type*} (bad : I → T → Prop) [∀ i t, Decidable (bad i t)]

/-- One choice excludes at least a 1/513 fraction of the survivors. -/
theorem step (s : Finset I) (u : Finset T)
    (hs : s.Nonempty) (hu : u.card ≤ 2^32)
    (many : ∀ i ∈ s, 2^23 ≤ (u.filter (bad i)).card) :
    ∃ t ∈ u, 513 * (s.filter fun i => ¬bad i t).card ≤ 512 * s.card := by
  obtain ⟨i, hi⟩ := hs
  have hpos := (many i hi).trans (card_filter_le u (bad i))
  have hn : u.Nonempty := card_pos.mp (by omega)
  have mass : s.card * 2^23 ≤ ∑ t ∈ u, (s.filter fun j => bad j t).card := by
    calc
      _ = ∑ _i ∈ s, 2^23 := by simp
      _ ≤ ∑ j ∈ s, (u.filter (bad j)).card := sum_le_sum many
      _ = ∑ j ∈ s, ∑ t ∈ u, if bad j t then 1 else 0 := by
        simp only [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one]
      _ = _ := by
        rw [sum_comm]
        simp only [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one]
  by_contra! hf
  have lt : ∑ t ∈ u, 513 * (s.filter fun j => bad j t).card < ∑ _t ∈ u, s.card := by
    apply sum_lt_sum_of_nonempty hn
    intro t ht
    have h := card_filter_add_card_filter_not (s := s) (fun j => bad j t)
    specialize hf t ht
    omega
  rw [← mul_sum, sum_const, Nat.nsmul_eq_mul] at lt
  apply (not_le_of_gt lt)
  calc
    _ ≤ (513 * 2^23) * s.card := Nat.mul_le_mul_right _ (by omega)
    _ = 513 * (s.card * 2^23) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 513 mass

/-- The remaining budget and the size of the surviving population
are an integer invariant, so the greedy construction needs no rounding. -/
theorem coverAux (touch : T → Finset T) (width : ∀ t, (touch t).card ≤ 16)
    (symm : ∀ t v, t ∈ touch v → v ∈ touch t)
    (q : ℕ) (s : Finset I) (u : Finset T) (hu : u.card ≤ 2^32)
    (many : ∀ i ∈ s, 2^23 + 16*q ≤ (u.filter (bad i)).card)
    (room : s.card * 512^q < 513^q) :
    ∃ w ⊆ u, w.card ≤ q ∧
      (∀ t ∈ w, ∀ v ∈ w, t ≠ v → t ∉ touch v) ∧
      ∀ i ∈ s, ∃ t ∈ w, bad i t := by
  classical
  induction q generalizing s u with
  | zero =>
    simp only [pow_zero, mul_one] at room
    have : s = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅, empty_subset _, by simp [this]⟩
  | succ q ih =>
    rcases s.eq_empty_or_nonempty with he|hs
    · exact ⟨∅, empty_subset _, by simp [he]⟩
    obtain ⟨t, ht, shrink⟩ := step bad s u hs hu (fun i hi => by
      have := many i hi
      omega)
    let s' := s.filter fun i => ¬bad i t
    let u' := u \ touch t
    have small : s'.card * 512^q < 513^q := by
      apply (Nat.mul_lt_mul_left (by decide : 0 < 513)).mp
      calc
        _ = (513 * s'.card) * 512^q := by ring
        _ ≤ (512 * s.card) * 512^q := Nat.mul_le_mul_right _ shrink
        _ = s.card * 512^(q+1) := by rw [pow_succ]; ring
        _ < _ := by rw [← pow_succ']; exact room
    have sub : u' ⊆ u := sdiff_subset
    have left : ∀ i ∈ s', 2^23 + 16*q ≤ (u'.filter (bad i)).card := by
      intro i hi
      have h := many i (mem_filter.mp hi).1
      have loss : (u.filter (bad i)).card ≤ (u'.filter (bad i)).card + (touch t).card := by
        apply card_le_card_sdiff_add_card.trans
        apply Nat.add_le_add_right
        apply card_le_card
        intro v hv
        simp only [u', mem_sdiff, mem_filter] at hv ⊢
        exact ⟨⟨hv.1.1, hv.2⟩, hv.1.2⟩
      have := width t
      omega
    obtain ⟨w, hw, hwq, hwc, hits⟩ := ih s' u' ((card_le_card sub).trans hu) left small
    refine ⟨insert t w, insert_subset ht (hw.trans sub),
      (card_insert_le _ _).trans (Nat.succ_le_succ hwq), ?_, ?_⟩
    · intro v hv z hz hne
      rcases mem_insert.mp hv with rfl|hvw
      · rcases mem_insert.mp hz with rfl|hzw
        · exact (hne rfl).elim
        · exact fun he => (mem_sdiff.mp (hw hzw)).2 (symm _ _ he)
      · rcases mem_insert.mp hz with rfl|hzw
        · exact (mem_sdiff.mp (hw hvw)).2
        · exact hwc _ hvw _ hzw hne
    · intro i hi
      by_cases h : bad i t
      · exact ⟨t, mem_insert_self _ _, h⟩
      obtain ⟨v, hv, hb⟩ := hits i (mem_filter.mpr ⟨hi, h⟩)
      exact ⟨v, mem_insert_of_mem hv, hb⟩

private theorem growth (a n : ℕ) :
    (a+n) * a^n ≤ a * (a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (a+n) * a^n * (a+1) := by
        rw [pow_succ, show a + n.succ = a + n + 1 by omega]
        conv => rhs; rw [show (a+n) * a^n * (a+1) =
          (a+n+1) * (a^n * a) + n*a^n by ring]
        exact Nat.le_add_right _ _
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ ih

private theorem budget (a c n b : ℕ) (ha : 0 < a) (hc : a+1 = c) (h : n < 2^b) :
    n * a^(a*b) < c^(a*b) := by
  subst c
  have hb : 2 * a^a ≤ (a+1)^a := by
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [← mul_assoc, mul_two]
    exact growth a a
  rw [pow_mul, pow_mul]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by positivity))
  rw [← mul_pow]
  exact Nat.pow_le_pow_left hb b

/-- A simultaneous choice for any population below 2^256. The
physical application has at least 16,779,669 tests per candidate. -/
theorem cover (touch : T → Finset T) (width : ∀ t, (touch t).card ≤ 16)
    (symm : ∀ t v, t ∈ touch v → v ∈ touch t)
    (s : Finset I) (u : Finset T) (hs : s.card < 2^256) (hu : u.card ≤ 2^32)
    (many : ∀ i ∈ s, 10485760 ≤ (u.filter (bad i)).card) :
    ∃ w ⊆ u, w.card ≤ 131072 ∧
      (∀ t ∈ w, ∀ v ∈ w, t ≠ v → t ∉ touch v) ∧
      ∀ i ∈ s, ∃ t ∈ w, bad i t :=
  coverAux bad touch width symm (512*256) s u hu many (budget 512 513 s.card 256 (by decide) rfl hs)

/-- Replacing an exceptional zero can retain its old label, gain a
second label and simultaneously obstruct the only possible slope. -/
theorem secant {K : Type*} [Field K] (t v : I → K) (inj : Function.Injective t)
    (spans : ∀ a c : K, ∃ j, v j ≠ a + t j * c) (i : I) (s : K) :
    ∃ j, j ≠ i ∧ ∃ a c, v i = a + t i * c ∧ v j = a + t j * c ∧ c ≠ s := by
  obtain ⟨j, hj⟩ := spans (v i - t i * s) s
  have hji : j ≠ i := by
    intro h
    subst j
    exact hj (by ring)
  let c := (v j - v i) / (t j - t i)
  have eq : (t j - t i) * c = v j - v i := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (fun he => hji (inj he)))
  have h : v j = v i - t i * c + t j * c := by
    calc
      _ = v i + (v j - v i) := by ring
      _ = _ := by rw [← eq]; ring
  refine ⟨j, hji, v i - t i * c, c, by ring, h, ?_⟩
  exact fun e => hj (e ▸ h)

/-- A gain in the sum of scores is strict as soon as a previously
exceptional slot becomes incident to one more selected challenge. -/
theorem total (s : Finset I) (a b : I → ℕ) (old : ∀ i ∈ s, a i ≤ b i)
    (gain : ∃ i ∈ s, a i < b i) : ∑ i ∈ s, a i < ∑ i ∈ s, b i :=
  sum_lt_sum old gain

end ProximityGap.McaOrbitSwaps

#print axioms ProximityGap.McaOrbitSwaps.step
#print axioms ProximityGap.McaOrbitSwaps.coverAux
#print axioms ProximityGap.McaOrbitSwaps.cover
#print axioms ProximityGap.McaOrbitSwaps.secant
#print axioms ProximityGap.McaOrbitSwaps.total
