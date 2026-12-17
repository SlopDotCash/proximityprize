/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A shared incidence bound for two kinds of witnesses

A regular witness needs only a few pole hits, while an irregular one
needs more than half the sites on one pole in a single equation group.
Count both with the same capacity, truncating regular contributions
along large groups. A second argument treats a canceled pole.
-/

set_option autoImplicit false
namespace ProximityGap.McaAllPencils
open Finset

variable {I J T : Type*}

private theorem two {A : Type*} [DecidableEq A] {a b : A} {S : Finset A}
    (f : A → ℕ) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    f a + f b ≤ ∑ i ∈ S, f i := by
  have sub : ({a,b} : Finset A) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa only [sum_pair hne] using
    sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.zero_le (f i))

/-- Either projection without repetitions suffices. Two distinct edges
sharing a left endpoint force *every* edge to have that left endpoint. -/
theorem starProjection (E : Finset (I × J))
    (meet : ∀ x ∈ E, ∀ y ∈ E, x.1 = y.1 ∨ x.2 = y.2) :
    Set.InjOn Prod.fst (E : Set (I × J)) ∨ Set.InjOn Prod.snd (E : Set (I × J)) := by
  by_cases h : Set.InjOn Prod.fst (E : Set (I × J))
  · exact Or.inl h
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨x, hx, y, hy, he, hne⟩ := h
  have all (v : I × J) (hv : v ∈ E) : v.1 = x.1 := by
    by_contra hn
    have ha := (meet v hv x hx).resolve_left hn
    have hb := (meet v hv y hy).resolve_left (fun hs => hn (hs.trans he.symm))
    exact hne (Prod.ext he (ha.symm.trans hb))
  right
  intro u hu v hv huv
  exact Prod.ext ((all u hu).trans (all v hv).symm) huv

/-- Large group pairs on two poles have a common endpoint, so there
can be at most `m / g` of them when `g` is positive. -/
theorem pairBound [DecidableEq I] [DecidableEq J] (E : Finset (I × J))
    (l : I → ℕ) (r : J → ℕ) {m g : ℕ} (hg : 0 < g)
    (hl : ∑ i ∈ E.image Prod.fst, l i ≤ m)
    (hr : ∑ j ∈ E.image Prod.snd, r j ≤ m)
    (big : ∀ x ∈ E, m + g ≤ l x.1 + r x.2) : E.card * g ≤ m := by
  have L (x : I × J) (hx : x ∈ E) : x.1 ∈ E.image Prod.fst :=
    mem_image_of_mem _ hx
  have R (x : I × J) (hx : x ∈ E) : x.2 ∈ E.image Prod.snd :=
    mem_image_of_mem _ hx
  have meet (x : I × J) (hx : x ∈ E) (y : I × J) (hy : y ∈ E) :
      x.1 = y.1 ∨ x.2 = y.2 := by
    by_cases h : x.1 = y.1
    · exact Or.inl h
    right
    by_contra hn
    have u := (two l (L x hx) (L y hy) h).trans hl
    have v := (two r (R x hx) (R y hy) hn).trans hr
    have := big x hx
    have := big y hy
    omega
  rw [show E.card * g = ∑ _x ∈ E, g by simp]
  rcases starProjection E meet with hi | hi
  · rw [sum_image hi] at hl
    refine le_trans (sum_le_sum ?_) hl
    intro x hx
    have := (single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (R x hx)).trans hr
    have := big x hx
    omega
  · rw [sum_image hi] at hr
    refine le_trans (sum_le_sum ?_) hr
    intro x hx
    have := (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (L x hx)).trans hl
    have := big x hx
    omega

/-- Summing the contributions of a population in the other order. -/
theorem paid [DecidableEq T] (G : Finset I) (S : Finset T) (hit : I → Finset T)
    (w : I → ℕ) (g : ℕ)
    (cover : ∀ t ∈ S, g ≤ ∑ i ∈ G, if t ∈ hit i then w i else 0) :
    S.card * g ≤ ∑ i ∈ G, (hit i).card * w i := by
  calc
    _ = ∑ _t ∈ S, g := by simp
    _ ≤ ∑ t ∈ S, ∑ i ∈ G, if t ∈ hit i then w i else 0 :=
      sum_le_sum cover
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [← sum_filter]
      have hs : S.filter (fun t => t ∈ hit i) ⊆ hit i :=
        fun t ht => (mem_filter.mp ht).2
      simpa using Nat.mul_le_mul_right (w i) (card_le_card hs)

/-- A group supports at most `K` regular labels and `U` exceptional
labels. Large groups have enough spare capacity to pay for both. -/
theorem share [DecidableEq T] (G : Finset I) (S R : Finset T)
    (reg rare : I → Finset T) (s : I → ℕ) {m g K U : ℕ}
    (room : 2 * ((K + U) * g) ≤ m * K)
    (hr : ∀ i ∈ G, (reg i).card ≤ K) (hu : ∀ i ∈ G, (rare i).card ≤ U)
    (small : ∀ t ∈ S, g ≤ ∑ i ∈ G, if t ∈ reg i then min (s i) g else 0)
    (large : ∀ t ∈ R, ∃ i ∈ G, t ∈ rare i ∧ m < 2 * s i) :
    (S.card + R.card) * g ≤ (∑ i ∈ G, s i) * K := by
  let w (i : I) := if m < 2 * s i then g else 0
  have hR := paid G R rare w g (by
    intro t ht
    obtain ⟨i, hi, hit, size⟩ := large t ht
    have h := single_le_sum (f := fun j => if t ∈ rare j then w j else 0)
      (fun _ _ => Nat.zero_le _) hi
    simpa only [ite_eq_left hit, w, ite_eq_left size] using h)
  have hS := paid G S reg (fun i => min (s i) g) g small
  rw [add_mul]
  refine (Nat.add_le_add hS hR).trans ?_
  rw [← sum_add_distrib, sum_mul]
  refine sum_le_sum fun i hi => ?_
  by_cases h : m < 2 * s i
  · simp only [w, ite_eq_left h]
    have h₁ := Nat.mul_le_mul (hr i hi) (min_le_right (s i) g)
    have h₂ := Nat.mul_le_mul_right g (hu i hi)
    have h₃ := room.trans (Nat.mul_le_mul_right K h.le)
    rw [mul_assoc, add_mul] at h₃
    omega
  · simp only [w, ite_eq_right h, mul_zero, add_zero]
    rw [mul_comm (s i)]
    exact Nat.mul_le_mul (hr i hi) (min_le_left _ _)

/-- Integer comparison for noncanonical rank one, with input bounds
for a regular group and a fixed-product irregular group. -/
theorem budget (n : ℕ)
    (hn : n * 2452 ≤ 2 * 4194304 * 43973087248708714665069250542158182 ∨
      n ≤ 1710 * 68582462248708714665069250542158182) :
    1 + 4194304^2 + n < 154095187621958656428822154526901524485 := by
  omega

theorem room :
    2 * ((43973087248708714665069250542158182 +
      256 * 68582462248708714665069250542158182) * 2452) ≤
      4194304 * 43973087248708714665069250542158182 := by decide

#print axioms budget
#print axioms room
#print axioms starProjection
#print axioms pairBound
#print axioms paid
#print axioms share
end ProximityGap.McaAllPencils
