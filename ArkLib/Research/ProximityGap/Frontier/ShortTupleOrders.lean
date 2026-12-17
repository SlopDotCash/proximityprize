/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Card

/-!
# Spacing the orders from a fixed positive tuple

Fix a tuple of the four positive-slot exponents. Vary the exponent b of
the ordinate. Under the grade cap, the order is a minimum of two branches.
For short tuples the falling branch is out of range throughout the window.
The results here start with this expression for the order.
-/

namespace ProximityGap.ShortTupleOrders

open Finset

/-- Grade allowance for promotions at the specified ordinate exponent. -/
def room (C x b : ℕ) : ℕ := (C - 5 * x - 3 * b) / 2

/-- The part of the order coming from the grade cap, with c slots left
at the top. -/
def falling (C x c b : ℕ) : ℕ :=
  b + 3 * room C x b + min (room C x b) c

/-- The other branch uses the largest promotion ignoring grade. -/
def value (δ : ℕ → ℕ) (C x c b : ℕ) : ℕ :=
  min (b + δ b) (falling C x c b)

theorem drop {C x c i j : ℕ} (hj : 5 * x + 3 * j ≤ C) (h : i + 2 ≤ j) :
    falling C x c j + 7 ≤ falling C x c i := by
  have h₁ : j + room C x j + 1 ≤ i + room C x i := by
    unfold room
    omega
  have h₂ : min (room C x j) c ≤ min (room C x i) c := by omega
  unfold falling
  omega

theorem short {C x c b X v hi : ℕ} (hx : x ≤ X) (hb : b + x ≤ v)
    (hC : 3 * v + 2 * X ≤ C) (hhi : hi + 4 * X < v + 3 * ((C - 3 * v) / 2)) :
    hi < falling C x c b := by
  have h₁ : (C - 3 * v) / 2 + (v - (b + x)) ≤ room C x b + x := by
    unfold room
    omega
  unfold falling
  omega

/-- Count values in an interval, allowing several branches, each of
which has a known spacing. -/
theorem separated (S : Finset ℕ) (f : ℕ → ℕ) (a u : ℕ)
    (bounds : ∀ i ∈ S, a ≤ f i ∧ f i ≤ a + u)
    (step : ∀ i ∈ S, ∀ j ∈ S, i < j → f j + 7 ≤ f i) :
    S.card ≤ u / 7 + 1 := by
  rw [← card_range (u / 7 + 1)]
  refine card_le_card_of_injOn (fun i => (f i - a) / 7) ?_ ?_
  · intro i hi
    have hh := bounds i hi
    rw [mem_coe, mem_range]
    change (f i - a) / 7 < u / 7 + 1
    omega
  · intro i hi j hj he
    change (f i - a) / 7 = (f j - a) / 7 at he
    have h₁ := bounds i hi
    have h₂ := bounds j hj
    rcases lt_trichotomy i j with lt | eq | gt
    · have := step i hi j hj lt
      omega
    · exact eq
    · have := step j hj i hi gt
      omega

theorem rising (δ : ℕ → ℕ) (mono : Monotone δ) (S : Finset ℕ) (a u : ℕ)
    (bounds : ∀ i ∈ S, a ≤ i + δ i ∧ i + δ i ≤ a + u) :
    S.card ≤ u + 1 := by
  rw [← card_range (u + 1)]
  refine card_le_card_of_injOn (fun i => i + δ i - a) ?_ ?_
  · intro i hi
    have := bounds i hi
    rw [mem_coe, mem_range]
    change i + δ i - a < u + 1
    omega
  · intro i hi j hj he
    change i + δ i - a = j + δ j - a at he
    have h₁ := bounds i hi
    have h₂ := bounds j hj
    rcases le_total i j with h | h
    · have := mono h
      omega
    · have := mono h
      omega

/-- Only the rising branch can win on this interval. -/
theorem few (δ : ℕ → ℕ) (mono : Monotone δ) (S : Finset ℕ)
    (a u C x c X v : ℕ) (hx : x ≤ X) (hC : 3 * v + 2 * X ≤ C)
    (hhi : a + u + 4 * X < v + 3 * ((C - 3 * v) / 2))
    (hb : ∀ b ∈ S, b + x ≤ v)
    (hs : ∀ b ∈ S, a ≤ value δ C x c b ∧ value δ C x c b ≤ a + u) :
    S.card ≤ u + 1 := by
  apply rising δ mono S a u
  intro b h
  have h₁ := short (c := c) hx (hb b h) hC hhi
  have h₂ := hs b h
  unfold value at h₂
  omega

/-- One increasing sequence and two decreasing sequences, one for each parity. -/
theorem general (δ : ℕ → ℕ) (mono : Monotone δ) (S : Finset ℕ)
    (a u C x c : ℕ) (hb : ∀ b ∈ S, 5 * x + 3 * b ≤ C)
    (hs : ∀ b ∈ S, a ≤ value δ C x c b ∧ value δ C x c b ≤ a + u) :
    S.card ≤ (u + 1) + 2 * (u / 7 + 1) := by
  let R := S.filter fun b => b + δ b ≤ falling C x c b
  let T (r : ℕ) := S.filter fun b => falling C x c b < b + δ b ∧ b % 2 = r
  have hR : R.card ≤ u + 1 := by
    apply rising δ mono R a u
    intro b h
    obtain ⟨h₁, h₂⟩ := mem_filter.mp h
    have := hs b h₁
    unfold value at this
    omega
  have hT (r : ℕ) : (T r).card ≤ u / 7 + 1 := by
    apply separated (T r) (falling C x c) a u
    · intro b h
      obtain ⟨h₁, h₂, _⟩ := mem_filter.mp h
      have := hs b h₁
      unfold value at this
      omega
    · intro i hi j hj hij
      obtain ⟨_, _, h₁⟩ := mem_filter.mp hi
      obtain ⟨h, _, h₂⟩ := mem_filter.mp hj
      exact drop (hb j h) (by omega)
  have hS : S ⊆ R ∪ (T 0 ∪ T 1) := by
    intro b h
    simp only [R, T, mem_union, mem_filter, h, true_and]
    omega
  have h₁ := card_le_card hS
  have h₂ := card_union_le R (T 0 ∪ T 1)
  have h₃ := card_union_le (T 0) (T 1)
  have h₄ := hT 0
  have h₅ := hT 1
  omega

theorem adaptive : 3 * 517632 + 2 * 99254 ≤ (1812096 : ℕ) ∧
    384000 * (2 * 1073741824 - 723060000) + 4 * 99254 * 1073741824 <
    (517632 + 3 * ((1812096 - 3 * 517632) / 2)) * 1073741824 := by
  decide

#print axioms room
#print axioms falling
#print axioms value
#print axioms drop
#print axioms short
#print axioms separated
#print axioms rising
#print axioms few
#print axioms general
#print axioms adaptive

end ProximityGap.ShortTupleOrders
