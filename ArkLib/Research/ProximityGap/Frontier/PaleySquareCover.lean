/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A square cover turns a quadratic sign sum into an intersection count

Each difference has two sets of multiples. Within either family the
sets are disjoint. Across families an ordered pair has one common
value for equal signs and none for opposite signs.
-/

namespace ProximityGap.PaleySquareCover

open Finset

variable {α β : Type*} [DecidableEq β]

/-- Evaluate cardinality against a fixed set by slicing a disjoint union. -/
theorem slices (D : Finset α) (A : α → Finset β)
    (h : (D : Set α).PairwiseDisjoint A) (B : Finset β) :
    ((D.biUnion A) ∩ B).card = ∑ x ∈ D, (A x ∩ B).card := by
  have he : D.biUnion A ∩ B = D.biUnion fun x => A x ∩ B := by
    ext z
    simp only [mem_inter, mem_biUnion]
    constructor
    · rintro ⟨⟨x, hx, hz⟩, hb⟩
      exact ⟨x, hx, hz, hb⟩
    · rintro ⟨x, hx, hz, hb⟩
      exact ⟨⟨x, hx, hz⟩, hb⟩
  rw [he]
  apply card_biUnion
  intro i hi j hj hij
  exact (h hi hj hij).mono inter_subset_left inter_subset_left

/-- Exact conversion, with the diagonal included. A sign is represented
by an integer so the output is directly a squared discrepancy. -/
theorem transfer (D : Finset α) (A B : α → Finset β) (s : α → ℤ)
    (ha : (D : Set α).PairwiseDisjoint A) (hb : (D : Set α).PairwiseDisjoint B)
    (hc : ∀ x ∈ D, ∀ y ∈ D, 2 * ((A x ∩ B y).card : ℤ) = 1 + s x * s y) :
    2 * ((D.biUnion A ∩ D.biUnion B).card : ℤ) =
      (D.card : ℤ) ^ 2 + (∑ x ∈ D, s x) ^ 2 := by
  have count : (D.biUnion A ∩ D.biUnion B).card =
      ∑ x ∈ D, ∑ y ∈ D, (A x ∩ B y).card := by
    rw [slices D A ha]
    apply sum_congr rfl
    intro x _
    rw [inter_comm, slices D B hb]
    exact sum_congr rfl fun y _ => by rw [inter_comm]
  rw [count]
  push_cast
  rw [mul_sum]
  calc
    _ = ∑ x ∈ D, ∑ y ∈ D, (1 + s x * s y) := by
      apply sum_congr rfl
      intro x hx
      rw [mul_sum]
      exact sum_congr rfl (hc x hx)
    _ = _ := by
      simp_rw [sum_add_distrib, ← mul_sum]
      rw [← sum_mul]
      simp [pow_two]

/-- A row of the mixed-radix cover has no wrap until it reaches the
group order. Its quotient and remainder recover the input pair. -/
theorem digit_unique (a i j i' j' : ℕ) (hi : i < a) (hi' : i' < a)
    (h : i + a * j = i' + a * j') : i = i' ∧ j = j' := by
  have hj : j = j' := by
    rcases lt_trichotomy j j' with hl | he | hg
    · have hh := Nat.mul_le_mul_left a (show j + 1 ≤ j' from hl)
      rw [Nat.mul_add, mul_one] at hh
      omega
    · exact he
    · have hh := Nat.mul_le_mul_left a (show j' + 1 ≤ j from hg)
      rw [Nat.mul_add, mul_one] at hh
      omega
  subst j'
  exact ⟨Nat.add_right_cancel h, rfl⟩

/-- On the part of the cover outside the repeated interval a congruence
of mixed-radix codes is already equality. -/
theorem no_wrap (P a c u v : ℕ) (hu : u < a * c) (hv : v < a * c)
    (h : a * c ≤ P + u % P) (he : u % P = v % P) : u = v := by
  by_cases hp : P = 0
  · simpa [hp] using he
  have bound (w : ℕ) (hw : w < a * c) (he' : u % P = w % P) : w < P := by
    by_contra! hn
    have h₁ := Nat.mod_add_div w P
    have h₂ := Nat.mul_le_mul_left P ((Nat.le_div_iff_mul_le (by omega : 0 < P)).mpr
      (show 1 * P ≤ w by simpa using hn))
    rw [mul_one] at h₂
    omega
  have hv' := bound v hv he
  rw [Nat.mod_eq_of_lt (bound u hu rfl), Nat.mod_eq_of_lt hv'] at he
  exact he

/-- Every residue has a two-digit representative. Off the repeated
interval it has exactly one. -/
theorem unique_code (P a c r : ℕ) (ha : 0 < a) (hP : P ≤ a * c)
    (hr : r < P) (h : a * c ≤ P + r) :
    ∃! z : ℕ × ℕ, z.1 < a ∧ z.2 < c ∧ (z.1 + a * z.2) % P = r := by
  have h₀ : r % a + a * (r / a) = r := Nat.mod_add_div _ _
  refine ⟨(r % a, r / a), ?_, ?_⟩
  · refine ⟨Nat.mod_lt r ha, (Nat.div_lt_iff_lt_mul ha).mpr ?_, ?_⟩
    · rw [mul_comm]
      exact hr.trans_le hP
    · change (r % a + a * (r / a)) % P = r
      rw [h₀, Nat.mod_eq_of_lt hr]
  rintro ⟨i, j⟩ ⟨hi, hj, he⟩
  change i < a at hi
  change j < c at hj
  change (i + a * j) % P = r at he
  have ht : i + a * j < a * c := by
    have hj' := Nat.mul_le_mul_left a (show j + 1 ≤ c from hj)
    rw [Nat.mul_add, mul_one] at hj'
    omega
  have hu : i + a * j = r :=
    no_wrap P a c _ _ ht (hr.trans_le hP) (by rwa [he]) (by rw [he, Nat.mod_eq_of_lt hr])
  exact Prod.ext (digit_unique a _ _ _ _ hi (Nat.mod_lt r ha) (hu.trans h₀.symm)).1
    (digit_unique a _ _ _ _ hi (Nat.mod_lt r ha) (hu.trans h₀.symm)).2

#print axioms unique_code
#print axioms slices
#print axioms transfer
#print axioms digit_unique
#print axioms no_wrap

end ProximityGap.PaleySquareCover
