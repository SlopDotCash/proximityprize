/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Ordered tuple moments for one simultaneous test

The predicate tracks prefixes chosen after the seed. A lower bound on
one-step extensions and an upper bound for each full list of candidates
give a moment inequality and a tail bound. The choice of replies is
arbitrary, and the counting space of unfiltered candidates is fixed.
-/

namespace ProximityGap.DeepBatch.Moment
open Finset
open scoped Classical

variable {X T : Type*}

/-- Count accepted completions of a prefix, storing the latest entry first. -/
noncomputable def completions (candidates : Finset X) (ok : List X → Prop) :
    ℕ → List X → ℕ
  | 0, xs => if ok xs then 1 else 0
  | m + 1, xs => ∑ x ∈ candidates, completions candidates ok m (x :: xs)

/-- Greedy extension counting. In the fold application the forbidden
choices lie in a low-dimensional affine subspace. -/
theorem lower (candidates : Finset X) (ok : List X → Prop) (m b : ℕ)
    (step : ∀ xs : List X, xs.length < m → ok xs →
      b ≤ #{x ∈ candidates | ok (x :: xs)})
    (r : ℕ) (xs : List X) (len : r + xs.length = m) (h : ok xs) :
    b ^ r ≤ completions candidates ok r xs := by
  induction r generalizing xs with
  | zero => simp [completions, h]
  | succ r ih =>
    let s := candidates.filter (fun x => ok (x :: xs))
    have hs : b ≤ #s := step xs (by omega) h
    calc
      _ = b * b ^ r := pow_succ' b r
      _ ≤ #s * b ^ r := Nat.mul_le_mul_right _ hs
      _ = ∑ _ ∈ s, b ^ r := by simp
      _ ≤ ∑ x ∈ s, completions candidates ok r (x :: xs) := by
        apply Finset.sum_le_sum
        intro x hx
        exact ih _ (by simp only [List.length_cons]; omega) (mem_filter.mp hx).2
      _ ≤ ∑ x ∈ candidates, completions candidates ok r (x :: xs) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [completions]

/-- Count by the unfiltered candidate tuple first. -/
theorem upper (seeds : Finset T) (candidates : Finset X)
    (ok : T → List X → Prop) (m bound : ℕ)
    (fixed : ∀ xs : List X, xs.length = m → #{t ∈ seeds | ok t xs} ≤ bound)
    (r : ℕ) (xs : List X) (len : r + xs.length = m) :
    ∑ t ∈ seeds, completions candidates (ok t) r xs ≤ #candidates ^ r * bound := by
  induction r generalizing xs with
  | zero =>
    have h := fixed xs (by omega)
    simpa only [completions, pow_zero, one_mul, card_filter] using h
  | succ r ih =>
    simp only [completions]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ candidates, #candidates ^ r * bound := by
        apply Finset.sum_le_sum
        intro x _
        exact ih (x :: xs) (by simp only [List.length_cons]; omega)
      _ = _ := by simp [pow_succ']; ring

/-- The main moment inequality. Here `bad t` counts distinct labels for
a strategy at seed `t` and `D` bounds the part in the prior affine span. -/
theorem tuple_moment (seeds : Finset T) (candidates : Finset X)
    (ok : T → List X → Prop) (bad : T → ℕ) (m D bound : ℕ)
    (start : ∀ t ∈ seeds, ok t [])
    (step : ∀ t ∈ seeds, ∀ xs : List X, xs.length < m → ok t xs →
      bad t - D ≤ #{x ∈ candidates | ok t (x :: xs)})
    (fixed : ∀ xs : List X, xs.length = m → #{t ∈ seeds | ok t xs} ≤ bound) :
    ∑ t ∈ seeds, (bad t - D) ^ m ≤ #candidates ^ m * bound := by
  apply le_trans _ (upper seeds candidates ok m bound fixed m [] (by simp))
  apply sum_le_sum
  intro t ht
  exact lower candidates (ok t) m _ (step t ht) m [] (by simp) (start t ht)

/-- At a fixed positive threshold, pay for all exceptional seeds. -/
theorem tail (seeds : Finset T) (bad : T → ℕ) (m D total gap : ℕ)
    (moment : ∑ t ∈ seeds, (bad t - D) ^ m ≤ total) :
    #{t ∈ seeds | D + gap ≤ bad t} * gap ^ m ≤ total := by
  let s := seeds.filter (fun t => D + gap ≤ bad t)
  calc
    _ = ∑ _ ∈ s, gap ^ m := by simp [s]
    _ ≤ ∑ t ∈ s, (bad t - D) ^ m := by
      apply sum_le_sum
      intro t ht
      have h := (mem_filter.mp ht).2
      exact Nat.pow_le_pow_left (by omega) _
    _ ≤ ∑ t ∈ seeds, (bad t - D) ^ m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ total := moment

/-- Fix an evaluation point. Each mask which does not kill the entire
span kills a 1/q fraction of coefficient vectors. In the other direction
each nonzero evaluated vector is killed by at most a 1/q fraction of masks.
This bounds the fraction of masks killing the span by the fraction of
coefficient vectors giving zero before the mask. -/
theorem masks (coeff : Finset X) (forms : Finset T) (q : ℕ) (hq : 1 < q)
    (P : T → X → Prop) (zero : X → Prop) (kills : T → Prop)
    (row : ∀ t ∈ forms, #coeff + (q-1) * #coeff * (if kills t then 1 else 0) ≤
        q * #{x ∈ coeff | P t x})
    (col : ∀ x ∈ coeff, q * #{t ∈ forms | P t x} ≤
        #forms + (q-1) * #forms * (if zero x then 1 else 0)) :
    #coeff * #{t ∈ forms | kills t} ≤ #forms * #{x ∈ coeff | zero x} := by
  have ht : ∑ t ∈ forms, (#coeff + (q-1) * #coeff * (if kills t then 1 else 0)) ≤
      ∑ x ∈ coeff, (#forms + (q-1) * #forms * (if zero x then 1 else 0)) := by
    apply le_trans (sum_le_sum row)
    apply le_trans _ (sum_le_sum col)
    simp only [card_filter, ← mul_sum]
    rw [sum_comm]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum, ← card_filter] at ht
  rw [mul_comm #forms #coeff, add_le_add_iff_left, mul_assoc, mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_left ht (by omega)

/-- Sum the fixed-point estimate over a finite extension sample. The zero
coefficient tuple always counts. Every other tuple contributes at most
`roots` points. -/
theorem extension {Z : Type*} (coeff : Finset X) (forms : Finset T) (points : Finset Z)
    (killed : Z → T → Prop) (zero : Z → X → Prop) (roots : ℕ)
    (fixed : ∀ z ∈ points, #coeff * #{t ∈ forms | killed z t} ≤
        #forms * #{x ∈ coeff | zero z x})
    (origin : X)
    (few : ∀ x ∈ coeff, x ≠ origin → #{z ∈ points | zero z x} ≤ roots) :
    #coeff * (∑ z ∈ points, #{t ∈ forms | killed z t}) ≤
       #forms * (#points + #coeff * roots) := by
  rw [mul_sum]
  apply le_trans (sum_le_sum fixed)
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ coeff, ((if x = origin then #points else 0) + roots) := by
      apply sum_le_sum
      intro x hx
      rw [← card_filter]
      by_cases he : x = origin
      · simp only [he, ↓reduceIte]
        exact (card_le_card (filter_subset _ _)).trans (Nat.le_add_right _ _)
      · simpa [he] using few x hx he
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, sum_ite_eq']
      split <;> omega

#print axioms masks
#print axioms extension
#print axioms tuple_moment
#print axioms tail
end ProximityGap.DeepBatch.Moment
