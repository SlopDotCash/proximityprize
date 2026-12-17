/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-! # A discriminant bound from the roots of one MCA layer

A finite calculation of the two and three interval estimates of
mca-shared-price.md §3. We charge each ordered pair of distinct roots
to its actual difference. The second estimate retains the squared
imbalance of the first and second changes in weighted order.
-/
set_option autoImplicit false
namespace ProximityGap.McaRootDiscriminant

open Finset

variable {ι K : Type*} [DecidableEq ι] [Field K]

/-- Ordered product for the monic discriminant, up to a sign. -/
def differences (s : Finset ι) (x : ι → K) : K :=
  ∏ i ∈ s, ∏ j ∈ s.erase i, (x i - x j)

/-- A zero root has infinite order and clipped height one. -/
def height [DecidableEq K] (v : K → ℚ) (x : K) : ℚ := if x = 0 then 1 else min (v x) 1

private theorem order_prod (v : K → ℚ)
    (hm : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  have hone : v 1 = 0 := by
    have h := hm 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    linarith
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty, sum_empty] using hone
  | @insert i s hi ih =>
    have h : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, hm _ _ (hf i (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr h), ih h]

/-- An ultrametric valuation pays for the off-diagonal minima.
The value given to zero by v is never used. -/
theorem pair_budget [DecidableEq K] (s : Finset ι) (x : ι → K) (v : K → ℚ)
    (hm : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (hs : ∀ a b, a ≠ b → min (height v a) (height v b) ≤ v (a-b))
    (hx : Set.InjOn x (↑s : Set ι)) :
    ∑ i ∈ s, ∑ j ∈ s, min (height v (x i)) (height v (x j)) ≤
      (∑ i ∈ s, height v (x i)) + v (differences s x) := by
  have hd : ∀ i ∈ s, ∀ j ∈ s.erase i, x i - x j ≠ 0 := by
    intro i hi j hj
    obtain ⟨hne, hj'⟩ := mem_erase.mp hj
    exact sub_ne_zero.mpr fun he => hne (hx hj' hi he.symm)
  unfold differences
  rw [order_prod v hm s _ (fun i hi => prod_ne_zero_iff.mpr (hd i hi)), ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← add_sum_erase s (fun j => min (height v (x i)) (height v (x j))) hi,
    min_self, order_prod v hm _ _ (hd i hi)]
  exact add_le_add le_rfl (sum_le_sum fun j hj => hs _ _ (sub_ne_zero.mp (hd i hi j hj)))

omit [DecidableEq ι] in
private theorem boxes (s : Finset ι) (h a b c : ι → ℚ) (k : ℚ)
    (hb : ∀ i ∈ s, (0 ≤ a i ∧ a i ≤ 1) ∧ (0 ≤ b i ∧ b i ≤ 1) ∧
      (0 ≤ c i ∧ c i ≤ 1) ∧ a i + b i + c i = k * h i) :
    (∑ i ∈ s, a i)^2 + (∑ i ∈ s, b i)^2 + (∑ i ∈ s, c i)^2 ≤
      k * ∑ i ∈ s, ∑ j ∈ s, min (h i) (h j) := by
  simp only [pow_two, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  obtain ⟨ha,hb',hc,he⟩ := hb i hi
  obtain ⟨ha1,hb1,hc1,he1⟩ := hb j hj
  rcases le_total (h i) (h j) with hij | hji
  · rw [min_eq_left hij, ← he]
    exact add_le_add (add_le_add (mul_le_of_le_one_left ha.1 ha1.2)
      (mul_le_of_le_one_left hb'.1 hb1.2)) (mul_le_of_le_one_left hc.1 hc1.2)
  · rw [min_eq_right hji, ← he1]
    exact add_le_add (add_le_add (mul_le_of_le_one_right ha1.1 ha.2)
      (mul_le_of_le_one_right hb1.1 hb'.2)) (mul_le_of_le_one_right hc1.1 hc.2)

/-- Root sums for ν₁₁, ν₂₁, ν₃₁, ν₃₂. The change to a local
monic chart and the weighted Gauss product identity are separate steps. -/
theorem layer [DecidableEq K] (s : Finset ι) (x : ι → K) (v : K → ℚ)
    (hm : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (hs : ∀ a b, a ≠ b → min (height v a) (height v b) ≤ v (a-b))
    (hx : Set.InjOn x (↑s : Set ι)) (hn : ∀ i ∈ s, x i ≠ 0 → 0 ≤ v (x i)) :
    let h := fun i => height v (x i)
    let e := ∑ i ∈ s, h i
    let u := ∑ i ∈ s, min (2 * h i) 1
    let a := ∑ i ∈ s, min (3 * h i) 1
    let b := ∑ i ∈ s, min (3 * h i) 2
    let d := v (differences s x)
    e*(e-1) + (u-e)^2 ≤ d ∧
      6*e*(e-1) + (a+b-3*e)^2 + 3*(a-b+e)^2 ≤ 6*d := by
  let h := fun i => height v (x i)
  have bounds (i : ι) (hi : i ∈ s) : 0 ≤ h i ∧ h i ≤ 1 := by
    dsimp only [h, height]
    by_cases hne : x i = 0
    · rw [ite_eq_left hne]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [ite_eq_right hne]
      exact ⟨le_min (hn i hi hne) zero_le_one, min_le_right _ _⟩
  have p := pair_budget s x v hm hs hx
  have two := boxes s h (fun i => min (2*h i) 1) (fun i => 2*h i - min (2*h i) 1)
      (fun _ => 0) 2 (by
    intro i hi
    obtain ⟨h0,h1⟩ := bounds i hi
    simp only [min_def]
    split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨le_rfl, zero_le_one⟩, by linarith⟩)
  have three := boxes s h (fun i => min (3*h i) 1)
      (fun i => min (3*h i) 2 - min (3*h i) 1)
      (fun i => 3*h i - min (3*h i) 2) 3 (by
    intro i hi
    obtain ⟨h0,h1⟩ := bounds i hi
    simp only [min_def]
    split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith⟩)
  simp only [sum_sub_distrib, sum_const_zero, ← mul_sum] at two three
  dsimp only [h] at two three
  dsimp only
  constructor
  · linarith only [p, two]
  · linarith only [p, three]

#print axioms pair_budget
#print axioms layer

end ProximityGap.McaRootDiscriminant
