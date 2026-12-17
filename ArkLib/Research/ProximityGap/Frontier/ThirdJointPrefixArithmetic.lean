/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointContactGain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Closed scalar prefixes for joint-capped contact

A joint cap introduces a middle progression of slope two between the usual
slopes four and one. These identities include empty and truncated prefixes.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixArithmetic
open Finset

/-- Sum of a nonnegative arithmetic progression, truncated before zero. -/
def progression (m d n : ℕ) : ℕ :=
  let q := min n ((m+d-1)/d)
  q*m-d*(q*(q-1)/2)

/-- Exact generic progression evaluator. -/
theorem progression_eq (m d n : ℕ) (hd : 0 < d) :
    progression m d n = ∑ s ∈ range n, (m-d*s) := by
  let q := min n ((m+d-1)/d)
  have low {s : ℕ} (hs : s < q) : d*s ≤ m := by
    have hq : s+1 ≤ (m+d-1)/d := by dsimp [q] at hs; omega
    have hh := (Nat.le_div_iff_mul_le hd).mp hq
    have hm : 1 ≤ m+d := by omega
    simp only [Nat.add_mul, Nat.one_mul] at hh
    have hc := Nat.mul_comm s d
    omega
  have high {s : ℕ} (hs : (m+d-1)/d ≤ s) : m ≤ d*s := by
    have hh := (Nat.div_lt_iff_lt_mul hd).mp (show (m+d-1)/d < s+1 by omega)
    have hm : 1 ≤ m+d := by omega
    simp only [Nat.add_mul, Nat.one_mul] at hh
    have hc := Nat.mul_comm s d
    omega
  have he : (∑ s ∈ range q, (m-d*s)) = ∑ s ∈ range n, (m-d*s) := by
    apply sum_subset (range_mono (min_le_left _ _))
    intro s hs hn
    rw [mem_range] at hs hn
    have hq : (m+d-1)/d ≤ s := by omega
    exact Nat.sub_eq_zero_of_le (high hq)
  have total : (∑ s ∈ range q, (m-d*s)) + d*(q*(q-1)/2) = q*m := by
    rw [← sum_range_id, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range q, m := by
        apply sum_congr rfl
        intro s hs
        exact Nat.sub_add_cancel (low (mem_range.mp hs))
      _ = _ := by simp
  change q*m-d*(q*(q-1)/2) = _
  rw [← he]
  omega

/-- Three arithmetic progressions for `min(3s,s+2q,a)`. The argument `n` is
half-open: scalar exponents run from zero through `n-1`. -/
def slice (m n a q : ℕ) : ℕ :=
  let p := min n (min (q+1) (a/3+1))
  let r := min (n-p) (a+1-2*q-p)
  progression m 4 p + progression (m-2*p-2*q) 2 r +
    progression (m-p-r-a) 1 (n-p-r)

/-- The closed formula equals the literal sum of all scalar deficits. -/
theorem slice_eq (m n a q : ℕ) :
    slice m n a q = ∑ s ∈ range n, (m-s-min (3*s) (min (s+2*q) a)) := by
  let p := min n (min (q+1) (a/3+1))
  let r := min (n-p) (a+1-2*q-p)
  have hp : p ≤ n := min_le_left _ _
  have hr : r ≤ n-p := min_le_left _ _
  have split := sum_range_add (fun s => m-s-min (3*s) (min (s+2*q) a)) p (n-p)
  rw [Nat.add_sub_of_le hp] at split
  rw [split]
  have split2 := sum_range_add (fun s => m-(p+s)-min (3*(p+s)) (min (p+s+2*q) a)) r (n-p-r)
  rw [Nat.add_sub_of_le hr] at split2
  rw [split2]
  change progression m 4 p + progression (m-2*p-2*q) 2 r +
    progression (m-p-r-a) 1 (n-p-r) = _
  rw [progression_eq _ _ _ (by decide : 0<4),
    progression_eq _ _ _ (by decide : 0<2), progression_eq _ _ _ (by decide : 0<1)]
  rw [← add_assoc]
  congr 1
  · congr 1
    · apply sum_congr rfl
      intro s hs
      rw [mem_range] at hs
      dsimp [p] at hs
      omega
    · apply sum_congr rfl
      intro s hs
      rw [mem_range] at hs
      dsimp [p,r] at *
      omega
  · apply sum_congr rfl
    intro s hs
    rw [mem_range] at hs
    dsimp [p,r] at *
    omega

/-- Fixed positive-jet allowance after separating the zeroth exponent. -/
def allowance (i j z q : ℕ) : ℕ :=
  min (3*z) (min (z+i+j) (min ((6*z+3*i)/4) (min (z+2*q) (z+q+i/2))))

theorem gain_eq (s i j z q : ℕ) :
    ThirdJointContactGain.gain s i j z q =
      min (3*s) (min (s+2*q) (allowance i j z q)) := by
  unfold ThirdJointContactGain.gain allowance
  omega

/-- Translation of a half-open scalar prefix by the positive-jet degree. -/
theorem shifted_sum (f : ℕ → ℕ) (x n : ℕ) :
    (∑ t ∈ range n, if x ≤ t then f (t-x) else 0) = ∑ s ∈ range (n-x), f s := by
  by_cases hx : x ≤ n
  · rw [← Nat.add_sub_of_le hx, sum_range_add]
    have hz : (∑ t ∈ range x, if x ≤ t then f (t-x) else 0) = 0 := by
      apply sum_eq_zero
      intro t ht
      exact ite_eq_right (by have := mem_range.mp ht; omega)
    rw [hz,zero_add]
    simp
  · have hn : n-x=0 := by omega
    rw [hn,sum_range_zero]
    apply sum_eq_zero
    intro t ht
    exact ite_eq_right (by have := mem_range.mp ht; omega)

#print axioms progression_eq
#print axioms slice_eq
#print axioms gain_eq
#print axioms shifted_sum
end ProximityGap.ThirdJointPrefixArithmetic
