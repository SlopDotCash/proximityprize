/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Sharp partial summation with integer removal counts

The entry cap at i is the tail of b starting at i. A unit of b j may be
removed at any i ≤ j. Assigning it to a most expensive such i attains the
upper bound. This is an exact statement about the relaxed accounting problem.
-/
set_option autoImplicit false
namespace ProximityGap.CascadeSharpness
open Finset

def peak (c : ℕ → ℚ) : ℕ → ℚ
| 0 => 0
| i+1 => max (peak c i) (c i)

def step (c : ℕ → ℚ) (i : ℕ) : ℚ := peak c (i+1) - peak c i

def tail (n : ℕ) (b : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ range n, if i ≤ j then b j else 0

def Allows (n : ℕ) (b r : ℕ → ℕ) : Prop :=
  ∀ i < n, tail n r i ≤ tail n b i

def cost (n : ℕ) (c : ℕ → ℚ) (r : ℕ → ℕ) : ℚ :=
  ∑ i ∈ range n, c i * (r i : ℚ)

theorem peak_sum (c : ℕ → ℚ) (j : ℕ) :
    ∑ i ∈ range j, step c i = peak c j := by
  unfold step
  rw [sum_range_sub]
  simp [peak]

theorem sum_tail (n : ℕ) (c : ℕ → ℚ) (b : ℕ → ℕ) :
    ∑ i ∈ range n, step c i * tail n b i = cost n (fun i => peak c (i+1)) b := by
  unfold tail cost
  simp only [Nat.cast_sum, mul_sum, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hf : ((range n).filter fun i => i ≤ j) = range (j+1) := by
    ext i
    simp only [mem_filter,mem_range]
    have := mem_range.mp hj
    omega
  rw [← sum_filter, hf, ← sum_mul, peak_sum]

theorem upper {n : ℕ} {b r : ℕ → ℕ} (h : Allows n b r) (c : ℕ → ℚ) :
    cost n c r ≤ ∑ i ∈ range n, step c i * tail n b i := by
  have h₁ : cost n c r ≤ cost n (fun i => peak c (i+1)) r := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (by simp [peak]) (by positivity)
  rw [← sum_tail] at h₁
  refine h₁.trans (sum_le_sum ?_)
  intro i hi
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h i (mem_range.mp hi)))
    (sub_nonneg.mpr (by simp [peak]))

theorem winner (c : ℕ → ℚ) (hc : ∀ i, 0 ≤ c i) (j : ℕ) :
    ∃ i ≤ j, c i = peak c (j+1) := by
  induction j with
  | zero => exact ⟨0, le_rfl, by simp [peak, hc]⟩
  | succ j ih =>
    obtain ⟨i,hi,he⟩ := ih
    rw [peak]
    rcases le_total (peak c (j+1)) (c (j+1)) with h | h
    · exact ⟨j+1, le_rfl, (max_eq_right h).symm⟩
    · exact ⟨i, hi.trans (Nat.le_succ j), he.trans (max_eq_left h).symm⟩

def send (n : ℕ) (b dest : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ range n, if dest j = i then b j else 0

theorem send_allowed (n : ℕ) (b dest : ℕ → ℕ) (hd : ∀ j, dest j ≤ j) :
    Allows n b (send n b dest) := by
  intro i _
  unfold tail send
  rw [← sum_filter, sum_comm]
  apply sum_le_sum
  intro j hj
  rw [sum_ite_eq]
  simp only [mem_filter,mem_range]
  have := hd j
  split_ifs <;> omega

theorem send_cost (n : ℕ) (b dest : ℕ → ℕ) (hd : ∀ j, dest j ≤ j) (c : ℕ → ℚ) :
    cost n c (send n b dest) = cost n (fun j => c (dest j)) b := by
  unfold cost send
  simp only [Nat.cast_sum, mul_sum, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  simp [sum_ite_eq, (hd j).trans_lt (mem_range.mp hj)]

/-- The partial summation upper bound is attained by integral removals. -/
theorem sharp (n : ℕ) (b : ℕ → ℕ) (c : ℕ → ℚ) (hc : ∀ i, 0 ≤ c i) :
    IsGreatest {x | ∃ r, Allows n b r ∧ x = cost n c r}
      (∑ i ∈ range n, step c i * tail n b i) := by
  choose dest hd he using winner c hc
  refine ⟨⟨send n b dest, send_allowed n b dest hd, ?_⟩, ?_⟩
  · rw [sum_tail, send_cost n b dest hd]
    simp_rw [he]
  · rintro _ ⟨r,hr,rfl⟩
    exact upper hr c

#print axioms upper
#print axioms sharp

end ProximityGap.CascadeSharpness
