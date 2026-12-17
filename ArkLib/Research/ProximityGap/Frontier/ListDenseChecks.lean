/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Support costs of independent tests on a dense family of checks

The first estimate charges one greedy pivot to each full block of
the sorted support costs. The survival count uses integer multiplicities
for a product distribution. The final estimate pays for an extension of
the space of checks by all the new dimensions at one label.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
namespace ProximityGap.ListDenseChecks
open Finset

/-- If the first i pivots can cover at most i*d measurements, the
next pivot costs no more than the first cost in block i. -/
theorem blocks (f g : ℕ → ℕ) (k d : ℕ)
    (cheap : ∀ i < k, ∀ j < d, g i ≤ f (i * d + j)) :
    d * (∑ i ∈ range k, g i) ≤ ∑ j ∈ range (k*d), f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, Nat.succ_mul, sum_range_add]
    refine Nat.add_le_add (ih fun i hi => cheap i (by omega)) ?_
    calc
      _ = ∑ _j ∈ range d, g k := by simp
      _ ≤ _ := sum_le_sum fun j hj => cheap k (by omega) j (mem_range.mp hj)

/-- Requiring a zero with probability eight ninths independently at
49 measurements keeps at least one ninth of all checks if their
average number of nonzeros is at most one. This is the pointwise bound. -/
theorem survives (k : ℕ) :
    9^49 ≤ 9^(49-k) + (8*9^48)*k := by
  by_cases z : k = 0
  · norm_num [z]
  by_cases one : k = 1
  · norm_num [one]
  have h : 2 ≤ k := by omega
  calc
    (9:ℕ)^49 ≤ 8*9^48*2 := by norm_num
    _ ≤ 8*9^48*k := Nat.mul_le_mul_left _ h
    _ ≤ _ := Nat.le_add_left _ _

/-- The total number of surviving checks, with multiplicities for
all outcomes of the 49 independent tests. -/
theorem surviving_mass {ι : Type*} (s : Finset ι) (nonzeros : ι → ℕ)
    (mean : ∑ i ∈ s, nonzeros i ≤ s.card) :
    s.card * 9^48 ≤ ∑ i ∈ s, 9^(49-nonzeros i) := by
  have total : (∑ _i ∈ s, (9:ℕ)^49) ≤
      ∑ i ∈ s, (9^(49-nonzeros i) + (8*9^48)*nonzeros i) :=
    sum_le_sum fun i _ => survives (nonzeros i)
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at total
  have cap := Nat.mul_le_mul_left (8*9^48) mean
  have big := total.trans (Nat.add_le_add (le_refl _) cap)
  have split : s.card * 9^49 = s.card*9^48 + (8*9^48)*s.card := by ring
  rw [split] at big
  exact Nat.le_of_add_le_add_right big

/-- The upper bound from shortening contradicts the lower bound on
the total, once the finite binomial calculation has been supplied. -/
theorem dense {ι : Type*} (s : Finset ι) (nonzeros : ι → ℕ)
    (mean : ∑ i ∈ s, nonzeros i ≤ s.card)
    (lower : 34 * 154095187621958656428822154526901524485 ≤ s.card)
    (upper : (∑ i ∈ s, 9 ^ (49 - nonzeros i)) ≤
      32300357492640322690159099812061352309022194767452850832942174644068666657901183664184) :
    False := by
  have h := surviving_mass s nonzeros mean
  omega

/-- A deficit in rank leaves fewer old support sites. The free
dimensions can be spent when adjoining the next label. -/
theorem extension (m d z added h : ℕ) (small : 51 * d ≤ h)
    (old : m + z * d < 49 * d) (rank : added ≤ z + 1) :
    m+added*d+d ≤ h := by
  have cap := Nat.mul_le_mul_right d rank
  rw [add_mul, one_mul] at cap
  omega

#print axioms blocks
#print axioms survives
#print axioms surviving_mass
#print axioms dense
#print axioms extension
end ProximityGap.ListDenseChecks
