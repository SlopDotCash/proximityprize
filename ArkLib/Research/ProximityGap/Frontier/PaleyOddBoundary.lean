/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd intersections and rational square classes

The degree equations are for a complete bipartite configuration. The variables
u and w are the negatives of the weights of pairs of the same color.
The truncated height inequality and the compactification are external.
-/

namespace ProximityGap.PaleyOddBoundary

open Finset

/-- Boundary coefficient for i red and j blue labels, with branch contribution e. -/
noncomputable def coeff (i j u v w e : ℝ) : ℝ :=
  i + j - 2 + i * (i - 1) / 2 * u + j * (j - 1) / 2 * w - i * j * v + e

/-- The two sides of a partition give the same coefficient. -/
theorem flip (i j r s u v w e : ℝ)
    (hr : s * v - (r - 1) * u = 2) (hs : r * v - (s - 1) * w = 2) :
    coeff i j u v w e = coeff (r - i) (s - j) u v w e := by
  unfold coeff
  linarith only [congrArg (fun x => (2 * i - r) * x) hr,
    congrArg (fun x => (2 * j - s) * x) hs]

/-- For a cluster of size at least three orient it with at most half the red labels.
The excess of the mixed weight above 2/r costs at most 1/6 in total. -/
theorem cluster (i j r u v w e : ℝ) (hr : 6 ≤ r) (hi : 2 * i ≤ r)
    (hk : 3 ≤ i + j) (hu : 0 ≤ i * (i - 1) * u)
    (hw : 0 ≤ j * (j - 1) * w) (he : 0 ≤ e)
    (hv : r * (i * j * v) ≤ 2 * i * j + r / 6) :
    1 / 12 ≤ coeff i j u v w e := by
  have h : r / 4 ≤ r * (i + j - 2) - 2 * i * j := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hk)
    linarith only [h₁, sq_nonneg (2 * i - 3), hr]
  unfold coeff
  apply le_of_mul_le_mul_left _ (show 0 < r by linarith)
  linarith only [h, hv, mul_nonneg (show 0 ≤ r by linarith) hu,
    mul_nonneg (show 0 ≤ r by linarith) hw, mul_nonneg (show 0 ≤ r by linarith) he]

/-- The contribution at a prime uses the total order, including at crossings. -/
theorem truncate (n : ℕ) : 2 * (if n = 0 then 0 else 1) ≤ n + n % 2 := by
  split <;> omega

/-- Combine a truncated count, a lower bound on the adjusted divisor,
and the height inequality. The error is allowed in both estimates. -/
theorem radical (K D count err scale logRad : ℝ)
    (ht : 2 * count ≤ D + logRad + err)
    (he : 2 * scale ≤ K + D / 2 + err)
    (hv : K + D ≤ count + scale + err) :
    2 * scale ≤ logRad + 5 * err := by
  linarith

open scoped symmDiff

/-- A binary space of words of weight at most b uses at most 2b coordinates. -/
theorem active {ι : Type*} [DecidableEq ι] (U : Finset ι) (C : Finset (Finset ι))
    (b : ℕ) (hn : C.Nonempty) (hc : ∀ s ∈ C, ∀ t ∈ C, s ∆ t ∈ C)
    (ha : ∀ x ∈ U, ∃ s ∈ C, x ∈ s) (hb : ∀ s ∈ C, s.card ≤ b) :
    U.card ≤ 2 * b := by
  have half (x : ι) (hx : x ∈ U) :
      2 * (∑ s ∈ C, if x ∈ s then 1 else 0 : ℕ) = C.card := by
    obtain ⟨t, ht, hxt⟩ := ha x hx
    have swap : (∑ s ∈ C, if x ∈ s then 1 else 0 : ℕ) =
        ∑ s ∈ C, if x ∈ s ∆ t then 1 else 0 := by
      refine sum_bij (fun s _ => s ∆ t) (fun s hs => hc s hs t ht) ?_ ?_ ?_
      · intro s _ z _ e
        simpa using congrArg (fun a => a ∆ t) e
      · exact fun s hs => ⟨s ∆ t, hc s hs t ht, symmDiff_symmDiff_cancel_right _ _⟩
      · intro s _
        simp
    have eq (s : Finset ι) :
        (if x ∈ s then 1 else 0 : ℕ) + (if x ∈ s ∆ t then 1 else 0) = 1 := by
      by_cases h : x ∈ s <;> simp [mem_symmDiff, h, hxt]
    rw [two_mul]
    conv_lhs => rhs; rw [swap]
    simp_rw [← sum_add_distrib, eq, sum_const, smul_eq_mul, mul_one]
  have row (s : Finset ι) (hs : s ∈ C) :
      (∑ x ∈ U, if x ∈ s then 1 else 0 : ℕ) ≤ b := by
    rw [sum_ite_mem, sum_const, smul_eq_mul, mul_one]
    exact (card_le_card inter_subset_right).trans (hb s hs)
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hn)
  calc
    U.card * C.card = 2 * ∑ x ∈ U, ∑ s ∈ C, if x ∈ s then 1 else 0 := by
      rw [mul_sum, sum_congr rfl half, sum_const, smul_eq_mul]
    _ ≤ 2 * ∑ _s ∈ C, b := by
      rw [sum_comm]
      exact Nat.mul_le_mul_left _ (sum_le_sum row)
    _ = 2 * b * C.card := by rw [sum_const, smul_eq_mul]; ring

/-- Cauchy's inequality for the support graph with a near-pair budget per
edge and a uniform common-neighbor bound for the remaining pairs. -/
theorem codegree {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (f : ι → κ → ℝ) (L B : ℝ)
    (hf : ∀ y ∈ J, ∑ z ∈ J, ∑ x ∈ I, f x y * f x z ≤
      L * ∑ x ∈ I, f x y + B * J.card) :
    (∑ y ∈ J, ∑ x ∈ I, f x y) ^ 2 ≤
      (I.card : ℝ) * (L * (∑ y ∈ J, ∑ x ∈ I, f x y) + B * J.card ^ 2) := by
  let a (x : ι) := ∑ y ∈ J, f x y
  have h : ∑ x ∈ I, a x ^ 2 ≤ L * (∑ y ∈ J, ∑ x ∈ I, f x y) + B * J.card ^ 2 := by
    have ho (x : ι) : a x ^ 2 = ∑ y ∈ J, ∑ z ∈ J, f x y * f x z := by
      rw [sq, show a x = ∑ y ∈ J, f x y by rfl, sum_mul]
      simp_rw [mul_sum]
    simp_rw [ho]
    rw [sum_comm]
    apply le_trans (b := ∑ y ∈ J, (L * (∑ x ∈ I, f x y) + B * J.card))
    · exact sum_le_sum fun y hy => (sum_comm.trans_le (hf y hy))
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  conv_lhs => rw [sum_comm]
  have h' := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- Solving the quadratic estimate costs the sum of the two budgets. -/
theorem solve (E a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : E ^ 2 ≤ a * E + b ^ 2) : E ≤ a + b := by
  by_contra! h
  nlinarith [mul_pos (show 0 < E - b by linarith) (show 0 < E - a - b by linarith),
    mul_nonneg hb (show 0 ≤ 2 * (E - b) - a by linarith)]

#print axioms flip
#print axioms cluster
#print axioms truncate
#print axioms radical
#print axioms codegree
#print axioms solve
#print axioms active

end ProximityGap.PaleyOddBoundary
