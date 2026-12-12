/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyPencilVariance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Local transfer on both sides of the paired-product pencil

An active line is a matching within each side. Summing the variances
over vertices therefore costs cubic instead of fourth powers of occupancies.
The second part gives the local box regularity estimates for a maximizer.
-/

namespace ProximityGap.PaleyPencilVariance
open Finset

variable {P L S V Q : Type*}

/-- At most twice the first occupancy many vertices contribute, each with
absolute weight at most twice the second occupancy. -/
theorem matching_cost (A T : Finset V) (w : V → ℝ) (i j : ℝ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (ht : (T.card : ℝ) ≤ 2*i)
    (hs : ∀ a ∈ A, a ∉ T → w a = 0) (hw : ∀ a ∈ T, |w a| ≤ 2*j) :
    ∑ a ∈ A, (w a)^2 ≤ 8*(i+j)^3 := by
  classical
  calc
    _ = ∑ a ∈ A ∩ T, (w a)^2 := by
      symm
      refine sum_subset inter_subset_left fun a ha hn => ?_
      have h : a ∉ T := fun h => hn (mem_inter.mpr ⟨ha,h⟩)
      rw [hs a ha h]
      simp
    _ ≤ ∑ _a ∈ T, (2*j)^2 := by
      refine (sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun a _ _ => sq_nonneg (w a))).trans ?_
      refine sum_le_sum fun a ha => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw a ha) 2
    _ = (T.card : ℝ) * (2*j)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2*(i+j) * (2*(i+j))^2 := by
      apply mul_le_mul _ _ (sq_nonneg _) (by linarith)
      · linarith
      · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = _ := by ring

/-- The centered signed degree errors, summed over vertices and pencil
centers. Dividing by p^4 gives the expected sum of ordinary squared errors. -/
theorem vertex_transfer [DecidableEq L] (X : Finset P) (E : Finset L)
    (U : Finset S) (A : Finset V) (I : P → L → ℝ) (D : S → L → ℝ)
    (w : V → L → ℝ) (k : L → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hX : (X.card : ℝ) = p^2)
    (hc : ∀ i ∈ E, ∑ x ∈ X, I x i = p)
    (hpair : ∀ i ∈ E, ∀ j ∈ E, (∑ x ∈ X, I x i * I x j) +
      (∑ d ∈ U, D d i * D d j) = 1 + if i = j then p else 0)
    (hcost : ∀ i ∈ E, ∑ a ∈ A, (w a i)^2 ≤ 8*(k i)^3) :
    (∑ x ∈ X, ∑ a ∈ A, (p * (∑ i ∈ E, w a i * I x i) - ∑ i ∈ E, w a i)^2)
      ≤ 8*p^3 * ∑ i ∈ E, (k i)^3 := by
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ A, p^3 * ∑ i ∈ E, (w a i)^2 := by
      refine sum_le_sum fun a _ => ?_
      refine le_trans (le_of_eq ?_) (variance_bound X E U I D (w a) p hX hc hpair)
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      have he : ∀ i, p * (w a i * I x i) - w a i = w a i * (p * I x i - 1) :=
        fun _ => by ring
      simp only [he]
    _ = p^3 * (∑ i ∈ E, ∑ a ∈ A, (w a i)^2) := by
      rw [← mul_sum, sum_comm]
    _ ≤ p^3 * (∑ i ∈ E, 8*(k i)^3) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hcost) (pow_nonneg hp _)
    _ = _ := by rw [← mul_sum]; ring

/-- Take K(a,(c,d)) to be the product of the two signs at a. -/
noncomputable def box (A : Finset V) (B : Finset Q) (K : V → Q → ℝ) : ℝ :=
  ∑ q ∈ B, (∑ a ∈ A, K a q)^2

/-- The contribution with one vertex fixed. -/
noncomputable def localBox (A : Finset V) (B : Finset Q) (K : V → Q → ℝ) (a : V) : ℝ :=
  ∑ q ∈ B, K a q * ∑ b ∈ A, K b q

/-- A quadratic subset bound for the local box scores, independent of any
ordering or signs. Apply maximality to the factor on the smaller set. -/
theorem local_mass (A T : Finset V) (B : Finset Q) (K : V → Q → ℝ) :
    (∑ a ∈ T, localBox A B K a)^2 ≤ box T B K * box A B K := by
  unfold localBox box
  rw [sum_comm]
  simp only [← sum_mul]
  exact sum_mul_sq_le_sq_mul_sq B _ _

/-- Deleting just one vertex at a maximizing rectangle gives a pointwise
lower bound, with its diagonal contribution retained exactly. -/
theorem local_floor [DecidableEq V] (A : Finset V) (B : Finset Q)
    (K : V → Q → ℝ) (a : V) (ha : a ∈ A) (m θ : ℝ)
    (hdiag : box A B K ≤ m^2 * ∑ q ∈ B, (K a q)^2)
    (hdel : m^2 * box (A.erase a) B K ≤ (m^2-(2-θ)*m+1) * box A B K) :
    (2-θ)*m * box A B K ≤ 2*m^2 * localBox A B K a := by
  have hid : box (A.erase a) B K = box A B K - 2*localBox A B K a +
      ∑ q ∈ B, (K a q)^2 := by
    unfold box localBox
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_erase_eq_sub ha]
    ring
  rw [hid] at hdel
  linarith only [hdel, hdiag]

#print axioms matching_cost
#print axioms vertex_transfer
#print axioms local_mass
#print axioms local_floor

end ProximityGap.PaleyPencilVariance
