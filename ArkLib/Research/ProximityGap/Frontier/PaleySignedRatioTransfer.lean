/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed cross-ratio transfer

The multiplicatively translated Legendre kernel factors through two
quadratic-character transforms and a diagonal contraction. This gives a
bound for its signed pairing with any sum of separable test functions.
-/

namespace ProximityGap.PaleySignedRatioTransfer

open Finset

variable {F : Type*} [Field F] [Fintype F] (χ : F → ℝ)

noncomputable def trace (u : F) : ℝ := ∑ z, χ (z * (z - 1) * (z - u))

noncomputable def kernel (u v : F) : ℝ := ∑ z, χ z * χ (z - u) * χ (z - v)

/-- Dilation computes the exact sign, including when u is a singular parameter. -/
theorem kernel_dilate (hm : ∀ x y : F, χ (x * y) = χ x * χ y)
    (hs : ∀ x : F, x ≠ 0 → χ (x ^ 2) = 1) (u v : F) (hv : v ≠ 0) :
    kernel χ u v = χ v * trace χ (u / v) := by
  unfold kernel trace
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ v hv) _ _ fun z => ?_
  change χ v * χ (z * (z - 1) * (z - u / v)) =
    χ (v * z) * χ (v * z - u) * χ (v * z - v)
  have h : v * z * (v * z - u) * (v * z - v) =
      v ^ 2 * (v * (z * (z - 1) * (z - u / v))) := by
    field_simp
  rw [← hm, ← hm, ← hm, h, hm (v ^ 2), hs v hv, one_mul]

variable [DecidableEq F] (p : ℝ)
  (hg : ∀ u v : F, (∑ z, χ (z - u) * χ (z - v)) =
    (if u = v then p else 0) - 1)

noncomputable def transform (a : F → ℝ) (z : F) : ℝ :=
  ∑ u, a u * χ (z - u)

include hg in
theorem transform_sq (a : F → ℝ) :
    ∑ z, (transform χ a z) ^ 2 = p * (∑ u, a u ^ 2) - (∑ u, a u) ^ 2 := by
  have ht (u v : F) : (∑ z, a u * χ (z - u) * (a v * χ (z - v))) =
      (if u = v then p * a u ^ 2 else 0) - a u * a v := by
    calc
      _ = a u * a v * ∑ z, χ (z - u) * χ (z - v) := by
        rw [mul_sum]
        exact sum_congr rfl fun z _ => by ring
      _ = _ := by
        rw [hg]
        split
        · subst v
          ring
        · ring
  unfold transform
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ u, ∑ v, ((if u = v then p * a u ^ 2 else 0) - a u * a v) := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun v _ => ht u v
    _ = _ := by simp [sum_sub_distrib, mul_sum, sq]

omit [DecidableEq F] in
theorem pairing (a b : F → ℝ) :
    (∑ u, ∑ v, a u * b v * kernel χ u v) =
      ∑ z, (χ z * transform χ a z) * transform χ b z := by
  unfold kernel transform
  simp_rw [mul_sum]
  calc
    _ = ∑ v, ∑ z, ∑ u, a u * b v * (χ z * χ (z - u) * χ (z - v)) := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => sum_congr rfl fun v _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun u _ => by ring

variable (hc : ∀ z, (χ z) ^ 2 ≤ 1)

include hg hc in
theorem separated (a b : F → ℝ) :
    (∑ u, ∑ v, a u * b v * kernel χ u v) ^ 2 ≤
      p ^ 2 * ((∑ u, a u ^ 2) * (∑ v, b v ^ 2)) := by
  rw [pairing]
  have ha : (∑ z, (χ z * transform χ a z) ^ 2) ≤ p * ∑ u, a u ^ 2 := by
    calc
      _ ≤ ∑ z, (transform χ a z) ^ 2 := by
        refine sum_le_sum fun z _ => ?_
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (hc z)
      _ ≤ _ := by rw [transform_sq χ p hg]; exact sub_le_self _ (sq_nonneg _)
  have hb : (∑ z, (transform χ b z) ^ 2) ≤ p * ∑ v, b v ^ 2 := by
    rw [transform_sq χ p hg]
    exact sub_le_self _ (sq_nonneg _)
  calc
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq univ (fun z => χ z * transform χ a z) (transform χ b)
    _ ≤ (p * ∑ u, a u ^ 2) * (p * ∑ v, b v ^ 2) :=
      mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha)
    _ = _ := by ring

include hg hc in
theorem rank_sum {ι : Type*} (I : Finset ι) (a b : ι → F → ℝ) (M : F → F → ℝ)
    (hd : ∀ u v, M u v = ∑ i ∈ I, a i u * b i v) :
    (∑ u, ∑ v, M u v * kernel χ u v) ^ 2 ≤
      I.card * (p ^ 2 * ∑ i ∈ I, (∑ u, a i u ^ 2) * (∑ v, b i v ^ 2)) := by
  have h : (∑ u, ∑ v, M u v * kernel χ u v) =
      ∑ i ∈ I, ∑ u, ∑ v, a i u * b i v * kernel χ u v := by
    simp_rw [hd, sum_mul]
    rw [sum_comm (s := I)]
    exact sum_congr rfl fun u _ => sum_comm
  rw [h]
  refine (sq_sum_le_card_mul_sum_sq (s := I)
    (f := fun i => ∑ u, ∑ v, a i u * b i v * kernel χ u v)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun i _ => separated χ p hg hc (a i) (b i)

#print axioms kernel_dilate
#print axioms transform_sq
#print axioms rank_sum

end ProximityGap.PaleySignedRatioTransfer
