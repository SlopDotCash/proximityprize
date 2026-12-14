/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Shared Fourier energy across dyadic conductors

The input is the simultaneous determinant estimate in dyadic-joint-norm.md.
The comparison below allows any subset of the lower conductors to vanish
identically. The number theoretic derivation of the input is written.
-/

set_option autoImplicit false
namespace ProximityGap.DyadicJointNorm
open Finset

/-- A missing Fourier dimension costs two bits in the squared norm.
Concentrating all the energy on the remaining dimensions refunds at most 3/2. -/
theorem energy {m u z h c : ℕ} (hm : 0 < m)
    (bound : (2 : ℝ) ^ (2*c*z + 2*u) ≤
      ((2 : ℝ)^h * (((m : ℝ) + u) / m)) ^ m) :
    4*c*z + u ≤ 2*h*m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have h₂ : 2 / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : (0 : ℝ) ≤ u := by positivity
  have hlog := Real.log_le_log (by positivity) bound
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hlog
  push_cast at hlog
  have ht : (m : ℝ) * Real.log (((m : ℝ) + u) / m) ≤ u := by
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((m : ℝ) + u) / m by positivity)
    refine (mul_le_mul_of_nonneg_left ht hp.le).trans ?_
    field_simp
    linarith
  have h : 4*(c : ℝ)*z + u ≤ 2*h*m := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < Real.log 2 by linarith)).mp
    linarith only [hlog, ht, mul_le_mul_of_nonneg_right h₂.le hu]
  exact_mod_cast h

/-- The conductor 1 contributes once. The other widths are 1, 2, 4, ... -/
def width (i : ℕ) : ℕ := 2^(i-1)

/-- Maximum possible number of tests in one conductor in a window of length t. -/
def cap (n t i : ℕ) : ℕ := (t * width i + n - 1) / n

/-- The worst loss from conductors that vanish over the rationals.
The primitive conductor is active and excluded from this sum. -/
def loss (n t h c k : ℕ) : ℕ :=
  ∑ i ∈ range k, (4*c*cap n t i - (2*h+1)*width i)

/-- All missing conductors are charged simultaneously, with no case enumeration. -/
theorem window {n t h c k m u z : ℕ} (missing : Finset ℕ)
    (sub : missing ⊆ range k) (dims : n = m + u)
    (rows : u = ∑ i ∈ missing, width i)
    (tests : t ≤ z + ∑ i ∈ missing, cap n t i)
    (budget : 4*c*z + u ≤ 2*h*m) :
    4*c*t ≤ 2*h*n + loss n t h c k := by
  have hs : 4*c*(∑ i ∈ missing, cap n t i) ≤
      (2*h+1)*u + loss n t h c k := by
    rw [rows, mul_sum, mul_sum]
    have hs := sum_le_sum_of_subset_of_nonneg (f := fun i =>
      4*c*cap n t i - (2*h+1)*width i) sub (by intros; exact Nat.zero_le _)
    refine le_trans ?_ (Nat.add_le_add_left hs _)
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by omega
  have h₀ := Nat.mul_le_mul_left (4*c) tests
  rw [Nat.mul_add] at h₀
  rw [show 2*h*n = 2*h*m + 2*h*u by rw [dims, Nat.mul_add]]
  rw [Nat.add_mul, Nat.one_mul] at hs
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- First prime, both the original and the period-halved cases. -/
theorem production :
    2*29*2^30 + loss (2^30) 98539602 29 158 30 < 4*158*98539602 ∧
    2*28*2^29 + loss (2^29) 47570846 28 158 29 < 4*158*47570846 ∧
    2*28*2^30 + loss (2^30) 95141686 28 158 30 < 4*158*95141686 := by
  unfold loss
  simp only [sum_range_succ, sum_range_zero]
  decide +kernel

#print axioms energy
#print axioms window
#print axioms production

end ProximityGap.DyadicJointNorm
