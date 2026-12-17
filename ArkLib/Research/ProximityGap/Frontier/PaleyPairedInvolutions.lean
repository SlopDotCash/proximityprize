/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Involutions from paired Paley products

A point (s,t) of the pair plane gives the equation C t = A s + B.
The trace-zero matrix has rows (A,B), (C,-A), including vertical lines.
-/

namespace ProximityGap.PaleyPairedInvolutions

section Identities

variable {R : Type*} [CommRing R]

/-- The line through both pair points, and its negative determinant. -/
theorem pair_line (a b c d : R) :
    let C := c+d-a-b
    let A := c*d-a*b
    let B := C*a*b-A*(a+b)
    C*a*b = A*(a+b)+B ∧ C*c*d = A*(c+d)+B ∧
      A^2+B*C = (c-a)*(d-a)*(c-b)*(d-b) := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- A pair point on the line is a pair of exchanged projective inputs.
The first homogeneous coordinate is the second times the output. -/
theorem exchange (A B C x y : R) (h : C*x*y = A*(x+y)+B) :
    A*x+B = y*(C*x-A) ∧ A*y+B = x*(C*y-A) := by
  have hb : B = C*x*y-A*(x+y) := by rw [h]; ring
  rw [hb]
  constructor <;> ring

/-- Applying the trace-zero matrix twice multiplies by its negative determinant. -/
theorem twice (A B C x y : R) :
    A*(A*x+B*y)+B*(C*x-A*y) = (A^2+B*C)*x ∧
    C*(A*x+B*y)-A*(C*x-A*y) = (A^2+B*C)*y := by
  constructor <;> ring

/-- The determinant kernel in pair coordinates. -/
theorem pair_kernel (A B C x y : R) :
    x*(C*y-A)-(A*y+B) = C*x*y-A*(x+y)-B := by
  ring

end Identities

/-- Convert a cubic occupancy budget into an estimate for any exceptional
set of lines. T is a free real cutoff. Each line has at most k² draws. -/
theorem exceptional {ι : Type*} (S : Finset ι) (k draws : ι → ℝ) (T : ℝ)
    (ht : 0 ≤ T) (hk : ∀ i ∈ S, 0 ≤ k i)
    (hd : ∀ i ∈ S, draws i ≤ k i ^ 2) :
    T * ∑ i ∈ S, draws i ≤ (S.card : ℝ)*T^3 + ∑ i ∈ S, k i ^ 3 := by
  calc
    _ ≤ ∑ i ∈ S, (T^3 + k i ^ 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      apply (mul_le_mul_of_nonneg_left (hd i hi) ht).trans
      have h := hk i hi
      rcases le_total (k i) T with hle | hle
      · have hsq : k i ^ 2 ≤ T^2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ T+k i by linarith)]
        linarith only [mul_le_mul_of_nonneg_left hsq ht, mul_nonneg h (sq_nonneg (k i))]
      · linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg (k i)),
          mul_nonneg ht (sq_nonneg T)]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

#print axioms pair_line
#print axioms exchange
#print axioms twice
#print axioms pair_kernel
#print axioms exceptional

end ProximityGap.PaleyPairedInvolutions
