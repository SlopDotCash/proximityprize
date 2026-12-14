/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Allocating ramification across coordinate projections

These are the finite inequalities in the parity-cover argument. At one
divisor the total contact vanishes or is at least two. The Jacobian loss
is at most one in each projection. Averaging the projections costs half
the total contact, leaving a surplus at every coordinate. For at most
2r coordinates a margin of 1/(4r-2) and 4r+2 branch points suffice.
The construction of the projections and the geometry are separate.
-/

set_option autoImplicit false
namespace ProximityGap.PaleyBranchAverage
open Finset

variable {B I : Type*} [Fintype B] [Fintype I]

/-- The inclusion probabilities of the coordinates. The application uses
masks taking the values zero and one. -/
noncomputable def marginal (w : B → ℝ) (mask : B → I → ℝ) (i : I) : ℝ :=
  ∑ b, w b * mask b i

/-- A divisorwise bound for the mean of the Jacobian orders. -/
theorem ramification (w : B → ℝ) (mask : B → I → ℝ) (e : I → ℝ) (R : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) (mass : ∑ b, w b = 1)
    (he : ∀ i, 0 ≤ e i)
    (parity : (∑ i, e i) = 0 ∨ 2 ≤ ∑ i, e i)
    (nonneg : ∀ b, 0 ≤ R b)
    (jacobian : ∀ b, (∑ i, mask b i * e i) - 1 ≤ R b) :
    ∑ i, (marginal w mask i - 1/2) * e i ≤ ∑ b, w b * R b := by
  have bound (b : B) : (∑ i, mask b i * e i) - 1/2 * ∑ i, e i ≤ R b := by
    rcases parity with h | h
    · have zero : ∀ i, e i = 0 := fun i =>
        le_antisymm ((single_le_sum (f := e) (fun j _ => he j) (mem_univ i)).trans h.le) (he i)
      simpa [zero] using nonneg b
    · linarith only [h, jacobian b]
  have h := sum_le_sum (s := (univ : Finset B)) fun b _ =>
    mul_le_mul_of_nonneg_left (bound b) (hw b)
  calc
    _ = ∑ b, w b * ((∑ i, mask b i * e i) - 1/2 * ∑ i, e i) := by
      simp only [marginal, sub_mul, sum_sub_distrib, mul_sub, sum_mul]
      rw [sum_comm, ← sum_mul, mass, one_mul, mul_sum]
      simp only [mul_sum, mul_assoc]
    _ ≤ _ := h

/-- The optimal uniform lower bound used here for ranks on strict
majorities of at most 2r coordinates. -/
theorem rank_margin {r s k : ℕ} (hr : 1 ≤ r) (hs : s ≤ 2*r) (hk : s < 2*k) :
    r*s ≤ (2*r-1)*k := by
  have b : (2*r - 1)*k + k = (2*r)*k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rcases le_or_gt k r with h | h
  · nlinarith [Nat.mul_le_mul_left r (show s + 1 ≤ 2*k from hk)]
  · have t := Nat.mul_le_mul_right (2*r-1) (show r+1 ≤ k from h)
    have a := Nat.mul_le_mul_left r hs
    have u : (2*r - 1)*(r+1) + (r+1) = 2*r*(r+1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    nlinarith

theorem surplus {r x : ℝ} (hr : 1 ≤ r) (hx : r ≤ (2*r-1)*x) :
    1 ≤ (2*r-1) * ((4*r+2)*(x-1/2) - 2*x) := by
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 4*r by linarith)]

#print axioms ramification
#print axioms rank_margin
#print axioms surplus

end ProximityGap.PaleyBranchAverage
