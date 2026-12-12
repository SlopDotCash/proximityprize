/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith

/-! # Weighted hits and the smaller graph determinant

Integer consequences of two evaluation minors. The initial minor forces a
graph. A second one uses the graph degree minus one. This file proves the
counting implications, taking the rank and order estimates as inputs.
-/

set_option autoImplicit false

namespace ProximityGap.McaSignedHits

/-- A signed advantage forces total weight at least the scaled dimension. -/
theorem weight {Q D a : ℕ} (ha : a ≤ Q) (hs : Q + D + 1 ≤ 2 * a) :
    D + 1 ≤ Q := by omega

/-- A full first minor would have degree at most hD after scaling. -/
theorem first_minor {Q D h hits : ℕ}
    (size : Q < D + 2 * h + 1)
    (signed : (2 * h + 1) * (Q + D + 1) ≤ 2 * hits)
    (orders : hits ≤ h * D + (h + 1) * Q) : False := by
  nlinarith

/-- On a nonlinear graph let b = j-1. Each full (2b+1)-row minor bounds
the misses from below. Averaging and the signed hypothesis force at least
b weighted misses per row on average. -/
theorem nonlinear {Q D R N b v L : ℕ} (hb : 0 < b)
    (degree : 2 * (v + (b + 1)) + D ≤ Q + 1)
    (signed : 2 * L + N * (D + 1) ≤ N * R)
    (orders : N * b * R ≤ N * b * D + (2 * b + 1) * L)
    (loss : L ≤ b * R) : N + v ≤ Q := by
  have avg : N * b ≤ L := by
    nlinarith only [Nat.mul_le_mul_left b signed, orders]
  have nr : N ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ hb
    exact (avg.trans loss).trans_eq (Nat.mul_comm _ _)
  have h : N * R ≤ N * D + (2 * b + 1) * R := by
    apply Nat.le_of_mul_le_mul_right _ hb
    nlinarith only [orders, Nat.mul_le_mul_left (2 * b + 1) loss]
  have bound : N ≤ D + 2 * b + 1 := by
    by_contra! hN
    have lt : (D + 2 * b + 1) * R < N * R :=
      Nat.mul_lt_mul_of_pos_right hN (by omega)
    nlinarith only [h, lt, Nat.mul_le_mul_right D nr]
  omega

/-- On a line with at least one outsider the intersection bound for that
outsider forces a deficit in the identity sites. No nonjointness is used. -/
theorem line_outsider {Q D R N v : ℕ}
    (degree : 2 * v + D + 1 ≤ Q)
    (out : 2 * R + 1 ≤ Q + D)
    (signed : N * (Q + D + 1) + 2 * R ≤ 2 * (N * R + Q)) :
    N + v + D ≤ Q := by
  cases N with
  | zero => omega
  | succ m =>
    have aux : 2 * (m + 1) + D ≤ Q + 1 := by
      nlinarith only [signed, Nat.mul_le_mul_left m out]
    omega

#print axioms first_minor
#print axioms nonlinear
#print axioms line_outsider
end ProximityGap.McaSignedHits
