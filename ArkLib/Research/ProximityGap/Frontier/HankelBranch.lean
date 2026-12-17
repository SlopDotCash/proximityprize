/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A rank-one perturbation of a Hankel moment matrix

The Laurent coefficient matrix L of the arcsine moments obeys L w = 1,
where w counts the two signs of every positive frequency. This lemma
extracts the determinant polynomial from the Gram factorization over a
commutative ring, even when its specialization becomes singular.
See the written coefficient calculation in log-derivative-hankel.md.
-/

namespace ProximityGap.HankelBranch

open Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Determinant of a weighted Gram matrix after adding the same scalar to every entry.
The factorization and evaluation at frequency one are the only hypotheses. -/
theorem gram_shift (L B : Matrix ι ι R) (w : ι → R) (t : R)
    (gram : B = L * diagonal w * Lᵀ) (ev : L *ᵥ w = 1) :
    (B + Matrix.of (fun _ _ => t)).det = L.det ^ 2 * (∏ i, w i) * (1 + t * ∑ i, w i) := by
  have col : L * diagonal w * replicateCol Unit (1 : ι → R) = replicateCol Unit (1 : ι → R) := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simpa only [Matrix.diagonal_mul, replicateCol_apply, Pi.one_apply, mul_one, mulVec, dotProduct] using congrFun ev i
  have row : replicateRow Unit (fun i => t * w i) * Lᵀ = replicateRow Unit (fun _ => t) := by
    ext i j
    simp only [Matrix.mul_apply, replicateRow_apply, transpose_apply]
    calc
      _ = t * (L *ᵥ w) j := by
        unfold mulVec dotProduct
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = t := by rw [ev, Pi.one_apply, mul_one]
  have fac : B + Matrix.of (fun _ _ => t) =
      L * diagonal w * (1 + replicateCol Unit (1 : ι → R) *
        replicateRow Unit (fun i => t * w i)) * Lᵀ := by
    rw [gram, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, ← Matrix.mul_assoc, col,
      Matrix.mul_assoc (replicateCol Unit _), row]
    congr 1
    ext i j
    simp [Matrix.mul_apply]
  rw [fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_transpose, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_one,
    ← Finset.mul_sum]
  ring

/-- In the contact cut the square of the size pays for the determinant, while
the difference between the size and recurrence length pays for multiplicity. -/
theorem optimal_size (m L : ℕ) (hm : L ≤ m) : 4 * L * (m - L) ≤ m ^ 2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  nlinarith [sq_nonneg ((s : ℤ) - L)]

#print axioms gram_shift
#print axioms optimal_size

end ProximityGap.HankelBranch
