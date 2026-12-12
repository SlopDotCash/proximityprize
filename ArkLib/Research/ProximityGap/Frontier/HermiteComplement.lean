/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Complementary minors for Hermite trajectory rank

Order the ambient coordinates with the chosen rows first. Multiplying the
completed matrix by a stack of the coordinate projection and the equations
gives a block triangular matrix. This avoids any invertibility or rank
hypothesis on the completion.
-/

namespace ProximityGap.HermiteComplement

open Matrix

variable {R J I : Type*} [CommRing R] [Fintype J] [Fintype I]
  [DecidableEq J] [DecidableEq I]

/-- A block of equations killing the first columns makes the product triangular. -/
theorem det_stack (A : Matrix J (J ⊕ I) R) (B : Matrix I (J ⊕ I) R)
    (V : Matrix (J ⊕ I) J R) (W : Matrix (J ⊕ I) I R) (h : B * V = 0) :
    (A * V).det * (B * W).det = (fromCols V W).det * (fromRows A B).det := by
  rw [mul_comm (fromCols V W).det, ← det_mul, fromRows_mul_fromCols, h,
    det_fromBlocks_zero₂₁]

/-- The minor of the kernel columns on the first summand pairs with the
minor of the equations on the second summand, in the same coordinate order. -/
theorem det_complement (B : Matrix I (J ⊕ I) R) (V : Matrix (J ⊕ I) J R)
    (W : Matrix (J ⊕ I) I R) (h : B * V = 0) :
    V.toRows₁.det * (B * W).det = (fromCols V W).det * B.toCols₂.det := by
  let A : Matrix J (J ⊕ I) R := fromCols 1 0
  have hV : A * V = V.toRows₁ := by
    calc
      A * V = A * fromRows V.toRows₁ V.toRows₂ := by rw [fromRows_toRows]
      _ = V.toRows₁ := by
        rw [show A = fromCols 1 0 from rfl, fromCols_mul_fromRows, Matrix.one_mul,
          Matrix.zero_mul, add_zero]
  have hB : (fromRows A B).det = B.toCols₂.det := by
    calc
      _ = (fromRows A (fromCols B.toCols₁ B.toCols₂)).det := by rw [fromCols_toCols]
      _ = B.toCols₂.det := by
        rw [show A = fromCols 1 0 from rfl, fromRows_fromCols_eq_fromBlocks,
          det_fromBlocks_zero₁₂, det_one, one_mul]
  rw [← hV, det_stack A B V W h, hB]

#print axioms det_stack
#print axioms det_complement

end ProximityGap.HermiteComplement
