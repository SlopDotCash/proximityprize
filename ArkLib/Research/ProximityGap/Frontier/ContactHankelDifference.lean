/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Determinants under a constant perturbation

The coefficient of the rank-one term is a determinant of mixed
differences. For a Hankel matrix this replaces its moment sequence by
the second finite difference. This is the branch test in
`contact-observable.md`, before specializing to beta moments.
-/

set_option autoImplicit false

namespace ProximityGap.ContactHankelDifference

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

private def step : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i => Fin.cases (fun j => if 0 = j then 1 else 0)
    (fun a j => (if a.succ = j then 1 else 0) -
      (if a.castSucc = j then 1 else 0)) i

private theorem det_step : (step (R := R) (n := n)).det = 1 := by
  have ht : (step (R := R) (n := n)).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    cases i using Fin.cases with
    | zero => simp [step, ne_of_lt hij]
    | succ i =>
      have hl : i.castSucc < j :=
        lt_trans (show i.castSucc < i.succ from Fin.castSucc_lt_succ) hij
      simp [step, ne_of_lt hij, ne_of_lt hl]
  rw [det_of_isLowerTriangular _ ht]
  apply Finset.prod_eq_one
  intro i _
  cases i using Fin.cases with
  | zero => simp [step]
  | succ i => simp [step, ne_of_lt (show i.castSucc < i.succ from Fin.castSucc_lt_succ)]

private def transform (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
  step (n := n) (R := R) * A * (step (n := n) (R := R))ᵀ

private theorem det_transform (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (transform A).det = A.det := by
  simp [transform, det_mul, det_transpose, det_step]

private theorem row (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin n) (j : Fin (n + 1)) :
    (step (R := R) (n := n) * A) i.succ j = A i.succ j - A i.castSucc j := by
  simp [Matrix.mul_apply, step, sub_mul, Finset.sum_sub_distrib, ite_mul]

private theorem col (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 1)) (j : Fin n) :
    (A * (step (R := R) (n := n))ᵀ) i j.succ = A i j.succ - A i j.castSucc := by
  simp [Matrix.mul_apply, step, mul_sub, Finset.sum_sub_distrib, mul_ite]

private theorem corner (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (transform A) 0 0 = A 0 0 := by
  simp [transform, Matrix.mul_apply, step, mul_ite, ite_mul]

/-- Mixed first differences of consecutive rows and columns. -/
def differences (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (A i.succ j.succ - A i.castSucc j.succ) -
    (A i.succ j.castSucc - A i.castSucc j.castSucc)

/-- Adding t to every entry has exactly this affine effect on the determinant.
Works over any commutative ring, including a ring of polynomials. -/
theorem perturb (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (t : R) :
    (Matrix.of fun i j => A i j + t).det = A.det + t * (differences A).det := by
  let B := Matrix.of fun i j => A i j + t
  have rows (i : Fin n) (j : Fin (n + 1)) :
      transform B i.succ j = transform A i.succ j := by
    unfold transform
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [row, B, of_apply, add_sub_add_right_eq_sub]
  have cols (j : Fin n) : transform B 0 j.succ = transform A 0 j.succ := by
    simp only [transform, col]
    simp [Matrix.mul_apply, step, ite_mul, B]
  have minors (j : Fin (n + 1)) :
      (transform B).submatrix Fin.succ j.succAbove =
      (transform A).submatrix Fin.succ j.succAbove := by
    ext i k
    exact rows _ _
  have minor : (transform A).submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
      differences A := by
    ext i j
    simp [submatrix_apply, transform, col, row, differences]
  change B.det = _
  rw [← det_transform B, ← det_transform A, det_succ_row_zero, det_succ_row_zero (transform A),
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [minors, minor, cols, corner, Fin.val_zero, pow_zero, one_mul]
  have hb : B 0 0 = A 0 0 + t := rfl
  rw [hb]
  ring

#print axioms perturb

end ProximityGap.ContactHankelDifference
