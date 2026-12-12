/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Ideal.Operations

/-!
# Multiplicity of shifted Hankel determinants

A normalized denominator of degree at most h gives a column recurrence
modulo an ideal. Applying it simultaneously leaves at least r - h columns
in the ideal, even if the degree drops on specialization.
-/

namespace ProximityGap.HankelMultiplicity

open Finset Matrix

variable {R : Type*} [CommRing R] {r h : ℕ}

/-- Every designated column contributes one factor of the ideal. -/
theorem columns (I : Ideal R) (A : Matrix (Fin r) (Fin r) R) (s : Finset (Fin r))
    (ha : ∀ i j, j ∈ s → A i j ∈ I) :
    A.det ∈ I ^ s.card := by
  rw [Matrix.det_apply']
  apply Submodule.sum_mem
  intro σ _
  apply Ideal.mul_mem_left
  rw [← Finset.prod_mul_prod_compl s (fun j => A (σ j) j), mul_comm]
  apply Ideal.mul_mem_left
  have hp := Ideal.prod_mem_prod (I := fun _ => I) (s := s)
    (x := fun j => A (σ j) j) (fun j hj => ha _ _ hj)
  simpa only [prod_const] using hp

/-- The convolution by a denominator with constant term one is unitriangular. -/
def convolution (d : ℕ → R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => if i.val ≤ j.val then d (j.val - i.val) else 0

theorem det_convolution (d : ℕ → R) (hd : d 0 = 1) :
    (convolution (r := r) d).det = 1 := by
  have hu : (convolution (r := r) d).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    simp [convolution, not_le.mpr hji]
  rw [Matrix.det_of_isUpperTriangular hu]
  simp [convolution, hd]

/-- A shifted Hankel matrix, indexed from zero. -/
def hankel (a : ℕ → R) (shift : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => a (shift + i.val + j.val)

theorem entry (a d : ℕ → R) (shift : ℕ) (i j : Fin r) :
    (hankel (r := r) a shift * convolution (r := r) d) i j =
      ∑ t ∈ range (j.val + 1), d t * a (shift + i.val + j.val - t) := by
  rw [Matrix.mul_apply]
  let f (t : ℕ) := a (shift + i.val + t) * (if t ≤ j.val then d (j.val - t) else 0)
  change (∑ x : Fin r, f x.val) = _
  rw [Fin.sum_univ_eq_sum_range f, ← sum_subset
    (range_mono (show j.val + 1 ≤ r from j.isLt))
    (show ∀ t ∈ range r, t ∉ range (j.val + 1) → f t = 0 from by
      intro t _ ht
      have hlt : j.val < t := by simp only [mem_range] at ht; omega
      simp [f, not_le.mpr hlt])]
  rw [← sum_range_reflect f]
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_range] at ht
  have h1 : j.val + 1 - 1 - t ≤ j.val := by omega
  have h2 : j.val - (j.val + 1 - 1 - t) = t := by omega
  have h3 : shift + i.val + (j.val + 1 - 1 - t) = shift + i.val + j.val - t := by omega
  unfold f
  rw [if_pos h1, h2, h3, mul_comm]

/-- A padded Taylor recurrence modulo I forces order at least r − h.
Only the finite range of indices appearing in the matrix is required. -/
theorem shifted (I : Ideal R) (a d : ℕ → R) (shift : ℕ)
    (hr : h < r) (hd : d 0 = 1) (hdeg : ∀ t, h < t → d t = 0)
    (hrec : ∀ m, shift + h ≤ m → m < shift + 2 * r - 1 →
      (∑ t ∈ range (h + 1), d t * a (m - t)) ∈ I) :
    (hankel (r := r) a shift).det ∈ I ^ (r - h) := by
  let s : Finset (Fin r) := Ici ⟨h, hr⟩
  have hc : s.card = r - h := Fin.card_Ici _
  rw [← hc, ← mul_one (hankel (r := r) a shift).det, ← det_convolution (r := r) d hd,
    ← Matrix.det_mul]
  apply columns
  intro i j hj
  have hj' : (⟨h, hr⟩ : Fin r) ≤ j := mem_Ici.mp hj
  change h ≤ j.val at hj'
  rw [entry, ← sum_subset (range_mono (Nat.succ_le_succ hj')) (by
    intro t _ ht
    have hlt : h < t := by simp only [mem_range] at ht; omega
    rw [hdeg t hlt, zero_mul])]
  exact hrec _ (by omega) (by omega)

#print axioms columns
#print axioms det_convolution
#print axioms entry
#print axioms shifted

end ProximityGap.HankelMultiplicity
