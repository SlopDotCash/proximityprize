/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Detecting a short rational branch with a larger determinant

A change of basis over a local ring turns independent relations in the
residue field into columns in the maximal ideal. Count the resulting
multiplicities on a parameter plane, including repeated factors.
-/

set_option autoImplicit false
namespace ProximityGap.McaRationalMultiplicity

open Finset Matrix

/-- Independent residue relations give one ideal factor apiece.
The lifted basis need only have unit determinant. -/
theorem determinant {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
    (I : Ideal R) (M T : Matrix J J R) (S : Finset J)
    (hT : IsUnit T.det) (relations : ∀ j ∈ S, ∀ i, (M * T) i j ∈ I) :
    M.det ∈ I ^ S.card := by
  have hm : (M * T).det ∈ I ^ S.card := by
    rw [det_apply']
    apply Ideal.sum_mem
    intro σ _
    apply Ideal.mul_mem_left
    rw [← prod_sdiff (subset_univ S)]
    apply Ideal.mul_mem_left
    have hh := Ideal.prod_mem_prod (I := fun _ : J => I) (s := S)
      (x := fun j => (M * T) (σ j) j) (fun j hj => relations j hj (σ j))
    rwa [prod_const] at hh
  rw [det_mul] at hm
  obtain ⟨u, hu⟩ := hT
  rw [← hu] at hm
  simpa [mul_assoc] using (I ^ S.card).mul_mem_right (↑(u⁻¹) : R) hm

/-- Repeating a factor more than the detection order cannot help to
meet the order threshold at a point. -/
theorem clip {I : Type*} [Fintype I] (b t : I → ℕ) (m : ℕ)
    (hm : m ≤ ∑ i, b i * t i) :
    m ≤ ∑ i, min m (b i) * t i := by
  by_cases h : ∃ i, m ≤ b i ∧ 0 < t i
  · obtain ⟨i, hi, ht⟩ := h
    have a := single_le_sum (f := fun j => min m (b j) * t j)
      (fun j _ => Nat.zero_le _) (mem_univ i)
    rw [min_eq_left hi] at a
    exact (Nat.le_mul_of_pos_right m ht).trans a
  apply hm.trans
  apply sum_le_sum
  intro i _
  by_cases ht : 0 < t i
  · rw [min_eq_right (le_of_not_ge (fun hb => h ⟨i, hb, ht⟩))]
  · simp [Nat.eq_zero_of_not_pos ht]

/-- Diagonal terms use the single-factor estimate and the polar.
Off-diagonal terms only require the ordinary intersection bound. -/
theorem plane {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    (m n c : ℕ) (d : I → ℕ) (v : I → P → ℕ)
    (cover : ∀ p, m ≤ ∑ i, v i p)
    (pairs : ∀ i j, (∑ p, v i p * v j p) ≤
      c * d i * d j + if i = j then n * m * d i else 0) :
    Fintype.card P * m ^ 2 ≤ c * (∑ i, d i) ^ 2 + n * m * (∑ i, d i) := by
  calc
    Fintype.card P * m ^ 2 = ∑ _ : P, m ^ 2 := by simp
    _ ≤ ∑ p, (∑ i, v i p) ^ 2 :=
      sum_le_sum fun p _ => Nat.pow_le_pow_left (cover p) _
    _ = ∑ i, ∑ j, ∑ p, v i p * v j p := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ i, ∑ j, (c * d i * d j + if i = j then n * m * d i else 0) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => pairs i j
    _ = _ := by
      simp [sum_add_distrib, ← mul_sum, ← sum_mul, sq, mul_assoc]

/-- Eliminating the common multiplicity yields a bound quadratic in
the degree divided by the detection order. -/
theorem divide {a m D L c n : ℕ} (pos : 0 < m)
    (cost : a * m ^ 2 ≤ c * D ^ 2 + n * m * D) (deg : D ≤ L * m) :
    a ≤ c * L ^ 2 + n * L := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 2)
  calc
    a * m ^ 2 ≤ c * D ^ 2 + n * m * D := cost
    _ ≤ c * (L * m) ^ 2 + n * m * (L * m) := by gcongr
    _ = _ := by ring

end ProximityGap.McaRationalMultiplicity

#print axioms ProximityGap.McaRationalMultiplicity.determinant
#print axioms ProximityGap.McaRationalMultiplicity.clip
#print axioms ProximityGap.McaRationalMultiplicity.plane
#print axioms ProximityGap.McaRationalMultiplicity.divide
