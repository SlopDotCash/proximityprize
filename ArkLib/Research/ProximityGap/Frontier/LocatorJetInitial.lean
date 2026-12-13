/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LocatorJetBlocks
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Initial determinant of the derivative table

The scaled derivatives of an echelon basis have a leading matrix of
falling factorials in the pivot orders. These are monic polynomials of
successive degrees inside each block.
-/
set_option autoImplicit false
noncomputable section

namespace ProximityGap.LocatorJetInitial
open Finset Matrix Polynomial LocatorJetBlocks
variable {ι β K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] [Field K]

def falling (K : Type*) [Field K] (block : ι → β) (o h : ι → ℕ) : Matrix ι ι K :=
  Matrix.of fun i j => if block i = block j then ((h j).descFactorial (o i) : K) else 0

theorem falling_det [CharZero K] {block : ι → β} {o h : ι → ℕ} (ho : Enumeration block o)
    (hh : Separated block h) : (falling K block o h).det ≠ 0 := by
  classical
  let M := falling K block o h
  have li : LinearIndependent K M.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    let S := univ.filter (fun j => block j = block i)
    let f := fun j => C (a j) * descPochhammer K (o j)
    let p := ∑ j ∈ S, f j
    have ho' : ∀ j ∈ S, o j < S.card := by
      intro j hj
      have hlt := before_lt_size block o j
      rw [← ho.full j] at hlt
      simpa only [size, S, (mem_filter.mp hj).2] using hlt
    have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hdeg : p.natDegree < S.card := by
      have hb : p.natDegree ≤ S.card - 1 := by
        apply natDegree_sum_le_of_forall_le
        intro j hj
        have lt := ho' j hj
        exact (natDegree_mul_le).trans (by rw [natDegree_C, descPochhammer_natDegree]; omega)
      have := ho' i hi
      omega
    have hz : ∀ j ∈ S, p.eval (h j : K) = 0 := by
      intro j hj
      have hv := congrFun ha j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row, M,
        falling, Matrix.of_apply, (mem_filter.mp hj).2, mul_ite, mul_zero] at hv
      rw [show p = ∑ b ∈ S, f b from rfl, eval_finsetSum]
      simpa only [f, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, S, sum_filter] using hv
    have zero : p = 0 := by
      by_contra hp
      let w := fun j => (h j : K)
      have inj : Set.InjOn w S := by
        intro x hx y hy hxy
        exact hh x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
          (Nat.cast_injective (R := K) hxy)
      have low : (S.image w).card ≤ p.natDegree := by
        apply card_le_degree_of_subset_roots
        intro x hx
        change x ∈ S.image w at hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        exact (mem_roots hp).mpr (hz j hj)
      rw [card_image_of_injOn inj] at low
      omega
    by_contra hai
    let T := S.filter fun j => a j ≠ 0
    obtain ⟨j,hj,hmax⟩ := exists_max_image T o ⟨i,mem_filter.mpr ⟨hi,hai⟩⟩
    have hjS := (mem_filter.mp hj).1
    have hcoeff : p.coeff (o j) = a j := by
      rw [show p = ∑ b ∈ S, f b from rfl, finsetSum_coeff, sum_eq_single_of_mem j hjS]
      · have hlead := (monic_descPochhammer K (o j)).coeff_natDegree
        rw [descPochhammer_natDegree] at hlead
        rw [show f j = _ from rfl, coeff_C_mul, hlead, mul_one]
      · intro b hb hbj
        by_cases hn : a b = 0
        · simp [f, hn]
        have le := hmax b (mem_filter.mpr ⟨hb,hn⟩)
        have lt : o b < o j := lt_of_le_of_ne le fun eq => hbj
          (ho.sep b j ((mem_filter.mp hb).2.trans (mem_filter.mp hjS).2.symm) eq)
        rw [show f b = _ from rfl, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
          (by rw [descPochhammer_natDegree]; exact lt), mul_zero]
    exact (mem_filter.mp hj).2 (hcoeff.symm.trans (by rw [zero, coeff_zero]))
  have hu := Matrix.linearIndependent_row_iff_isUnit.mp li
  exact ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero

/-- A derivative row multiplied by a power of X preserves coefficient positions. -/
theorem scaled_derivative (p : K[X]) (s n : ℕ) :
    (X ^ s * derivative^[s] p).coeff n = (n.descFactorial s : K) * p.coeff n := by
  by_cases hn : s ≤ n
  · rw [coeff_X_pow_mul', ite_eq_left hn, coeff_iterate_derivative, Nat.sub_add_cancel hn,
      nsmul_eq_mul]
  · rw [coeff_X_pow_mul', ite_eq_right hn,
      Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hn), Nat.cast_zero, zero_mul]

/-- Scaling the rows by their derivative orders exposes the determinant
of the initial coefficients. This proves nonvanishing in the required
range without relying on generic choices of the basis coefficients. -/
theorem initial_det [CharZero K] {block : ι → β} {o h : ι → ℕ} (ho : Enumeration block o)
    (hh : Separated block h) (p : ι → K[X])
    (van : ∀ j, X ^ h j ∣ p j) (start : ∀ j, (p j).coeff (h j) ≠ 0) :
    ∃ v ≤ ∑ j, h j,
      (derivatives block o (fun j s => derivative^[s] (p j))).det.coeff v ≠ 0 := by
  classical
  let M := derivatives block o (fun j s => derivative^[s] (p j))
  let Z : Matrix ι ι K[X] := Matrix.of fun i j => X ^ o i * M i j
  have hscale (i j n) :
      (Z i j).coeff n = if block i = block j then
        (n.descFactorial (o i) : K) * (p j).coeff n else 0 := by
    by_cases eq : block i = block j
    · simp only [Z, Matrix.of_apply, M, derivatives, eq, ite_true, scaled_derivative]
    · simp [Z, M, derivatives, eq]
  have hd (i j) : X ^ h j ∣ Z i j := by
    rw [X_pow_dvd_iff]
    intro n hn
    rw [hscale, X_pow_dvd_iff.mp (van j) n hn]
    simp
  choose u hu using hd
  let A : Matrix ι ι K[X] := Matrix.of u
  have hc : A.map constantCoeff =
      Matrix.of (fun i j => (p j).coeff (h j) * falling K block o h i j) := by
    ext i j : 1
    have hv := hscale i j (h j)
    rw [hu] at hv
    have ht : (X ^ h j * u i j).coeff (h j) = (u i j).coeff 0 := by
      simpa using coeff_X_pow_mul (u i j) (h j) 0
    rw [ht] at hv
    change constantCoeff (u i j) = _
    rw [constantCoeff_apply, hv]
    by_cases hij : block i = block j <;> simp [falling, hij, mul_comm]
  have nz : A.det.coeff 0 ≠ 0 := by
    rw [← constantCoeff_apply, RingHom.map_det]
    change (A.map constantCoeff).det ≠ 0
    rw [hc, det_mul_row]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => start j) (falling_det ho hh)
  have eq : X ^ (∑ i, o i) * M.det = X ^ (∑ j, h j) * A.det := by
    have he : Z = Matrix.of (fun i j => X ^ h j * A i j) := by
      ext i j : 1
      exact hu i j
    calc
      _ = Z.det := by rw [show Z = _ from rfl, det_mul_column, prod_pow_eq_pow_sum]
      _ = _ := by rw [he, det_mul_row, prod_pow_eq_pow_sum]
  have le := min_order ho hh
  refine ⟨(∑ j, h j) - ∑ i, o i, Nat.sub_le _ _, ?_⟩
  change M.det.coeff _ ≠ 0
  rw [← coeff_X_pow_mul M.det (∑ i, o i), Nat.sub_add_cancel le, eq]
  rw [coeff_X_pow_mul']
  simpa using nz

#print axioms initial_det
#print axioms falling_det
#print axioms scaled_derivative
end ProximityGap.LocatorJetInitial
