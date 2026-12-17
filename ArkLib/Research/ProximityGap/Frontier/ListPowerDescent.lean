/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SplitFiberNewton
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Power descent for nearly split residuals of a decoding list

Two monic residuals with many common leading coefficients have identical
initial moments. A power map on the grid that agrees with a field map can
be removed from this comparison. The resulting identity involves only the
remaining roots and persists in *every* degree, beyond the original window.
-/

set_option autoImplicit false
namespace ProximityGap.ListPowerDescent
open Finset MvPolynomial Polynomial
open ProximityGap.SplitFiberNewton

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

/-- A list of roots with multiplicities, evaluated against the j-th monomial. -/
noncomputable def moment (x : I → K) (j : ℕ) := ∑ i, x i ^ j

theorem moment_sum (x : I → K) (y : J → K) (j : ℕ) :
    moment (Sum.elim x y) j = moment x j + moment y j := by
  simp [moment, Fintype.sum_sum_type]

/-- Newton interpolation only needs the positive integers through the size
of the list to be nonzero in the field. -/
theorem recover (x y : I → K)
    (units : ∀ d, 0 < d → d ≤ Fintype.card I → (d : K) ≠ 0)
    (given : ∀ j, 0 < j → j ≤ Fintype.card I → moment x j = moment y j) :
    ∀ j, moment x j = moment y j := by
  have symm : ∀ d, aeval x (esymm I K d) = aeval y (esymm I K d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases small : d ≤ Fintype.card I
      · by_cases hd : 0 < d
        · apply mul_left_cancel₀ (units d hd small)
          have step (v : I → K) := congrArg (MvPolynomial.aeval v) (mul_esymm_eq_sum I K d)
          simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] at step
          rw [step x, step y]
          congr 1
          apply sum_congr rfl
          intro a ha
          obtain ⟨h, lt⟩ := mem_filter.mp ha
          have e := mem_antidiagonal.mp h
          have hpow : aeval x (psum I K a.2) = aeval y (psum I K a.2) := by
            simpa [psum, moment] using given a.2 (by omega) (by omega)
          rw [ih a.1 lt, hpow]
        · simp [show d = 0 by omega]
      · have hempty : powersetCard d (univ : Finset I) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro s hs
          obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
          exact small (hcard ▸ card_le_univ s)
        simp [esymm, hempty]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : 0 < j
    · suffices aeval x (psum I K j) = aeval y (psum I K j) by simpa [psum, moment] using this
      rw [psum_eq_mul_esymm_sub_sum I K j hj]
      simp only [map_sub, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast]
      rw [symm j]
      congr 1
      apply sum_congr rfl
      intro a ha
      obtain ⟨h, lo, _⟩ := mem_filter.mp ha
      have e := mem_antidiagonal.mp h
      have hpow : aeval x (psum I K a.2) = aeval y (psum I K a.2) := by
        simpa [psum, moment] using ih a.2 (by omega)
      rw [symm a.1, hpow]
    · simp [moment, show j = 0 by omega]

/-- The grid contributions cancel when the field map acts by a power on
the grid. Only twice the number of remaining roots enters the Newton step. -/
theorem descent (u v : I → K) (x y : J → K) (σ : K →+* K) (b : ℕ)
    (hb : 0 < b) (hu : ∀ i, σ (u i) = u i ^ b) (hv : ∀ i, σ (v i) = v i ^ b)
    (units : ∀ d, 0 < d → d ≤ 2 * Fintype.card J → (d : K) ≠ 0)
    (initial : ∀ j, 0 < j → j ≤ b * (2 * Fintype.card J) →
      moment u j + moment x j = moment v j + moment y j) :
    ∀ j, σ (moment x j - moment y j) = moment x (b * j) - moment y (b * j) := by
  let l := Sum.elim (σ ∘ x) (fun i => y i ^ b)
  let r := Sum.elim (σ ∘ y) (fun i => x i ^ b)
  have form (j : ℕ) :
      moment l j = moment r j ↔
      σ (moment x j - moment y j) = moment x (b * j) - moment y (b * j) := by
    simp only [l, r, moment_sum]
    simp only [Function.comp_apply, moment, map_sub, map_sum, map_pow, pow_mul]
    constructor <;> intro h <;> linear_combination h
  have start : ∀ j, 0 < j → j ≤ Fintype.card (J ⊕ J) → moment l j = moment r j := by
    intro j hj hj'
    rw [Fintype.card_sum, ← two_mul] at hj'
    have limit := Nat.mul_le_mul_left b hj'
    have eq := congrArg σ (initial j hj (by nlinarith))
    have big := initial (b * j) (by positivity) limit
    apply (form j).mpr
    have mapped (w : I → K) (hw : ∀ i, σ (w i) = w i ^ b) :
        σ (moment w j) = moment w (b * j) := by
      simp only [moment, map_sum, map_pow, hw, pow_mul]
    rw [map_add, map_add, mapped u hu, mapped v hv] at eq
    rw [map_sub]
    linear_combination eq - big
  intro j
  exact (form j).mp (recover l r (by rw [Fintype.card_sum, ← two_mul]; exact units) start j)


/-- Once a power map returns all grid sites to their original positions,
the difference of the leftover moments returns too, even in degrees never
supplied by the two polynomials. -/
theorem return_moments (u v : I → K) (x y : J → K) (σ : K →+* K) (b e : ℕ)
    (hb : 0 < b) (hu : ∀ i, σ (u i) = u i ^ b) (hv : ∀ i, σ (v i) = v i ^ b)
    (fixu : ∀ i, u i ^ (b ^ e) = u i) (fixv : ∀ i, v i ^ (b ^ e) = v i)
    (units : ∀ d, 0 < d → d ≤ 2 * Fintype.card J → (d : K) ≠ 0)
    (degree : (vanisher (Sum.elim u x) - vanisher (Sum.elim v y)).natDegree +
      b * (2 * Fintype.card J) < Fintype.card I + Fintype.card J) :
    ∀ j, moment x (b ^ e * j) - moment y (b ^ e * j) = moment x j - moment y j := by
  have init : ∀ j, 0 < j → j ≤ b * (2 * Fintype.card J) →
      moment u j + moment x j = moment v j + moment y j := by
    intro j hj hlim
    rw [← moment_sum, ← moment_sum]
    apply moments_of_degree_sub _ _ (e := b * (2 * Fintype.card J) + 1) _ _ j hj (by omega)
    · rw [Fintype.card_sum]
      omega
    · rw [Fintype.card_sum]
      omega
  have step := descent u v x y σ b hb hu hv units init
  have grid (w : I → K) (hw : ∀ i, σ (w i) = w i ^ b) (j : ℕ) :
      σ (moment w j) = moment w (b * j) := by
    simp only [moment, map_sum, map_pow, hw, pow_mul]
  have again (j : ℕ) (hj : 0 < j) (hj' : j ≤ 2 * Fintype.card J) (a : ℕ) :
      moment x (b ^ a * j) - moment y (b ^ a * j) =
      moment v (b ^ a * j) - moment u (b ^ a * j) := by
    induction a with
    | zero =>
      rw [pow_zero, one_mul]
      linear_combination init j hj (by nlinarith)
    | succ a ih =>
      rw [pow_succ', mul_assoc, ← step, ih, map_sub, grid v hv, grid u hu]
  let l := Sum.elim (fun i => x i ^ (b ^ e)) y
  let r := Sum.elim (fun i => y i ^ (b ^ e)) x
  have form (j : ℕ) : moment l j = moment r j ↔
      moment x (b ^ e * j) - moment y (b ^ e * j) = moment x j - moment y j := by
    simp only [l, r, moment_sum]
    simp only [moment, pow_mul]
    constructor <;> intro h <;> linear_combination h
  have start : ∀ j, 0 < j → j ≤ Fintype.card (J ⊕ J) → moment l j = moment r j := by
    intro j hj hl
    rw [Fintype.card_sum, ← two_mul] at hl
    apply (form j).mpr
    rw [again j hj hl e]
    have base := again j hj hl 0
    rw [pow_zero, one_mul] at base
    rw [base]
    simp only [moment, pow_mul, fixu, fixv]
  intro j
  exact (form j).mp (recover l r (by rw [Fintype.card_sum, ← two_mul]; exact units) start j)

#print axioms moment_sum
#print axioms recover
#print axioms descent
#print axioms return_moments
end ProximityGap.ListPowerDescent
