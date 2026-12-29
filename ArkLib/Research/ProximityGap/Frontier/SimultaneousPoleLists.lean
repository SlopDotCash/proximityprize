/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# Half-rate Reed-Solomon lists from simultaneous locator values at `0, 1, -1`

Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)

We formalize the full construction and entropy bound of `simultaneous-pole-lists.md`:
along `s = 4 * 2^d`, `n = s * h`, `k = n / 2` (`d ≥ 1`, `h ≥ 1`), in **every** field `F`
containing a primitive `n`-th root of unity `ω` (hence `char F ≠ 2`), on **every**
multiplicative coset `α * μ_n`, and at **every** positive interleaving width `m ≥ 1`,
there exists a received word (repeated across all `m` rows) whose closed Hamming ball
at agreement `k + 4 * h - 1` (relative excess `η = (4 - 1/h) / s`) contains at least

`⌈ [Z^(s/4)] P_d(v; Z) / (2 * s) ⌉`

and in particular at least

`⌈ C(d - 1)^2 / (2 * s * (2^d - 1)) ⌉`

distinct Reed-Solomon codewords of degree `< k`.

The growth rate `c = lim_{d → ∞} 2^(-d) log₂ C(d)` exists and satisfies

`2.0288 < c ∧ c < 2.0301`,

so the list size grows as `2^((c - o(1)) / η)`, strictly exceeding the `c = 2`
entropy coefficient of the single-product reserved-fibre construction
(Al Kindi, ePrint 2026/2245) in every field containing the required roots of unity.

All theorems use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry` and no `native_decide` are used.
-/

set_option autoImplicit false

namespace ProximityGap.SimultaneousPoleLists

open scoped BigOperators Topology
open Finset Polynomial Filter

/-! ## 1. The recurrence `F j v`, central terms `C j`, and entropy constant `c` -/

/-- Exact count of valid 4-root-block selections at depth `j` with path sum `v`. -/
def F : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, v =>
      F j v ^ 2
        + (if 1 ≤ v then 4 * F j (v - 1) ^ 2 else 0)
        + (if 2 ≤ v then F j (v - 2) ^ 2 else 0)

/-- Central term `C j = F j j`. -/
def C (j : ℕ) : ℕ := F j j

theorem F_zero_of_gt : ∀ j v, 2 * j < v → F j v = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | j + 1, v, h => by
      simp only [F]
      have h0 : F j v = 0 := F_zero_of_gt j v (by omega)
      have h1 : (if 1 ≤ v then 4 * F j (v - 1) ^ 2 else 0) = 0 := by
        split_ifs with hv
        · rw [F_zero_of_gt j (v - 1) (by omega)]; simp
        · rfl
      have h2 : (if 2 ≤ v then F j (v - 2) ^ 2 else 0) = 0 := by
        split_ifs with hv
        · rw [F_zero_of_gt j (v - 2) (by omega)]; simp
        · rfl
      rw [h0, h1, h2]; simp

theorem F_symm : ∀ j v, v ≤ 2 * j → F j (2 * j - v) = F j v
  | 0, 0, _ => rfl
  | j + 1, v, h => by
      simp only [F]
      have ha : F j (2 * (j + 1) - v) ^ 2 = (if 2 ≤ v then F j (v - 2) ^ 2 else 0) := by
        by_cases hv : 2 ≤ v
        · rw [ite_eq_left hv, show 2 * (j + 1) - v = 2 * j - (v - 2) by omega,
            F_symm j (v - 2) (by omega)]
        · rw [ite_eq_right hv, F_zero_of_gt j (2 * (j + 1) - v) (by omega)]; simp
      have hb : (if 1 ≤ 2 * (j + 1) - v then 4 * F j (2 * (j + 1) - v - 1) ^ 2 else 0)
          = (if 1 ≤ v then 4 * F j (v - 1) ^ 2 else 0) := by
        by_cases hv : 1 ≤ v
        · by_cases hv' : v ≤ 2 * j + 1
          · rw [ite_eq_left (by omega), ite_eq_left hv,
              show 2 * (j + 1) - v - 1 = 2 * j - (v - 1) by omega,
              F_symm j (v - 1) (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_left hv,
              F_zero_of_gt j (v - 1) (by omega)]; simp
        · rw [ite_eq_left (by omega), ite_eq_right hv,
            F_zero_of_gt j (2 * (j + 1) - v - 1) (by omega)]; simp
      have hc : (if 2 ≤ 2 * (j + 1) - v then F j (2 * (j + 1) - v - 2) ^ 2 else 0)
          = F j v ^ 2 := by
        by_cases hle : v ≤ 2 * j
        · rw [ite_eq_left (by omega), show 2 * (j + 1) - v - 2 = 2 * j - v by omega,
            F_symm j v hle]
        · rw [ite_eq_right (by omega), F_zero_of_gt j v (by omega)]; simp
      rw [ha, hb, hc]; ring

theorem F_mono : ∀ j v, v < j → F j v ≤ F j (v + 1)
  | 0, _, h => by omega
  | j + 1, v, h => by
      simp only [F]
      by_cases hv0 : v = 0
      · subst hv0
        rw [ite_eq_right (by omega : ¬(1 ≤ 0)), ite_eq_right (by omega : ¬(2 ≤ 0)),
          ite_eq_left (by omega : 1 ≤ 0 + 1), ite_eq_right (by omega : ¬(2 ≤ 0 + 1)),
          Nat.sub_self]
        omega
      · by_cases hv1 : v < j
        · have m0 : F j v ≤ F j (v + 1) := F_mono j v hv1
          have m1 : F j (v - 1) ≤ F j v := by
            have := F_mono j (v - 1) (by omega)
            rwa [show v - 1 + 1 = v by omega] at this
          have s0 : F j v ^ 2 ≤ F j (v + 1) ^ 2 := Nat.pow_le_pow_left m0 2
          have s1 : F j (v - 1) ^ 2 ≤ F j v ^ 2 := Nat.pow_le_pow_left m1 2
          rw [ite_eq_left (by omega : 1 ≤ v + 1), ite_eq_left (by omega : 1 ≤ v),
            show v + 1 - 1 = v by omega]
          by_cases hv2 : 2 ≤ v
          · have m2 : F j (v - 2) ≤ F j (v - 1) := by
              have := F_mono j (v - 2) (by omega)
              rwa [show v - 2 + 1 = v - 1 by omega] at this
            have s2 : F j (v - 2) ^ 2 ≤ F j (v - 1) ^ 2 := Nat.pow_le_pow_left m2 2
            rw [ite_eq_left (by omega : 2 ≤ v + 1), ite_eq_left hv2,
              show v + 1 - 2 = v - 1 by omega]
            omega
          · have hv_eq : v = 1 := by omega
            subst hv_eq
            rw [ite_eq_left (by omega : 2 ≤ 1 + 1), ite_eq_right (by omega : ¬(2 ≤ 1))]
            have h112 : 1 + 1 - 2 = 1 - 1 := by omega
            rw [h112]
            omega
        · have hv_eq : v = j := by omega
          have hj1 : 1 ≤ j := by omega
          rw [hv_eq, ite_eq_left (by omega : 1 ≤ j + 1), ite_eq_left hj1,
            ite_eq_left (by omega : 2 ≤ j + 1),
            show j + 1 - 1 = j by omega, show j + 1 - 2 = j - 1 by omega]
          have hsym : F j (j + 1) = F j (j - 1) := by
            have := F_symm j (j - 1) (by omega)
            rwa [show 2 * j - (j - 1) = j + 1 by omega] at this
          rw [hsym]
          have m1 : F j (j - 1) ≤ F j j := by
            have := F_mono j (j - 1) (by omega)
            rwa [show j - 1 + 1 = j by omega] at this
          have s1 : F j (j - 1) ^ 2 ≤ F j j ^ 2 := Nat.pow_le_pow_left m1 2
          by_cases hj2 : 2 ≤ j
          · rw [ite_eq_left hj2]
            have m2 : F j (j - 2) ≤ F j (j - 1) := by
              have := F_mono j (j - 2) (by omega)
              rwa [show j - 2 + 1 = j - 1 by omega] at this
            have s2 : F j (j - 2) ^ 2 ≤ F j (j - 1) ^ 2 := Nat.pow_le_pow_left m2 2
            omega
          · rw [ite_eq_right hj2]
            omega

theorem C_pos : ∀ j, 0 < C j
  | 0 => by simp [C, F]
  | j + 1 => by
      have ih := C_pos j
      unfold C at ih ⊢
      simp only [F, if_pos (by omega : 1 ≤ j + 1), show j + 1 - 1 = j by omega]
      positivity

theorem C_succ_eq (j : ℕ) :
    C (j + 1) = 4 * C j ^ 2 + (if 1 ≤ j then 2 * F j (j - 1) ^ 2 else 0) := by
  unfold C
  simp only [F, if_pos (by omega : 1 ≤ j + 1), show j + 1 - 1 = j by omega]
  by_cases hj : 1 ≤ j
  · rw [if_pos (by omega : 2 ≤ j + 1), if_pos hj, show j + 1 - 2 = j - 1 by omega]
    have hsym : F j (j + 1) = F j (j - 1) := by
      have := F_symm j (j - 1) (by omega)
      rwa [show 2 * j - (j - 1) = j + 1 by omega] at this
    rw [hsym]; ring
  · have hj0 : j = 0 := by omega
    subst hj0
    simp [F]

theorem C_lower_step (j : ℕ) : 4 * C j ^ 2 ≤ C (j + 1) := by
  rw [C_succ_eq]; omega

theorem C_upper_step (j : ℕ) : C (j + 1) ≤ 6 * C j ^ 2 := by
  rw [C_succ_eq]
  split_ifs with hj
  · have m1 : F j (j - 1) ≤ F j j := by
      have := F_mono j (j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
    have s1 : F j (j - 1) ^ 2 ≤ C j ^ 2 := Nat.pow_le_pow_left m1 2
    omega
  · omega

/-- Fast list-based computation of row `j` of `F` for kernel certificates. -/
def stepList (r : List ℕ) : List ℕ :=
  let len := r.length + 2
  (List.range len).map fun v =>
    let a := r.getD v 0
    let b := if 1 ≤ v then r.getD (v - 1) 0 else 0
    let c := if 2 ≤ v then r.getD (v - 2) 0 else 0
    a * a + 4 * (b * b) + c * c

def rowList : ℕ → List ℕ
  | 0 => [1]
  | j + 1 => stepList (rowList j)

theorem rowList_length : ∀ j, (rowList j).length = 2 * j + 1
  | 0 => rfl
  | j + 1 => by
      simp [rowList, stepList, rowList_length j]; omega

theorem rowList_getD : ∀ j v, (rowList j).getD v 0 = F j v
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | j + 1, v => by
      simp only [rowList, stepList]
      by_cases hv : v < (rowList j).length + 2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hv])]
        simp only [Option.getD_some, List.getElem_map, List.getElem_range]
        simp only [rowList_getD j, F, pow_two]
        split_ifs <;> ring
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
        exact (F_zero_of_gt (j + 1) v (by have := rowList_length j; omega)).symm

def C_fast (j : ℕ) : ℕ := (rowList j).getD j 0

theorem C_fast_eq (j : ℕ) : C_fast j = C j := rowList_getD j j

/-- Normalized log-rate `b d = log₂(C d) / 2^d`. -/
noncomputable def bSeq (d : ℕ) : ℝ := Real.logb 2 (C d : ℝ) / (2 : ℝ) ^ d

/-- Increasing lower sequence `lo d = b d + 2 / 2^d`. -/
noncomputable def loSeq (d : ℕ) : ℝ := bSeq d + 2 / (2 : ℝ) ^ d

/-- Decreasing upper sequence `hi d = b d + log₂(6) / 2^d`. -/
noncomputable def hiSeq (d : ℕ) : ℝ := bSeq d + Real.logb 2 6 / (2 : ℝ) ^ d

theorem bSeq_step_lower (d : ℕ) : bSeq d + 2 / (2 : ℝ) ^ (d + 1) ≤ bSeq (d + 1) := by
  have hCpos : (0 : ℝ) < (C d : ℝ) := by exact_mod_cast C_pos d
  have h4 : (4 : ℝ) * (C d : ℝ) ^ 2 ≤ (C (d + 1) : ℝ) := by exact_mod_cast C_lower_step d
  have hlog : Real.logb 2 ((4 : ℝ) * (C d : ℝ) ^ 2) ≤ Real.logb 2 (C (d + 1) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  have hlhs : Real.logb 2 ((4 : ℝ) * (C d : ℝ) ^ 2) = 2 + 2 * Real.logb 2 (C d : ℝ) := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
    have h4eq : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
      simp
    rw [h4eq]; push_cast; ring
  rw [hlhs] at hlog
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  unfold bSeq
  rw [show (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d by ring]
  have hp : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  field_simp
  linarith

theorem bSeq_step_upper (d : ℕ) : bSeq (d + 1) ≤ bSeq d + Real.logb 2 6 / (2 : ℝ) ^ (d + 1) := by
  have hCpos : (0 : ℝ) < (C d : ℝ) := by exact_mod_cast C_pos d
  have hC1pos : (0 : ℝ) < (C (d + 1) : ℝ) := by exact_mod_cast C_pos (d + 1)
  have h6 : (C (d + 1) : ℝ) ≤ (6 : ℝ) * (C d : ℝ) ^ 2 := by exact_mod_cast C_upper_step d
  have hlog : Real.logb 2 (C (d + 1) : ℝ) ≤ Real.logb 2 ((6 : ℝ) * (C d : ℝ) ^ 2) :=
    Real.logb_le_logb_of_le (by norm_num) hC1pos h6
  have hrhs : Real.logb 2 ((6 : ℝ) * (C d : ℝ) ^ 2)
      = Real.logb 2 6 + 2 * Real.logb 2 (C d : ℝ) := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]; push_cast; ring
  rw [hrhs] at hlog
  unfold bSeq
  rw [show (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d by ring]
  have hp : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  field_simp
  linarith

theorem loSeq_mono : Monotone loSeq := by
  refine monotone_nat_of_le_succ fun d => ?_
  have h := bSeq_step_lower d
  unfold loSeq
  rw [show (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d by ring] at h ⊢
  have hp : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  field_simp at h ⊢
  linarith

theorem hiSeq_anti : Antitone hiSeq := by
  refine antitone_nat_of_succ_le fun d => ?_
  have h := bSeq_step_upper d
  unfold hiSeq
  rw [show (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d by ring] at h ⊢
  have hp : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  field_simp at h ⊢
  linarith

theorem loSeq_le_hiSeq (d : ℕ) : loSeq d ≤ hiSeq d := by
  have h26 : (2 : ℝ) ≤ Real.logb 2 6 := by
    have : (4 : ℝ) ≤ 6 := by norm_num
    have hlog := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) (by norm_num) this
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hlog
    push_cast at hlog; linarith
  unfold loSeq hiSeq
  have hp : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hdiv : (2 : ℝ) / (2 : ℝ) ^ d ≤ Real.logb 2 6 / (2 : ℝ) ^ d :=
    div_le_div_of_nonneg_right h26 hp.le
  linarith

theorem loSeq_le_hiSeq_all (d e : ℕ) : loSeq d ≤ hiSeq e := by
  rcases le_total d e with h | h
  · exact (loSeq_mono h).trans (loSeq_le_hiSeq e)
  · exact (loSeq_le_hiSeq d).trans (hiSeq_anti h)

/-- The entropy constant `c = lim_{d → ∞} 2^(-d) log₂(C d)`. -/
noncomputable def entropyConst : ℝ := ⨆ d : ℕ, loSeq d

theorem loSeq_bddAbove : BddAbove (Set.range loSeq) :=
  ⟨hiSeq 0, by rintro _ ⟨d, rfl⟩; exact loSeq_le_hiSeq_all d 0⟩

theorem loSeq_le_entropyConst (d : ℕ) : loSeq d ≤ entropyConst :=
  le_ciSup loSeq_bddAbove d

theorem entropyConst_le_hiSeq (d : ℕ) : entropyConst ≤ hiSeq d :=
  ciSup_le fun e => loSeq_le_hiSeq_all e d

theorem bSeq_tendsto_entropyConst : Tendsto bSeq atTop (𝓝 entropyConst) := by
  have hlo : Tendsto loSeq atTop (𝓝 entropyConst) := tendsto_atTop_ciSup loSeq_mono loSeq_bddAbove
  have hdiff : Tendsto (fun d : ℕ => (2 : ℝ) / (2 : ℝ) ^ d) atTop (𝓝 0) := by
    have : Tendsto (fun d : ℕ => ((1 / 2 : ℝ)) ^ d) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, one_div, inv_pow] using this.const_mul 2
  have hsub := hlo.sub hdiff
  simpa [loSeq] using hsub

/-- Exact kernel certificate for `C 9`: `56477 * 2^1021 ≤ C 9 < 56478 * 2^1021`. -/
theorem C9_bounds : 56477 * 2 ^ 1021 ≤ C 9 ∧ C 9 < 56478 * 2 ^ 1021 := by
  have hshift : C_fast 9 >>> 1021 = 56477 := by decide
  have hpow_pos : ∀ m : ℕ, 0 < 2 ^ m := fun m => Nat.pow_pos (by decide : 0 < 2)
  rw [Nat.shiftRight_eq_div_pow] at hshift
  rw [← C_fast_eq 9]
  refine ⟨?_, ?_⟩
  · have h := Nat.mul_div_le (C_fast 9) (2 ^ 1021)
    rw [hshift, mul_comm] at h
    exact h
  · have h := Nat.lt_mul_div_succ (C_fast 9) (hpow_pos 1021)
    rw [hshift, mul_comm] at h
    have hsucc : 56477 + 1 = 56478 := by decide
    rw [hsucc] at h
    exact h

private theorem nat_pow_lt_imp_logb_lt {a b m n : ℕ} (ha : 0 < a)
    (h : a ^ m < b ^ n) : (m : ℝ) * Real.logb 2 (a : ℝ) < (n : ℝ) * Real.logb 2 (b : ℝ) := by
  have hr : ((a ^ m : ℕ) : ℝ) < ((b ^ n : ℕ) : ℝ) := Nat.cast_lt.mpr h
  rw [Nat.cast_pow, Nat.cast_pow] at hr
  have hpos : (0 : ℝ) < (a : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr ha) m
  have hlog := Real.logb_lt_logb (b := (2 : ℝ)) one_lt_two hpos hr
  rwa [Real.logb_pow, Real.logb_pow] at hlog

private theorem logb_nat_mul_pow_le {a m c : ℕ} (ha : 0 < a) (h : a * 2 ^ m ≤ c) :
    Real.logb 2 (a : ℝ) + (m : ℝ) ≤ Real.logb 2 (c : ℝ) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hr : ((a * 2 ^ m : ℕ) : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
  have hlog := Real.logb_le_logb_of_le (b := (2 : ℝ)) one_lt_two (mul_pos haR hp) hr
  rwa [Real.logb_mul haR.ne' hp.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog

private theorem logb_lt_nat_mul_pow {a m c : ℕ} (hc : 0 < c) (ha : 0 < a) (h : c < a * 2 ^ m) :
    Real.logb 2 (c : ℝ) < Real.logb 2 (a : ℝ) + (m : ℝ) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hr : (c : ℝ) < ((a * 2 ^ m : ℕ) : ℝ) := Nat.cast_lt.mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
  have hlog := Real.logb_lt_logb (b := (2 : ℝ)) one_lt_two hcR hr
  rwa [Real.logb_mul haR.ne' hp.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog

/-- Sharp certified bounds: `2.0288 < entropyConst ∧ entropyConst < 2.0301`. -/
theorem entropyConst_bounds : (20288 / 10000 : ℝ) < entropyConst ∧ entropyConst < 20301 / 10000 := by
  obtain ⟨hl, hu⟩ := C9_bounds
  have hlog_lo : (1021 + 63 / 4 : ℝ) < Real.logb 2 (C 9 : ℝ) := by
    have hlog56 := nat_pow_lt_imp_logb_lt (a := 2) (b := 56477) (m := 63) (n := 4)
      Nat.zero_lt_two (by decide)
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two] at hlog56
    push_cast at hlog56
    have hlog1 := logb_nat_mul_pow_le (by decide : 0 < 56477) hl
    push_cast at hlog1
    linarith
  have hlog_hi : Real.logb 2 (C 9 : ℝ) < (1021 + 158 / 10 : ℝ) := by
    have hlog56 := nat_pow_lt_imp_logb_lt (a := 56478) (b := 2) (m := 10) (n := 158)
      (by decide) (by decide)
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two] at hlog56
    push_cast at hlog56
    have hlog1 := logb_lt_nat_mul_pow (C_pos 9) (by decide : 0 < 56478) hu
    push_cast at hlog1
    linarith
  have hlog6 : Real.logb 2 (6 : ℝ) < 13 / 5 := by
    have hlog := nat_pow_lt_imp_logb_lt (a := 6) (b := 2) (m := 5) (n := 13)
      (by decide) (by decide)
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two] at hlog
    push_cast at hlog
    linarith
  have h512 : (2 : ℝ) ^ (9 : ℕ) = 512 := by norm_num
  constructor
  · have := loSeq_le_entropyConst 9
    unfold loSeq bSeq at this
    rw [h512] at this
    linarith
  · have := entropyConst_le_hiSeq 9
    unfold hiSeq bSeq at this
    rw [h512] at this
    linarith

/-! ## 2. The counting polynomial `P j v` and uniform lower bound -/

/-- Exact generating polynomial `P j v` of half-sizes of valid selections at depth `j`,
path sum `v`. -/
noncomputable def P : ℕ → ℕ → Polynomial ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, v =>
      P j v ^ 2
        + (if 1 ≤ v then Polynomial.C 4 * X * P j (v - 1) ^ 2 else 0)
        + (if 2 ≤ v then X ^ 2 * P j (v - 2) ^ 2 else 0)

theorem P_eval_one : ∀ j v, (P j v).eval 1 = F j v
  | 0, 0 => by simp [P, F]
  | 0, _ + 1 => by simp [P, F]
  | j + 1, v => by
      simp only [P, F, eval_add, eval_pow, P_eval_one j]
      congr 1
      · congr 1
        split_ifs <;> simp [eval_mul, eval_X, eval_pow, P_eval_one j]
      · split_ifs <;> simp [eval_mul, eval_X, eval_pow, P_eval_one j]

theorem P_zero_of_gt : ∀ j v, 2 * j < v → P j v = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | j + 1, v, h => by
      simp only [P]
      rw [P_zero_of_gt j v (by omega)]
      have h1 : (if 1 ≤ v then Polynomial.C 4 * X * P j (v - 1) ^ 2 else 0) = 0 := by
        split_ifs with hv
        · rw [P_zero_of_gt j (v - 1) (by omega)]; simp
        · rfl
      have h2 : (if 2 ≤ v then X ^ 2 * P j (v - 2) ^ 2 else 0) = 0 := by
        split_ifs with hv
        · rw [P_zero_of_gt j (v - 2) (by omega)]; simp
        · rfl
      rw [h1, h2]; simp

theorem P_coeff_zero_of_gt : ∀ j v m, 2 * (2 ^ j - 1) < m → (P j v).coeff m = 0
  | 0, 0, m, hm => by
      have : m ≠ 0 := by omega
      simp [P, Polynomial.coeff_one, this]
  | 0, _ + 1, _, _ => by simp [P]
  | j + 1, v, m, hm => by
      have hN : 2 * (2 ^ (j + 1) - 1) = 4 * (2 ^ j - 1) + 2 := by
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        rw [pow_succ]; omega
      have sq_zero : ∀ u k, 4 * (2 ^ j - 1) < k → (P j u ^ 2).coeff k = 0 := by
        intro u k hk
        rw [pow_two, Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
        by_cases h1 : 2 * (2 ^ j - 1) < x.1
        · rw [P_coeff_zero_of_gt j u x.1 h1, zero_mul]
        · rw [P_coeff_zero_of_gt j u x.2 (by omega), mul_zero]
      simp only [P, Polynomial.coeff_add]
      rw [sq_zero v m (by omega)]
      have h1 : (if 1 ≤ v then Polynomial.C 4 * X * P j (v - 1) ^ 2 else 0).coeff m = 0 := by
        split_ifs with hv
        · rw [show Polynomial.C 4 * X * P j (v - 1) ^ 2 =
            Polynomial.C 4 * (X * P j (v - 1) ^ 2) by ring, Polynomial.coeff_C_mul]
          cases m with
          | zero => simp
          | succ m' =>
              rw [Polynomial.coeff_X_mul, sq_zero (v - 1) m' (by omega), mul_zero]
        · simp
      have h2 : (if 2 ≤ v then X ^ 2 * P j (v - 2) ^ 2 else 0).coeff m = 0 := by
        split_ifs with hv
        · rw [Polynomial.coeff_X_pow_mul']
          split_ifs with hm2
          · exact sq_zero (v - 2) (m - 2) (by omega)
          · rfl
        · simp
      rw [h1, h2]

theorem coeff_sq_symm (p q : Polynomial ℕ) (M : ℕ)
    (hp : ∀ m, M < m → p.coeff m = 0) (hq : ∀ m, M < m → q.coeff m = 0)
    (hsym : ∀ m, m ≤ M → q.coeff m = p.coeff (M - m))
    (k : ℕ) (hk : k ≤ 2 * M) :
    (q ^ 2).coeff k = (p ^ 2).coeff (2 * M - k) := by
  rw [pow_two, pow_two, Polynomial.coeff_mul, Polynomial.coeff_mul]
  have hL : ∑ x ∈ antidiagonal k, q.coeff x.1 * q.coeff x.2
      = ∑ x ∈ (antidiagonal k).filter (fun x => x.1 ≤ M ∧ x.2 ≤ M), q.coeff x.1 * q.coeff x.2 := by
    symm
    refine Finset.sum_subset (filter_subset _ _) fun x hx hnot => ?_
    simp only [mem_filter, not_and_or, not_le] at hnot
    rcases hnot.resolve_left (fun h => h hx) with h1 | h2
    · rw [hq x.1 h1, zero_mul]
    · rw [hq x.2 h2, mul_zero]
  have hR : ∑ x ∈ antidiagonal (2 * M - k), p.coeff x.1 * p.coeff x.2
      = ∑ x ∈ (antidiagonal (2 * M - k)).filter (fun x => x.1 ≤ M ∧ x.2 ≤ M),
          p.coeff x.1 * p.coeff x.2 := by
    symm
    refine Finset.sum_subset (filter_subset _ _) fun x hx hnot => ?_
    simp only [mem_filter, not_and_or, not_le] at hnot
    rcases hnot.resolve_left (fun h => h hx) with h1 | h2
    · rw [hp x.1 h1, zero_mul]
    · rw [hp x.2 h2, mul_zero]
  rw [hL, hR]
  let φ : ℕ × ℕ → ℕ × ℕ := fun x => (M - x.1, M - x.2)
  refine Finset.sum_nbij' φ φ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_antidiagonal] at hx ⊢
    dsimp [φ]; omega
  · intro x hx
    simp only [mem_filter, mem_antidiagonal] at hx ⊢
    dsimp [φ]; omega
  · intro x hx
    simp only [mem_filter, mem_antidiagonal] at hx
    ext <;> dsimp [φ] <;> omega
  · intro x hx
    simp only [mem_filter, mem_antidiagonal] at hx
    ext <;> dsimp [φ] <;> omega
  · intro x hx
    simp only [mem_filter, mem_antidiagonal] at hx
    dsimp [φ]
    rw [hsym x.1 hx.2.1, hsym x.2 hx.2.2]

theorem P_symm : ∀ j v m, v ≤ 2 * j → m ≤ 2 * (2 ^ j - 1) →
    (P j (2 * j - v)).coeff m = (P j v).coeff (2 * (2 ^ j - 1) - m)
  | 0, 0, 0, _, _ => rfl
  | j + 1, v, m, hv, hm => by
      set M := 2 * (2 ^ j - 1) with hMdef
      have hM1 : 2 * (2 ^ (j + 1) - 1) = 2 * M + 2 := by
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        rw [hMdef, pow_succ]; omega
      rw [hM1] at hm ⊢
      have sq_gt : ∀ u k, 2 * M < k → (P j u ^ 2).coeff k = 0 := by
        intro u k hk
        rw [pow_two, Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxsum : x.1 + x.2 = k := mem_antidiagonal.mp hx
        by_cases h1 : M < x.1
        · rw [P_coeff_zero_of_gt j u x.1 h1, zero_mul]
        · rw [P_coeff_zero_of_gt j u x.2 (by omega), mul_zero]
      have hA : (P j (2 * (j + 1) - v) ^ 2).coeff m
          = (if 2 ≤ v then X ^ 2 * P j (v - 2) ^ 2 else 0).coeff (2 * M + 2 - m) := by
        by_cases hv2 : 2 ≤ v
        · rw [if_pos hv2, Polynomial.coeff_X_pow_mul']
          by_cases hm2 : m ≤ 2 * M
          · rw [if_pos (by omega), show 2 * (j + 1) - v = 2 * j - (v - 2) by omega,
              show 2 * M + 2 - m - 2 = 2 * M - m by omega]
            exact coeff_sq_symm (P j (v - 2)) (P j (2 * j - (v - 2))) M
              (fun k hk => P_coeff_zero_of_gt j (v - 2) k hk)
              (fun k hk => P_coeff_zero_of_gt j (2 * j - (v - 2)) k hk)
              (fun k hk => P_symm j (v - 2) k (by omega) hk) m hm2
          · rw [sq_gt _ m (by omega)]
            split_ifs with hle
            · omega
            · rfl
        · rw [ite_eq_right hv2, P_zero_of_gt j (2 * (j + 1) - v) (by omega)]; simp
      have hB : (if 1 ≤ 2 * (j + 1) - v then Polynomial.C 4 * X * P j (2 * (j + 1) - v - 1) ^ 2
            else 0).coeff m
          = (if 1 ≤ v then Polynomial.C 4 * X * P j (v - 1) ^ 2 else 0).coeff (2 * M + 2 - m) := by
        by_cases hv1 : 1 ≤ v
        · by_cases hv' : v ≤ 2 * j + 1
          · rw [ite_eq_left (by omega), ite_eq_left hv1]
            rw [show Polynomial.C 4 * X * P j (2 * (j + 1) - v - 1) ^ 2 =
              Polynomial.C 4 * (X * P j (2 * (j + 1) - v - 1) ^ 2) by ring,
              show Polynomial.C 4 * X * P j (v - 1) ^ 2 =
              Polynomial.C 4 * (X * P j (v - 1) ^ 2) by ring,
              Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
            congr 1
            by_cases hm0 : m = 0
            · subst hm0
              rw [Polynomial.coeff_X_mul_zero,
                show 2 * M + 2 - 0 = (2 * M + 1) + 1 by omega,
                Polynomial.coeff_X_mul, sq_gt _ (2 * M + 1) (by omega)]
            · by_cases hmtop : m = 2 * M + 2
              · subst hmtop
                rw [show 2 * M + 2 - (2 * M + 2) = 0 by omega, Polynomial.coeff_X_mul_zero,
                  show 2 * M + 2 = (2 * M + 1) + 1 by omega,
                  Polynomial.coeff_X_mul, sq_gt _ (2 * M + 1) (by omega)]
              · rw [show m = (m - 1) + 1 by omega,
                  show 2 * M + 2 - ((m - 1) + 1) = (2 * M - (m - 1)) + 1 by omega,
                  Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
                  show 2 * (j + 1) - v - 1 = 2 * j - (v - 1) by omega]
                exact coeff_sq_symm (P j (v - 1)) (P j (2 * j - (v - 1))) M
                  (fun k hk => P_coeff_zero_of_gt j (v - 1) k hk)
                  (fun k hk => P_coeff_zero_of_gt j (2 * j - (v - 1)) k hk)
                  (fun k hk => P_symm j (v - 1) k (by omega) hk) (m - 1) (by omega)
          · rw [ite_eq_right (by omega), ite_eq_left hv1,
              P_zero_of_gt j (v - 1) (by omega)]; simp
        · rw [ite_eq_left (by omega), ite_eq_right hv1,
            P_zero_of_gt j (2 * (j + 1) - v - 1) (by omega)]; simp
      have hC : (if 2 ≤ 2 * (j + 1) - v then X ^ 2 * P j (2 * (j + 1) - v - 2) ^ 2
            else 0).coeff m
          = (P j v ^ 2).coeff (2 * M + 2 - m) := by
        by_cases hle : v ≤ 2 * j
        · rw [ite_eq_left (by omega), Polynomial.coeff_X_pow_mul']
          by_cases hm2 : 2 ≤ m
          · rw [ite_eq_left hm2, show 2 * (j + 1) - v - 2 = 2 * j - v by omega,
              show 2 * M + 2 - m = 2 * M - (m - 2) by omega]
            exact coeff_sq_symm (P j v) (P j (2 * j - v)) M
              (fun k hk => P_coeff_zero_of_gt j v k hk)
              (fun k hk => P_coeff_zero_of_gt j (2 * j - v) k hk)
              (fun k hk => P_symm j v k hle hk) (m - 2) (by omega)
          · rw [ite_eq_right hm2, sq_gt _ (2 * M + 2 - m) (by omega)]
        · rw [ite_eq_right (by omega), P_zero_of_gt j v (by omega)]; simp
      simp only [P, Polynomial.coeff_add]
      rw [hA, hB, hC]; omega

theorem P_eval_one_eq_sum_range (j v : ℕ) :
    (P j v).eval 1 = ∑ m ∈ range (2 * (2 ^ j - 1) + 1), (P j v).coeff m := by
  rw [Polynomial.eval_eq_sum_range' (n := 2 * (2 ^ j - 1) + 1)]
  · simp
  · by_cases hz : P j v = 0
    · simp [hz]
    · have hlt : (P j v).natDegree < 2 * (2 ^ j - 1) + 1 := by
        by_contra h
        push_neg at h
        exact Polynomial.leadingCoeff_ne_zero.mpr hz
          (P_coeff_zero_of_gt j v _ (by omega))
      exact hlt

/-- Uniform lower bound for every `d ≥ 1`:
`C(d - 1)^2 ≤ (2^d - 1) * [Z^(2^d)] P_d(d + 1; Z)`. -/
theorem P_uniform_lower (d : ℕ) (hd : 1 ≤ d) :
    C (d - 1) ^ 2 ≤ (2 ^ d - 1) * (P d (d + 1)).coeff (2 ^ d) := by
  set j := d - 1 with hjdef
  have hd_eq : d = j + 1 := by omega
  rw [hd_eq]
  set N' := 2 ^ j - 1 with hN'def
  have h2pow : 2 ^ (j + 1) = 2 * N' + 2 := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hstep : ((P j j) ^ 2).coeff (2 * N') ≤ (P (j + 1) (j + 2)).coeff (2 ^ (j + 1)) := by
    simp only [P, Polynomial.coeff_add]
    rw [if_pos (by omega : 2 ≤ j + 2), show j + 2 - 2 = j by omega,
      Polynomial.coeff_X_pow_mul', if_pos (by omega : 2 ≤ 2 ^ (j + 1)),
      show 2 ^ (j + 1) - 2 = 2 * N' by omega]
    omega
  have hsq_eq : ((P j j) ^ 2).coeff (2 * N')
      = ∑ m ∈ range (2 * N' + 1), (P j j).coeff m ^ 2 := by
    rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hml : m ≤ 2 * N' := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hsym := P_symm j j m (by omega) hml
    rw [show 2 * j - j = j by omega] at hsym
    rw [← hsym, pow_two]
  have hsum_eq : ∑ m ∈ range (2 * N' + 1), (P j j).coeff m = C j := by
    rw [← P_eval_one_eq_sum_range j j, P_eval_one]; rfl
  have hcs := sq_sum_le_card_mul_sum_sq (s := range (2 * N' + 1))
    (f := fun m => (P j j).coeff m)
  rw [card_range, hsum_eq, ← hsq_eq] at hcs
  have hcard : 2 * N' + 1 = 2 ^ (j + 1) - 1 := by omega
  rw [hcard] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ hstep)

/-! ## 3. The 4-root block tree over `ZMod (4 * 2^d)` -/

/-- The four exponents `{k, -k, k + s/2, s/2 - k}` in `ZMod s` (`s = 4 * 2^d`). -/
def blockExps (d k : ℕ) : Finset (ZMod (4 * 2 ^ d)) :=
  let s := 4 * 2 ^ d
  {(k : ZMod s), -(k : ZMod s), ((k + 2 * 2 ^ d : ℕ) : ZMod s), ((2 * 2 ^ d : ℕ) : ZMod s) - k}

/-- Tree node invariant for subtree depth `j` and root exponent `k` at level `d`. -/
def NodeOK (d j k : ℕ) : Prop :=
  j ≤ d ∧ (1 ≤ j → k < 2 ^ (d + 1) ∧ ∃ q : ℕ, k = 2 ^ (j - 1) * (4 * q + 1))

theorem nodeOK_root {d : ℕ} (hd : 1 ≤ d) : NodeOK d d (2 ^ (d - 1)) := by
  refine ⟨le_rfl, fun _ => ⟨?_, 0, by simp⟩⟩
  have h1 : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem nodeOK_left {d j k : ℕ} (h : NodeOK d (j + 1) k) (hj : 1 ≤ j) :
    NodeOK d j (k / 2) := by
  obtain ⟨hle, hpos⟩ := h
  obtain ⟨hlt, q, hkq⟩ := hpos (by omega)
  simp only [Nat.add_sub_cancel] at hkq
  refine ⟨by omega, fun _ => ⟨?_, q, ?_⟩⟩
  · omega
  · have : k = 2 * (2 ^ (j - 1) * (4 * q + 1)) := by
      rw [hkq]
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
      ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

theorem nodeOK_right {d j k : ℕ} (h : NodeOK d (j + 1) k) (hj : 1 ≤ j) :
    NodeOK d j (k / 2 + 2 ^ d) := by
  obtain ⟨hle, hpos⟩ := h
  obtain ⟨hlt, q, hkq⟩ := hpos (by omega)
  simp only [Nat.add_sub_cancel] at hkq
  refine ⟨by omega, fun _ => ⟨?_, q + 2 ^ (d - j - 1), ?_⟩⟩
  · rw [pow_succ] at hlt; omega
  · have hk2 : k / 2 = 2 ^ (j - 1) * (4 * q + 1) := by
      have : k = 2 * (2 ^ (j - 1) * (4 * q + 1)) := by
        rw [hkq]
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    have hpow : 2 ^ d = 2 ^ (j - 1) * (4 * 2 ^ (d - j - 1)) := by
      have he : j - 1 + 2 + (d - j - 1) = d := by omega
      calc 2 ^ d = 2 ^ (j - 1 + 2 + (d - j - 1)) := by rw [he]
        _ = 2 ^ (j - 1) * 2 ^ 2 * 2 ^ (d - j - 1) := by rw [pow_add, pow_add]
        _ = 2 ^ (j - 1) * (4 * 2 ^ (d - j - 1)) := by norm_num; ring
    rw [hk2, hpow]; ring

theorem zmod_val_eq_of_lt {s a : ℕ} (ha : a < s) : ((a : ZMod s)).val = a := by
  haveI : NeZero s := ⟨by omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]

theorem blockExps_val_mod {d j k : ℕ} (h : NodeOK d (j + 1) k) {t : ZMod (4 * 2 ^ d)}
    (ht : t ∈ blockExps d k) : t.val % 2 ^ (j + 1) = 2 ^ j := by
  obtain ⟨hle, hpos⟩ := h
  obtain ⟨hlt, q, hkq⟩ := hpos (by omega)
  simp only [Nat.add_sub_cancel] at hkq
  have hs : 4 * 2 ^ d = 2 ^ (d + 2) := by rw [pow_add]; ring
  have hdvd_s : 2 ^ (j + 1) ∣ 4 * 2 ^ d := by
    rw [hs]; exact Nat.pow_dvd_pow 2 (by omega)
  have hdvd_h : 2 ^ (j + 1) ∣ 2 * 2 ^ d := by
    rw [show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ]; ring]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hkmod : k % 2 ^ (j + 1) = 2 ^ j := by
    rw [hkq, pow_succ]
    have : 2 ^ j * (4 * q + 1) = 2 ^ j + (2 ^ j * 2) * (2 * q) := by ring
    rw [this, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := j); omega)]
  have hkp : 0 < k := by rw [hkq]; positivity
  have hks : k < 4 * 2 ^ d := by rw [pow_succ] at hlt; omega
  have hkh : k < 2 * 2 ^ d := by rw [pow_succ] at hlt; omega
  simp only [blockExps, mem_insert, mem_singleton] at ht
  haveI : NeZero (4 * 2 ^ d) := ⟨by positivity⟩
  have hk_ne_z : (k : ZMod (4 * 2 ^ d)) ≠ 0 := by
    intro hz; have := congrArg ZMod.val hz
    rw [zmod_val_eq_of_lt hks, ZMod.val_zero] at this; omega
  rcases ht with rfl | rfl | rfl | rfl
  · rw [zmod_val_eq_of_lt hks, hkmod]
  · have hval : (-(k : ZMod (4 * 2 ^ d))).val = 4 * 2 ^ d - k := by
      rw [ZMod.neg_val, zmod_val_eq_of_lt hks, ite_eq_right hk_ne_z]
    rw [hval]
    obtain ⟨m, hm⟩ := hdvd_s
    obtain ⟨r, hr⟩ : ∃ r, k = 2 ^ j + 2 ^ (j + 1) * r := ⟨2 * q, by rw [hkq, pow_succ]; ring⟩
    have hm1 : r + 1 ≤ m := by
      have hklt : k < 2 ^ (j + 1) * m := by rw [← hm]; exact hks
      have hjp : 0 < 2 ^ j := by positivity
      have : 2 ^ (j + 1) * r < 2 ^ (j + 1) * m := calc
        2 ^ (j + 1) * r < 2 ^ j + 2 ^ (j + 1) * r := Nat.lt_add_of_pos_left hjp
        _ = k := hr.symm
        _ < 2 ^ (j + 1) * m := hklt
      exact Nat.lt_of_mul_lt_mul_left this
    have hsub : 4 * 2 ^ d - k = 2 ^ j + 2 ^ (j + 1) * (m - r - 1) := by
      rw [hm, hr]
      have hsum : 2 ^ (j + 1) * (m - r - 1) + 2 ^ (j + 1) * (r + 1) = 2 ^ (j + 1) * m := by
        rw [← mul_add, show m - r - 1 + (r + 1) = m by omega]
      have hsplit : 2 ^ (j + 1) * (r + 1) = 2 ^ j + (2 ^ j + 2 ^ (j + 1) * r) := by
        rw [pow_succ]; ring
      exact Nat.sub_eq_of_eq_add (by linarith)
    rw [hsub, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := j); omega)]
  · rw [zmod_val_eq_of_lt (by omega)]
    obtain ⟨m, hm⟩ := hdvd_h
    rw [hm, Nat.add_mul_mod_self_left, hkmod]
  · have hsub_eq : ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) - (k : ZMod (4 * 2 ^ d))
        = ((2 * 2 ^ d - k : ℕ) : ZMod (4 * 2 ^ d)) := by
      rw [Nat.cast_sub hkh.le]
    rw [hsub_eq, zmod_val_eq_of_lt (by omega)]
    obtain ⟨m, hm⟩ := hdvd_h
    obtain ⟨r, hr⟩ : ∃ r, k = 2 ^ j + 2 ^ (j + 1) * r := ⟨2 * q, by rw [hkq, pow_succ]; ring⟩
    have hm1 : r + 1 ≤ m := by
      have hklt : k < 2 ^ (j + 1) * m := by rw [← hm]; exact hkh
      have hjp : 0 < 2 ^ j := by positivity
      have : 2 ^ (j + 1) * r < 2 ^ (j + 1) * m := calc
        2 ^ (j + 1) * r < 2 ^ j + 2 ^ (j + 1) * r := Nat.lt_add_of_pos_left hjp
        _ = k := hr.symm
        _ < 2 ^ (j + 1) * m := hklt
      exact Nat.lt_of_mul_lt_mul_left this
    have hsub : 2 * 2 ^ d - k = 2 ^ j + 2 ^ (j + 1) * (m - r - 1) := by
      rw [hm, hr]
      have hsum : 2 ^ (j + 1) * (m - r - 1) + 2 ^ (j + 1) * (r + 1) = 2 ^ (j + 1) * m := by
        rw [← mul_add, show m - r - 1 + (r + 1) = m by omega]
      have hsplit : 2 ^ (j + 1) * (r + 1) = 2 ^ j + (2 ^ j + 2 ^ (j + 1) * r) := by
        rw [pow_succ]; ring
      exact Nat.sub_eq_of_eq_add (by linarith)
    rw [hsub, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := j); omega)]

theorem blockExps_two_k_ne {d j k : ℕ} (h : NodeOK d (j + 1) k) :
    (2 * k : ℕ) ≠ 2 * 2 ^ d := by
  obtain ⟨hle, hpos⟩ := h
  obtain ⟨_, q, hkq⟩ := hpos (by omega)
  simp only [Nat.add_sub_cancel] at hkq
  intro heq
  have h1 : 2 ^ j * (4 * q + 1) = 2 ^ j * 2 ^ (d - j) := by
    rw [← pow_add, show j + (d - j) = d by omega]; omega
  have h2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ j) h1
  by_cases hdj : j = d
  · subst hdj; simp at h2; omega
  · have hev : 2 ∣ 2 ^ (d - j) := dvd_pow_self 2 (by omega)
    rw [← h2] at hev; omega

theorem blockExps_pair_distinct {d j k : ℕ} (h : NodeOK d (j + 1) k) :
    (k : ZMod (4 * 2 ^ d)) ≠ -(k : ZMod (4 * 2 ^ d)) ∧
    (k : ZMod (4 * 2 ^ d)) ≠ ((k + 2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) ∧
    (k : ZMod (4 * 2 ^ d)) ≠ ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) - k ∧
    -(k : ZMod (4 * 2 ^ d)) ≠ ((k + 2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) ∧
    -(k : ZMod (4 * 2 ^ d)) ≠ ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) - k ∧
    ((k + 2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) ≠ ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) - k := by
  haveI : NeZero (4 * 2 ^ d) := ⟨by positivity⟩
  obtain ⟨hlt, q, hkq⟩ := h.2 (by omega)
  simp only [Nat.add_sub_cancel] at hkq
  have hkp : 0 < k := by rw [hkq]; positivity
  have hne2 : 2 * k ≠ 2 * 2 ^ d := blockExps_two_k_ne h
  have hks : k < 4 * 2 ^ d := by rw [pow_succ] at hlt; omega
  have hkh : k < 2 * 2 ^ d := by rw [pow_succ] at hlt; omega
  have hval_k : ((k : ZMod (4 * 2 ^ d))).val = k := zmod_val_eq_of_lt hks
  have hk_ne_z : (k : ZMod (4 * 2 ^ d)) ≠ 0 := by
    intro hz; have := congrArg ZMod.val hz; rw [hval_k, ZMod.val_zero] at this; omega
  have hval_nk : (-(k : ZMod (4 * 2 ^ d))).val = 4 * 2 ^ d - k := by
    rw [ZMod.neg_val, hval_k, ite_eq_right hk_ne_z]
  have hval_kp : (((k + 2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d))).val = k + 2 * 2 ^ d :=
    zmod_val_eq_of_lt (by omega)
  have hval_mk : (((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) - k).val = 2 * 2 ^ d - k := by
    rw [← Nat.cast_sub hkh.le, zmod_val_eq_of_lt (by omega)]
  have hd : ∀ a b : ZMod (4 * 2 ^ d), a.val ≠ b.val → a ≠ b :=
    fun a b h' he => h' (congrArg ZMod.val he)
  refine ⟨hd _ _ ?_, hd _ _ ?_, hd _ _ ?_, hd _ _ ?_, hd _ _ ?_, hd _ _ ?_⟩
  · rw [hval_k, hval_nk]; omega
  · rw [hval_k, hval_kp]; omega
  · rw [hval_k, hval_mk]; omega
  · rw [hval_nk, hval_kp]; omega
  · rw [hval_nk, hval_mk]; omega
  · rw [hval_kp, hval_mk]; omega

/-- All exponents belonging to the 4-root block tree of depth `j` rooted at `k`. -/
def treeExps (d : ℕ) : ℕ → ℕ → Finset (ZMod (4 * 2 ^ d))
  | 0, _ => ∅
  | j + 1, k => blockExps d k ∪ treeExps d j (k / 2) ∪ treeExps d j (k / 2 + 2 ^ d)

theorem treeExps_val_mod_ne_zero {d : ℕ} : ∀ j k, NodeOK d j k →
    ∀ t ∈ treeExps d j k, t.val % 2 ^ j ≠ 0
  | 0, _, _, _, ht => by simp [treeExps] at ht
  | 1, k, h, t, ht => by
      simp only [treeExps, mem_union, notMem_empty, union_empty] at ht
      have hb : t ∈ blockExps d k := by simpa using ht
      rw [blockExps_val_mod h hb]
      norm_num
  | j + 2, k, h, t, ht => by
      rw [treeExps, mem_union, mem_union] at ht
      rcases ht with (hb | hl) | hr
      · rw [blockExps_val_mod h hb]
        exact (by positivity : 0 < 2 ^ (j + 1)).ne'
      · have hne := treeExps_val_mod_ne_zero (j + 1) (k / 2) (nodeOK_left h (by omega)) t hl
        intro h0
        exact hne (Nat.mod_eq_zero_of_dvd
          ((Nat.pow_dvd_pow 2 (by omega)).trans (Nat.dvd_of_mod_eq_zero h0)))
      · have hne := treeExps_val_mod_ne_zero (j + 1) (k / 2 + 2 ^ d)
          (nodeOK_right h (by omega)) t hr
        intro h0
        exact hne (Nat.mod_eq_zero_of_dvd
          ((Nat.pow_dvd_pow 2 (by omega)).trans (Nat.dvd_of_mod_eq_zero h0)))

theorem treeExps_disjoint_mu4 {d : ℕ} (hd : 1 ≤ d) {t : ZMod (4 * 2 ^ d)}
    (ht : t ∈ treeExps d d (2 ^ (d - 1))) :
    t ≠ 0 ∧ t ≠ ((2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) ∧
    t ≠ ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) ∧
    t ≠ ((3 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) := by
  have hne := treeExps_val_mod_ne_zero d (2 ^ (d - 1)) (nodeOK_root hd) t ht
  haveI : NeZero (4 * 2 ^ d) := ⟨by positivity⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; subst h; simp at hne
  · intro h; subst h
    rw [zmod_val_eq_of_lt (by have := Nat.one_le_two_pow (n := d); omega)] at hne
    simp at hne
  · intro h; subst h
    rw [zmod_val_eq_of_lt (by have := Nat.one_le_two_pow (n := d); omega)] at hne
    simp at hne
  · intro h; subst h
    rw [zmod_val_eq_of_lt (by have := Nat.one_le_two_pow (n := d); omega)] at hne
    simp at hne

theorem treeExps_hit {d : ℕ} : ∀ j k, NodeOK d j k → ∀ t ∈ treeExps d j k,
    ∃ r < j, ((2 ^ r : ℕ) * t.val) % 2 ^ j = 2 ^ (j - 1) ∧
      (((2 ^ r : ZMod (4 * 2 ^ d)) * t = (k : ZMod (4 * 2 ^ d))) ∨
       ((2 ^ r : ZMod (4 * 2 ^ d)) * t = -(k : ZMod (4 * 2 ^ d))) ∨
       ((2 ^ r : ZMod (4 * 2 ^ d)) * t = ((k + 2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d))) ∨
       ((2 ^ r : ZMod (4 * 2 ^ d)) * t = ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) - k))
  | 0, _, _, _, ht => by simp [treeExps] at ht
  | 1, k, h, t, ht => by
      have hb : t ∈ blockExps d k := by simpa [treeExps] using ht
      refine ⟨0, by omega, ?_, ?_⟩
      · simpa using blockExps_val_mod h hb
      · simp only [pow_zero, one_mul]
        simpa [blockExps] using hb
  | j + 2, k, h, t, ht => by
      haveI : NeZero (4 * 2 ^ d) := ⟨by positivity⟩
      rw [treeExps, mem_union, mem_union] at ht
      rcases ht with (hb | hl) | hr
      · refine ⟨0, by omega, ?_, ?_⟩
        · simpa using blockExps_val_mod h hb
        · simp only [pow_zero, one_mul]
          simpa [blockExps] using hb
      · have hokL := nodeOK_left h (by omega)
        obtain ⟨r, hrlt, hmod, hhit⟩ := treeExps_hit (j + 1) (k / 2) hokL t hl
        have h2k : 2 * (k / 2) = k := by
          obtain ⟨_, q, hkq⟩ := h.2 (by omega)
          rw [show j + 2 - 1 = j + 1 by omega] at hkq
          rw [hkq, pow_succ, show 2 ^ j * 2 * (4 * q + 1) = 2 * (2 ^ j * (4 * q + 1)) by ring,
            Nat.mul_div_cancel_left _ (by norm_num)]
        have h2h : (2 : ZMod (4 * 2 ^ d)) * ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) = 0 := by
          have : ((2 * (2 * 2 ^ d) : ℕ) : ZMod (4 * 2 ^ d)) = 0 := by
            rw [show 2 * (2 * 2 ^ d) = 4 * 2 ^ d by ring]; exact ZMod.natCast_self _
          simpa [Nat.cast_mul] using this
        refine ⟨r + 1, by omega, ?_, ?_⟩
        · have heq : 2 ^ (r + 1) * t.val = 2 * (2 ^ r * t.val) := by rw [pow_succ]; ring
          rw [heq, show j + 2 - 1 = j + 1 by omega]
          have hmd : 2 ^ (j + 1) * ((2 ^ r * t.val) / 2 ^ (j + 1)) + 2 ^ j = 2 ^ r * t.val := by
            have := Nat.div_add_mod (2 ^ r * t.val) (2 ^ (j + 1))
            rw [hmod, Nat.add_sub_cancel] at this; exact this
          rw [← hmd, mul_add, show 2 * (2 ^ (j + 1) * ((2 ^ r * t.val) / 2 ^ (j + 1)))
            = 2 ^ (j + 2) * ((2 ^ r * t.val) / 2 ^ (j + 1)) by rw [pow_succ]; ring,
            Nat.mul_add_mod, show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ]; ring,
            Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
        · have hmul : (2 ^ (r + 1) : ZMod (4 * 2 ^ d)) * t = 2 * ((2 ^ r : ZMod (4 * 2 ^ d)) * t) := by
            rw [pow_succ]; ring
          rw [hmul]
          have h2kc : (2 : ZMod (4 * 2 ^ d)) * ((k / 2 : ℕ) : ZMod (4 * 2 ^ d)) = (k : ZMod (4 * 2 ^ d)) := by
            simpa [Nat.cast_mul] using congrArg (fun m : ℕ => (m : ZMod (4 * 2 ^ d))) h2k
          rcases hhit with h1 | h2 | h3 | h4
          · left; rw [h1, h2kc]
          · right; left; rw [h2, mul_neg, h2kc]
          · left; rw [h3, Nat.cast_add, mul_add, h2kc, h2h, add_zero]
          · right; left; rw [h4, mul_sub, h2h, zero_sub, h2kc]
      · have hokR := nodeOK_right h (by omega)
        obtain ⟨r, hrlt, hmod, hhit⟩ := treeExps_hit (j + 1) (k / 2 + 2 ^ d) hokR t hr
        have h2k : 2 * (k / 2) = k := by
          obtain ⟨_, q, hkq⟩ := h.2 (by omega)
          rw [show j + 2 - 1 = j + 1 by omega] at hkq
          rw [hkq, pow_succ, show 2 ^ j * 2 * (4 * q + 1) = 2 * (2 ^ j * (4 * q + 1)) by ring,
            Nat.mul_div_cancel_left _ (by norm_num)]
        have h2h : (2 : ZMod (4 * 2 ^ d)) * ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) = 0 := by
          have : ((2 * (2 * 2 ^ d) : ℕ) : ZMod (4 * 2 ^ d)) = 0 := by
            rw [show 2 * (2 * 2 ^ d) = 4 * 2 ^ d by ring]; exact ZMod.natCast_self _
          simpa [Nat.cast_mul] using this
        refine ⟨r + 1, by omega, ?_, ?_⟩
        · have heq : 2 ^ (r + 1) * t.val = 2 * (2 ^ r * t.val) := by rw [pow_succ]; ring
          rw [heq, show j + 2 - 1 = j + 1 by omega]
          have hmd : 2 ^ (j + 1) * ((2 ^ r * t.val) / 2 ^ (j + 1)) + 2 ^ j = 2 ^ r * t.val := by
            have := Nat.div_add_mod (2 ^ r * t.val) (2 ^ (j + 1))
            rw [hmod, Nat.add_sub_cancel] at this; exact this
          rw [← hmd, mul_add, show 2 * (2 ^ (j + 1) * ((2 ^ r * t.val) / 2 ^ (j + 1)))
            = 2 ^ (j + 2) * ((2 ^ r * t.val) / 2 ^ (j + 1)) by rw [pow_succ]; ring,
            Nat.mul_add_mod, show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ]; ring,
            Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
        · have hmul : (2 ^ (r + 1) : ZMod (4 * 2 ^ d)) * t = 2 * ((2 ^ r : ZMod (4 * 2 ^ d)) * t) := by
            rw [pow_succ]; ring
          rw [hmul]
          have h2kc : (2 : ZMod (4 * 2 ^ d)) * ((k / 2 + 2 ^ d : ℕ) : ZMod (4 * 2 ^ d))
              = ((k + 2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) := by
            have : 2 * (k / 2 + 2 ^ d) = k + 2 * 2 ^ d := by omega
            simpa [Nat.cast_mul] using congrArg (fun m : ℕ => (m : ZMod (4 * 2 ^ d))) this
          have hhh : ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) + ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) = 0 := by
            rw [← two_mul]; exact h2h
          rcases hhit with h1 | h2 | h3 | h4
          · right; right; left; rw [h1, h2kc]
          · right; right; right; rw [h2, mul_neg, h2kc, Nat.cast_add]; linear_combination -hhh
          · right; right; left; rw [h3, Nat.cast_add, mul_add, h2kc, h2h, add_zero]
          · right; right; right; rw [h4, mul_sub, h2h, zero_sub, h2kc, Nat.cast_add]; linear_combination -hhh

theorem mod_pow2_hit_unique {m a r1 r2 : ℕ}
    (h1 : (2 ^ r1 * a) % 2 ^ (m + 1) = 2 ^ m)
    (h2 : (2 ^ r2 * a) % 2 ^ (m + 1) = 2 ^ m) : r1 = r2 := by
  by_contra hne
  wlog hlt : r1 < r2 generalizing r1 r2
  · exact this h2 h1 (Ne.symm hne) (by omega)
  have hpow : 2 ^ r2 * a = 2 ^ (r2 - r1) * (2 ^ r1 * a) := by
    rw [← mul_assoc, ← pow_add, show r2 - r1 + r1 = r2 by omega]
  have hdvd : 2 ^ (m + 1) ∣ 2 ^ (r2 - r1) * (2 ^ r1 * a) := by
    have hmd : 2 ^ (m + 1) * ((2 ^ r1 * a) / 2 ^ (m + 1)) + 2 ^ m = 2 ^ r1 * a := by
      have := Nat.div_add_mod (2 ^ r1 * a) (2 ^ (m + 1))
      rwa [h1] at this
    rw [← hmd, mul_add]
    refine dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · rw [← pow_add]
      exact Nat.pow_dvd_pow 2 (by omega)
  rw [← hpow] at hdvd
  have := Nat.mod_eq_zero_of_dvd hdvd
  rw [h2] at this
  exact (by positivity : 0 < 2 ^ m).ne' this

theorem treeExps_children_disjoint {d j k : ℕ} (h : NodeOK d (j + 2) k) :
    Disjoint (blockExps d k) (treeExps d (j + 1) (k / 2)) ∧
    Disjoint (blockExps d k) (treeExps d (j + 1) (k / 2 + 2 ^ d)) ∧
    Disjoint (treeExps d (j + 1) (k / 2)) (treeExps d (j + 1) (k / 2 + 2 ^ d)) := by
  have hokL := nodeOK_left h (by omega)
  have hokR := nodeOK_right h (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro t hb hl
    have h1 := blockExps_val_mod h hb
    have h2 := treeExps_val_mod_ne_zero (j + 1) (k / 2) hokL t hl
    have : 2 ^ (j + 1) ∣ t.val := by
      have := Nat.div_add_mod t.val (2 ^ (j + 2))
      rw [h1] at this
      rw [← this]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _) (dvd_refl _)
    exact h2 (Nat.mod_eq_zero_of_dvd this)
  · rw [Finset.disjoint_left]
    intro t hb hr
    have h1 := blockExps_val_mod h hb
    have h2 := treeExps_val_mod_ne_zero (j + 1) (k / 2 + 2 ^ d) hokR t hr
    have : 2 ^ (j + 1) ∣ t.val := by
      have := Nat.div_add_mod t.val (2 ^ (j + 2))
      rw [h1] at this
      rw [← this]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _) (dvd_refl _)
    exact h2 (Nat.mod_eq_zero_of_dvd this)
  · rw [Finset.disjoint_left]
    intro t hl hr
    haveI : NeZero (4 * 2 ^ d) := ⟨by positivity⟩
    obtain ⟨r1, _, hm1, hh1⟩ := treeExps_hit (j + 1) (k / 2) hokL t hl
    obtain ⟨r2, _, hm2, hh2⟩ := treeExps_hit (j + 1) (k / 2 + 2 ^ d) hokR t hr
    have hreq : r1 = r2 := mod_pow2_hit_unique hm1 hm2
    subst hreq
    set u : ZMod (4 * 2 ^ d) := (2 : ZMod (4 * 2 ^ d)) * ((2 ^ r1 : ZMod (4 * 2 ^ d)) * t)
    have h2k : 2 * (k / 2) = k := by
      obtain ⟨_, q, hkq⟩ := h.2 (by omega)
      rw [show j + 2 - 1 = j + 1 by omega] at hkq
      rw [hkq, pow_succ, show 2 ^ j * 2 * (4 * q + 1) = 2 * (2 ^ j * (4 * q + 1)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have h2h : (2 : ZMod (4 * 2 ^ d)) * ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) = 0 := by
      have : ((2 * (2 * 2 ^ d) : ℕ) : ZMod (4 * 2 ^ d)) = 0 := by
        rw [show 2 * (2 * 2 ^ d) = 4 * 2 ^ d by ring]; exact ZMod.natCast_self _
      simpa [Nat.cast_mul] using this
    have hL : u = (k : ZMod (4 * 2 ^ d)) ∨ u = -(k : ZMod (4 * 2 ^ d)) := by
      dsimp [u]
      have h2kc : (2 : ZMod (4 * 2 ^ d)) * ((k / 2 : ℕ) : ZMod (4 * 2 ^ d)) = k := by
        simpa [Nat.cast_mul] using congrArg (fun m : ℕ => (m : ZMod (4 * 2 ^ d))) h2k
      rcases hh1 with h1 | h2 | h3 | h4
      · left; rw [h1, h2kc]
      · right; rw [h2, mul_neg, h2kc]
      · left; rw [h3, Nat.cast_add, mul_add, h2kc, h2h, add_zero]
      · right; rw [h4, mul_sub, h2h, zero_sub, h2kc]
    have hR : u = ((k + 2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d))
        ∨ u = ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) - k := by
      dsimp [u]
      have h2kc : (2 : ZMod (4 * 2 ^ d)) * ((k / 2 + 2 ^ d : ℕ) : ZMod (4 * 2 ^ d))
          = ((k + 2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) := by
        have : 2 * (k / 2 + 2 ^ d) = k + 2 * 2 ^ d := by omega
        simpa [Nat.cast_mul] using congrArg (fun m : ℕ => (m : ZMod (4 * 2 ^ d))) this
      have hhh : ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) + ((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) = 0 := by
        rw [← two_mul]; exact h2h
      rcases hh2 with h1 | h2 | h3 | h4
      · left; rw [h1, h2kc]
      · right; rw [h2, mul_neg, h2kc, Nat.cast_add]; linear_combination -hhh
      · left; rw [h3, Nat.cast_add, mul_add, h2kc, h2h, add_zero]
      · right; rw [h4, mul_sub, h2h, zero_sub, h2kc, Nat.cast_add]; linear_combination -hhh
    obtain ⟨_, d1, d2, d3, d4, _⟩ := blockExps_pair_distinct h
    rcases hL with hL | hL <;> rcases hR with hR | hR
    · exact d1 (hL.symm.trans hR)
    · exact d2 (hL.symm.trans hR)
    · exact d3 (hL.symm.trans hR)
    · exact d4 (hL.symm.trans hR)

/-! ## 4. Local selections, exact counting, and locator phase identities -/

/-- The six valid selections from a single 4-root block `{k, -k, k + s/2, s/2 - k}`,
tagged by their half-occupancy `e ∈ {0, 1, 2}`. -/
def blockChoices (d k : ℕ) : ℕ → Finset (Finset (ZMod (4 * 2 ^ d)))
  | 0 => {∅}
  | 1 =>
      let s := 4 * 2 ^ d
      let h : ℕ := 2 * 2 ^ d
      {{(k : ZMod s), ((k + h : ℕ) : ZMod s)},
       {-(k : ZMod s), (h : ZMod s) - k},
       {(k : ZMod s), (h : ZMod s) - k},
       {-(k : ZMod s), ((k + h : ℕ) : ZMod s)}}
  | 2 => {blockExps d k}
  | _ => ∅

theorem blockChoices_subset {d j k : ℕ} (h : NodeOK d (j + 1) k) {e : ℕ}
    {V : Finset (ZMod (4 * 2 ^ d))} (hV : V ∈ blockChoices d k e) :
    V ⊆ blockExps d k := by
  cases e with
  | zero => simp [blockChoices] at hV; subst hV; exact empty_subset _
  | succ e' =>
      cases e' with
      | zero =>
          simp only [blockChoices, mem_insert, mem_singleton] at hV
          rcases hV with rfl | rfl | rfl | rfl <;>
            intro x hx <;> simp only [blockExps, mem_insert, mem_singleton] at hx ⊢ <;> tauto
      | succ e'' =>
          cases e'' with
          | zero => simp [blockChoices] at hV; subst hV; exact Subset.refl _
          | succ _ => simp [blockChoices] at hV

theorem blockChoices_card_mem {d j k : ℕ} (h : NodeOK d (j + 1) k) {e : ℕ}
    {V : Finset (ZMod (4 * 2 ^ d))} (hV : V ∈ blockChoices d k e) :
    V.card = 2 * e := by
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := blockExps_pair_distinct h
  cases e with
  | zero => simp [blockChoices] at hV; subst hV; simp
  | succ e' =>
      cases e' with
      | zero =>
          simp only [blockChoices, mem_insert, mem_singleton] at hV
          rcases hV with rfl | rfl | rfl | rfl
          · exact card_pair d1
          · exact card_pair d4
          · exact card_pair d2
          · exact card_pair d3
      | succ e'' =>
          cases e'' with
          | zero =>
              simp [blockChoices] at hV; subst hV
              simp only [blockExps]
              rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0, d1, d2⟩),
                card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3, d4⟩),
                card_insert_of_notMem (by simp only [mem_singleton]; exact d5), card_singleton]
          | succ _ => simp [blockChoices] at hV

theorem blockChoices_count {d j k : ℕ} (h : NodeOK d (j + 1) k) (e : ℕ) :
    (blockChoices d k e).card = match e with | 0 => 1 | 1 => 4 | 2 => 1 | _ => 0 := by
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := blockExps_pair_distinct h
  have pair_ne : ∀ a b c : ZMod (4 * 2 ^ d), b ≠ c → a ≠ c → a ≠ b →
      ({a, b} : Finset _) ≠ {a, c} := by
    intro a b c hbc hac hab heq
    have : b ∈ ({a, c} : Finset _) := heq ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    exact this.elim hab.symm hbc
  have pair_ne' : ∀ a b c d' : ZMod (4 * 2 ^ d), a ≠ c → a ≠ d' →
      ({a, b} : Finset _) ≠ {c, d'} := by
    intro a b c d' hac had heq
    have : a ∈ ({c, d'} : Finset _) := heq ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    exact this.elim hac had
  cases e with
  | zero => simp [blockChoices]
  | succ e' =>
      cases e' with
      | zero =>
          simp only [blockChoices]
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp only [mem_singleton]; exact pair_ne' _ _ _ _ d0 d1
          · simp only [mem_insert, mem_singleton, not_or]
            refine ⟨pair_ne' _ _ _ _ d0.symm d4, ?_⟩
            intro heq
            exact pair_ne (-(k : ZMod (4 * 2 ^ d))) (((2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) - k)
              ((k + 2 * 2 ^ d : ℕ) : ZMod (4 * 2 ^ d)) d5.symm d3 d4 heq
          · simp only [mem_insert, mem_singleton, not_or]
            refine ⟨pair_ne' _ _ _ _ d0 d2, pair_ne _ _ _ d5 d2 d1, pair_ne' _ _ _ _ d0 d1⟩
      | succ e'' =>
          cases e'' with
          | zero => simp [blockChoices]
          | succ _ => simp [blockChoices]

/-- Valid selections in the subtree of depth `j` rooted at `k`, with path sum `v`
and half-size `m`. -/
def validSels (d : ℕ) : ℕ → ℕ → ℕ → ℕ → Finset (Finset (ZMod (4 * 2 ^ d)))
  | 0, _, 0, 0 => {∅}
  | 0, _, _, _ => ∅
  | j + 1, k, v, m =>
      (range 3).biUnion fun e =>
        if e ≤ v ∧ e ≤ m then
          (blockChoices d k e).biUnion fun V =>
            (range (m - e + 1)).biUnion fun mL =>
              (validSels d j (k / 2) (v - e) mL).biUnion fun L =>
                (validSels d j (k / 2 + 2 ^ d) (v - e) (m - e - mL)).image fun R =>
                  V ∪ L ∪ R
        else ∅

theorem validSels_subset_treeExps {d : ℕ} : ∀ j k v m {U},
    U ∈ validSels d j k v m → U ⊆ treeExps d j k
  | 0, _, 0, 0, _, hU => by simp [validSels] at hU; subst hU; exact empty_subset _
  | 0, _, _ + 1, _, _, hU => by simp [validSels] at hU
  | 0, _, 0, _ + 1, _, hU => by simp [validSels] at hU
  | j + 1, k, v, m, U, hU => by
      simp only [validSels, mem_biUnion, mem_range] at hU
      obtain ⟨e, _, hev⟩ := hU
      split_ifs at hev with hcond
      · simp only [mem_biUnion, mem_range, mem_image] at hev
        obtain ⟨V, hV, mL, _, L, hL, R, hR, rfl⟩ := hev
        have hVb : V ⊆ blockExps d k := by
          cases e with
          | zero => simp [blockChoices] at hV; subst hV; exact empty_subset _
          | succ e' =>
              cases e' with
              | zero =>
                  simp only [blockChoices, mem_insert, mem_singleton] at hV
                  rcases hV with rfl | rfl | rfl | rfl <;>
                    intro x hx <;> simp only [blockExps, mem_insert, mem_singleton] at hx ⊢ <;> tauto
              | succ e'' =>
                  cases e'' with
                  | zero => simp [blockChoices] at hV; subst hV; exact Subset.refl _
                  | succ _ => simp [blockChoices] at hV
        have hLt := validSels_subset_treeExps j (k / 2) (v - e) mL hL
        have hRt := validSels_subset_treeExps j (k / 2 + 2 ^ d) (v - e) (m - e - mL) hR
        intro x hx
        simp only [treeExps, mem_union] at hx ⊢
        rcases hx with (h1 | h2) | h3
        · left; left; exact hVb h1
        · left; right; exact hLt h2
        · right; exact hRt h3
      · simp at hev

theorem validSels_card_eq {d : ℕ} : ∀ j k v m, NodeOK d j k → ∀ {U},
    U ∈ validSels d j k v m → U.card = 2 * m
  | 0, _, 0, 0, _, _, hU => by simp [validSels] at hU; subst hU; simp
  | 0, _, _ + 1, _, _, _, hU => by simp [validSels] at hU
  | 0, _, 0, _ + 1, _, _, hU => by simp [validSels] at hU
  | 1, k, v, m, hok, U, hU => by
      simp only [validSels, mem_biUnion, mem_range] at hU
      obtain ⟨e, _, hev⟩ := hU
      split_ifs at hev with hcond
      · simp only [mem_biUnion, mem_range, mem_image] at hev
        obtain ⟨V, hV, mL, _, L, hL, R, hR, rfl⟩ := hev
        have hmL0 : mL = 0 := by
          cases mL with
          | zero => rfl
          | succ _ => cases hve : v - e <;> simp [hve, validSels] at hL
        have hmR0 : m - e - mL = 0 := by
          cases hrm : m - e - mL with
          | zero => rfl
          | succ _ => cases hve : v - e <;> simp [hve, hrm, validSels] at hR
        have hLe : L = ∅ := by
          subst hmL0; cases hve : v - e <;> simp [hve, validSels] at hL; exact hL
        have hRe : R = ∅ := by
          rw [hmR0] at hR; cases hve : v - e <;> simp [hve, validSels] at hR; exact hR
        subst hLe; subst hRe
        simp only [union_empty, blockChoices_card_mem hok hV]
        omega
      · simp at hev
  | j' + 2, k, v, m, hok, U, hU => by
      rw [validSels, mem_biUnion] at hU
      obtain ⟨e, he_rng, hev⟩ := hU
      split_ifs at hev with hcond
      · simp only [mem_biUnion, mem_range, mem_image] at hev
        obtain ⟨V, hV, mL, _, L, hL, R, hR, rfl⟩ := hev
        obtain ⟨dBL, dBR, dLR⟩ := treeExps_children_disjoint hok
        have hVb := blockChoices_subset hok hV
        have hLt := validSels_subset_treeExps (j' + 1) (k / 2) (v - e) mL hL
        have hRt := validSels_subset_treeExps (j' + 1) (k / 2 + 2 ^ d) (v - e) (m - e - mL) hR
        rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hR => by
              rcases mem_union.mp hx with hV' | hL'
              · exact Finset.disjoint_left.mp dBR (hVb hV') (hRt hR)
              · exact Finset.disjoint_left.mp dLR (hLt hL') (hRt hR)),
          card_union_of_disjoint (Finset.disjoint_left.mpr fun x hV' hL' =>
            Finset.disjoint_left.mp dBL (hVb hV') (hLt hL')),
          blockChoices_card_mem hok hV,
          validSels_card_eq (j' + 1) (k / 2) (v - e) mL (nodeOK_left hok (by omega)) hL,
          validSels_card_eq (j' + 1) (k / 2 + 2 ^ d) (v - e) (m - e - mL)
            (nodeOK_right hok (by omega)) hR]
        omega
      · simp at hev

/-- Exact count: `|validSels d j k v m| = [Z^m] P_j(v; Z)`. -/
theorem card_validSels {d : ℕ} : ∀ j k v m, NodeOK d j k →
    (validSels d j k v m).card = (P j v).coeff m
  | 0, _, 0, 0, _ => by simp [validSels, P]
  | 0, _, 0, m + 1, _ => by simp [validSels, P, Polynomial.coeff_one]
  | 0, _, v + 1, _, _ => by simp [validSels, P]
  | j + 1, k, v, m, hok => by
      have huniq : ∀ {e1 e2 V1 V2 mL1 mL2 L1 L2 R1 R2},
          V1 ∈ blockChoices d k e1 → V2 ∈ blockChoices d k e2 →
          L1 ∈ validSels d j (k / 2) (v - e1) mL1 →
          L2 ∈ validSels d j (k / 2) (v - e2) mL2 →
          R1 ∈ validSels d j (k / 2 + 2 ^ d) (v - e1) (m - e1 - mL1) →
          R2 ∈ validSels d j (k / 2 + 2 ^ d) (v - e2) (m - e2 - mL2) →
          V1 ∪ L1 ∪ R1 = V2 ∪ L2 ∪ R2 →
          e1 = e2 ∧ V1 = V2 ∧ mL1 = mL2 ∧ L1 = L2 ∧ R1 = R2 := by
        intro e1 e2 V1 V2 mL1 mL2 L1 L2 R1 R2 hV1 hV2 hL1 hL2 hR1 hR2 heq
        have hVb1 := blockChoices_subset hok hV1
        have hVb2 := blockChoices_subset hok hV2
        have hLb1 := validSels_subset_treeExps j (k / 2) (v - e1) mL1 hL1
        have hLb2 := validSels_subset_treeExps j (k / 2) (v - e2) mL2 hL2
        have hRb1 := validSels_subset_treeExps j (k / 2 + 2 ^ d) (v - e1) (m - e1 - mL1) hR1
        have hRb2 := validSels_subset_treeExps j (k / 2 + 2 ^ d) (v - e2) (m - e2 - mL2) hR2
        have hparts : V1 = V2 ∧ L1 = L2 ∧ R1 = R2 := by
          cases j with
          | zero =>
              simp only [treeExps, Finset.subset_empty] at hLb1 hLb2 hRb1 hRb2
              subst hLb1; subst hLb2; subst hRb1; subst hRb2
              simp only [union_empty] at heq
              exact ⟨heq, rfl, rfl⟩
          | succ j' =>
              obtain ⟨dBL, dBR, dLR⟩ := treeExps_children_disjoint hok
              have iB : ∀ V L R, V ⊆ blockExps d k →
                  L ⊆ treeExps d (j' + 1) (k / 2) →
                  R ⊆ treeExps d (j' + 1) (k / 2 + 2 ^ d) →
                  (V ∪ L ∪ R) ∩ blockExps d k = V := by
                intro V L R hV hL hR
                ext x; simp only [mem_inter, mem_union]
                constructor
                · rintro ⟨(hx | hx) | hx, hxb⟩
                  · exact hx
                  · exact absurd hxb (Finset.disjoint_left.mp dBL.symm (hL hx))
                  · exact absurd hxb (Finset.disjoint_left.mp dBR.symm (hR hx))
                · intro hx; exact ⟨Or.inl (Or.inl hx), hV hx⟩
              have iL : ∀ V L R, V ⊆ blockExps d k →
                  L ⊆ treeExps d (j' + 1) (k / 2) →
                  R ⊆ treeExps d (j' + 1) (k / 2 + 2 ^ d) →
                  (V ∪ L ∪ R) ∩ treeExps d (j' + 1) (k / 2) = L := by
                intro V L R hV hL hR
                ext x; simp only [mem_inter, mem_union]
                constructor
                · rintro ⟨(hx | hx) | hx, hxl⟩
                  · exact absurd hxl (Finset.disjoint_left.mp dBL (hV hx))
                  · exact hx
                  · exact absurd hxl (Finset.disjoint_left.mp dLR.symm (hR hx))
                · intro hx; exact ⟨Or.inl (Or.inr hx), hL hx⟩
              have iR : ∀ V L R, V ⊆ blockExps d k →
                  L ⊆ treeExps d (j' + 1) (k / 2) →
                  R ⊆ treeExps d (j' + 1) (k / 2 + 2 ^ d) →
                  (V ∪ L ∪ R) ∩ treeExps d (j' + 1) (k / 2 + 2 ^ d) = R := by
                intro V L R hV hL hR
                ext x; simp only [mem_inter, mem_union]
                constructor
                · rintro ⟨(hx | hx) | hx, hxr⟩
                  · exact absurd hxr (Finset.disjoint_left.mp dBR (hV hx))
                  · exact absurd hxr (Finset.disjoint_left.mp dLR (hL hx))
                  · exact hx
                · intro hx; exact ⟨Or.inr hx, hR hx⟩
              exact ⟨by rw [← iB V1 L1 R1 hVb1 hLb1 hRb1, heq, iB V2 L2 R2 hVb2 hLb2 hRb2],
                by rw [← iL V1 L1 R1 hVb1 hLb1 hRb1, heq, iL V2 L2 R2 hVb2 hLb2 hRb2],
                by rw [← iR V1 L1 R1 hVb1 hLb1 hRb1, heq, iR V2 L2 R2 hVb2 hLb2 hRb2]⟩
        obtain ⟨hVeq, hLeq, hReq⟩ := hparts
        have heq_e : e1 = e2 := by
          have c1 := blockChoices_card_mem hok hV1
          have c2 := blockChoices_card_mem hok hV2
          rw [hVeq] at c1; omega
        have heq_mL : mL1 = mL2 := by
          cases j with
          | zero =>
              have c1 : mL1 = 0 := by
                cases mL1 with | zero => rfl | succ _ => cases hv : v - e1 <;> simp [hv, validSels] at hL1
              have c2 : mL2 = 0 := by
                cases mL2 with | zero => rfl | succ _ => cases hv : v - e2 <;> simp [hv, validSels] at hL2
              rw [c1, c2]
          | succ j' =>
              have c1 := validSels_card_eq (j' + 1) (k / 2) (v - e1) mL1 (nodeOK_left hok (by omega)) hL1
              have c2 := validSels_card_eq (j' + 1) (k / 2) (v - e2) mL2 (nodeOK_left hok (by omega)) hL2
              rw [hLeq] at c1; omega
        exact ⟨heq_e, hVeq, heq_mL, hLeq, hReq⟩
      have hterm : ∀ e ∈ range 3,
          ((if e ≤ v ∧ e ≤ m then
              (blockChoices d k e).biUnion fun V =>
                (range (m - e + 1)).biUnion fun mL =>
                  (validSels d j (k / 2) (v - e) mL).biUnion fun L =>
                    (validSels d j (k / 2 + 2 ^ d) (v - e) (m - e - mL)).image fun R =>
                      V ∪ L ∪ R
            else ∅) : Finset (Finset (ZMod (4 * 2 ^ d)))).card
          = if e ≤ v ∧ e ≤ m then (blockChoices d k e).card * (P j (v - e) ^ 2).coeff (m - e)
            else 0 := by
        intro e _
        split_ifs with hcond
        · rw [card_biUnion]
          · have hinner : ∀ V ∈ blockChoices d k e,
                ((range (m - e + 1)).biUnion fun mL =>
                  (validSels d j (k / 2) (v - e) mL).biUnion fun L =>
                    (validSels d j (k / 2 + 2 ^ d) (v - e) (m - e - mL)).image fun R =>
                      V ∪ L ∪ R).card = (P j (v - e) ^ 2).coeff (m - e) := by
              intro V hV
              rw [card_biUnion]
              · have hmul : ∑ mL ∈ range (m - e + 1),
                    ((validSels d j (k / 2) (v - e) mL).biUnion fun L =>
                      (validSels d j (k / 2 + 2 ^ d) (v - e) (m - e - mL)).image fun R =>
                        V ∪ L ∪ R).card
                    = ∑ mL ∈ range (m - e + 1),
                        (P j (v - e)).coeff mL * (P j (v - e)).coeff (m - e - mL) := by
                  refine Finset.sum_congr rfl fun mL _ => ?_
                  rw [card_biUnion]
                  · have hcardL : ∀ L ∈ validSels d j (k / 2) (v - e) mL,
                        ((validSels d j (k / 2 + 2 ^ d) (v - e) (m - e - mL)).image fun R =>
                          V ∪ L ∪ R).card = (P j (v - e)).coeff (m - e - mL) := by
                      intro L hL
                      rw [card_image_of_injOn]
                      · cases j with
                        | zero =>
                            cases hv : v - e with
                            | zero =>
                                cases hm : m - e - mL with
                                | zero => simp [validSels, P]
                                | succ _ => simp [validSels, P, Polynomial.coeff_one]
                            | succ _ => simp [validSels, P]
                        | succ j' =>
                            exact card_validSels (j' + 1) (k / 2 + 2 ^ d) (v - e) (m - e - mL)
                              (nodeOK_right hok (by omega))
                      · intro R1 hR1 R2 hR2 heq
                        exact (huniq hV hV hL hL hR1 hR2 heq).2.2.2.2
                    rw [Finset.sum_congr rfl hcardL, Finset.sum_const, smul_eq_mul]
                    congr 1
                    cases j with
                    | zero =>
                        cases hv : v - e with
                        | zero =>
                            cases mL with
                            | zero => simp [validSels, P]
                            | succ _ => simp [validSels, P, Polynomial.coeff_one]
                        | succ _ => simp [validSels, P]
                    | succ j' =>
                        exact card_validSels (j' + 1) (k / 2) (v - e) mL (nodeOK_left hok (by omega))
                  · intro L1 hL1 L2 hL2 hne
                    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
                    intro U hU1 hU2
                    simp only [mem_image] at hU1 hU2
                    obtain ⟨R1, hR1, rfl⟩ := hU1
                    obtain ⟨R2, hR2, heq⟩ := hU2
                    exact hne (huniq hV hV hL1 hL2 hR1 hR2 heq.symm).2.2.2.1
                rw [hmul, pow_two, Polynomial.coeff_mul,
                  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
              · intro mL1 _ mL2 _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro U hU1 hU2
                simp only [mem_biUnion, mem_image] at hU1 hU2
                obtain ⟨L1, hL1, R1, hR1, rfl⟩ := hU1
                obtain ⟨L2, hL2, R2, hR2, heq⟩ := hU2
                exact hne (huniq hV hV hL1 hL2 hR1 hR2 heq.symm).2.2.1
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
          · intro V1 hV1 V2 hV2 hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro U hU1 hU2
            simp only [mem_biUnion, mem_range, mem_image] at hU1 hU2
            obtain ⟨mL1, _, L1, hL1, R1, hR1, rfl⟩ := hU1
            obtain ⟨mL2, _, L2, hL2, R2, hR2, heq⟩ := hU2
            exact hne (huniq hV1 hV2 hL1 hL2 hR1 hR2 heq.symm).2.1
        · simp
      rw [validSels, card_biUnion]
      · rw [Finset.sum_congr rfl hterm, show range 3 = {0, 1, 2} by decide,
          sum_insert (by decide), sum_insert (by decide), sum_singleton,
          blockChoices_count hok 0, blockChoices_count hok 1, blockChoices_count hok 2]
        simp only [P, Polynomial.coeff_add]
        have h0 : (if 0 ≤ v ∧ 0 ≤ m then 1 * (P j (v - 0) ^ 2).coeff (m - 0) else 0)
            = (P j v ^ 2).coeff m := by simp
        have h1 : (if 1 ≤ v ∧ 1 ≤ m then 4 * (P j (v - 1) ^ 2).coeff (m - 1) else 0)
            = (if 1 ≤ v then Polynomial.C 4 * X * P j (v - 1) ^ 2 else 0).coeff m := by
          by_cases hv : 1 ≤ v
          · rw [ite_eq_left hv,
              show Polynomial.C 4 * X * P j (v - 1) ^ 2 =
                Polynomial.C 4 * (X * P j (v - 1) ^ 2) by ring,
              Polynomial.coeff_C_mul]
            cases m with
            | zero => simp [hv]
            | succ m' => simp [hv, Polynomial.coeff_X_mul]
          · simp [hv]
        have h2 : (if 2 ≤ v ∧ 2 ≤ m then 1 * (P j (v - 2) ^ 2).coeff (m - 2) else 0)
            = (if 2 ≤ v then X ^ 2 * P j (v - 2) ^ 2 else 0).coeff m := by
          by_cases hv : 2 ≤ v
          · rw [ite_eq_left hv, Polynomial.coeff_X_pow_mul']
            by_cases hm : 2 ≤ m <;> simp [hv, hm]
          · simp [hv]
        rw [h0, h1, h2]; ring
      · intro e1 _ e2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro U hU1 hU2
        split_ifs at hU1 hU2 with c1 c2
        · simp only [mem_biUnion, mem_range, mem_image] at hU1 hU2
          obtain ⟨V1, hV1, mL1, _, L1, hL1, R1, hR1, rfl⟩ := hU1
          obtain ⟨V2, hV2, mL2, _, L2, hL2, R2, hR2, heq⟩ := hU2
          exact hne (huniq hV1 hV2 hL1 hL2 hR1 hR2 heq.symm).1
        · simp at hU2
        · simp at hU1
        · simp at hU1

/-- The monic locator polynomial `L_U(Y) = ∏_{t ∈ U} (Y - ζ^(t.val))`. -/
noncomputable def locZ {F : Type*} [Field F] {s : ℕ} (ζ : F) (U : Finset (ZMod s)) : F[X] :=
  ∏ t ∈ U, (X - Polynomial.C (ζ ^ t.val))

theorem locZ_monic {F : Type*} [Field F] {s : ℕ} (ζ : F) (U : Finset (ZMod s)) :
    (locZ ζ U).IsMonicOfDegree U.card := by
  unfold locZ
  exact ⟨by simpa using natDegree_finsetProd_X_sub_C_eq_card U (fun t : ZMod s => ζ ^ t.val),
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)⟩

theorem locZ_eval {F : Type*} [Field F] {s : ℕ} (ζ : F) (U : Finset (ZMod s)) (y : F) :
    (locZ ζ U).eval y = ∏ t ∈ U, (y - ζ ^ t.val) := by
  simp [locZ, eval_prod]

theorem locZ_union {F : Type*} [Field F] {s : ℕ} (ζ : F) {A B : Finset (ZMod s)}
    (h : Disjoint A B) (y : F) :
    (locZ ζ (A ∪ B)).eval y = (locZ ζ A).eval y * (locZ ζ B).eval y := by
  simp [locZ_eval, prod_union h]

theorem zpow_val_eq {F : Type*} [Field F] {s : ℕ} (hs : 0 < s) {ζ : F}
    (hζ : IsPrimitiveRoot ζ s) (a : ℕ) : ζ ^ ((a : ZMod s).val) = ζ ^ a := by
  haveI : NeZero s := ⟨hs.ne'⟩
  rw [ZMod.val_natCast]
  calc ζ ^ (a % s) = 1 * ζ ^ (a % s) := (one_mul _).symm
    _ = (ζ ^ s) ^ (a / s) * ζ ^ (a % s) := by rw [hζ.pow_eq_one, one_pow]
    _ = ζ ^ (s * (a / s) + a % s) := by rw [← pow_mul, ← pow_add]
    _ = ζ ^ a := by rw [Nat.div_add_mod]

theorem zpow_neg_val {F : Type*} [Field F] {s : ℕ} (hs : 0 < s) {ζ : F}
    (hζ : IsPrimitiveRoot ζ s) (a : ℕ) : ζ ^ ((-(a : ZMod s)).val) = (ζ ^ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add]
  haveI : NeZero s := ⟨hs.ne'⟩
  have hdvd : s ∣ ((-(a : ZMod s)).val + a) := by
    have : (((-(a : ZMod s)).val + a : ℕ) : ZMod s) = 0 := by
      push_cast [ZMod.natCast_zmod_val]; simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, pow_mul, hζ.pow_eq_one, one_pow]

/-- Locator phase identity for one 4-root block selection. -/
theorem blockChoices_phase {F : Type*} [Field F] {d j k : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (4 * 2 ^ d)) (hok : NodeOK d (j + 1) k) {e : ℕ}
    {V : Finset (ZMod (4 * 2 ^ d))} (hV : V ∈ blockChoices d k e) :
    ∃ (lam : ZMod (4 * 2 ^ d)) (sig : Bool),
      (locZ ζ V).eval 1 = ζ ^ lam.val * (1 - ζ ^ (2 * k)) ^ e ∧
      (locZ ζ V).eval (-1) = (if sig then (-1 : F) else 1) * (locZ ζ V).eval 1 ∧
      (locZ ζ V).eval 0 = (ζ ^ lam.val) ^ 2 * (-(ζ ^ (2 * k))) ^ e := by
  set s := 4 * 2 ^ d with hsdef
  have hs : 0 < s := by positivity
  have hhalf : ζ ^ (2 * 2 ^ d) = -1 := by
    have h1 : ζ ^ (2 * 2 ^ d) * ζ ^ (2 * 2 ^ d) = 1 := by
      rw [← pow_add, show 2 * 2 ^ d + 2 * 2 ^ d = s by rw [hsdef]; ring, hζ.pow_eq_one]
    have h2 : ζ ^ (2 * 2 ^ d) ≠ 1 :=
      hζ.pow_ne_one_of_pos_of_lt (by positivity) (by rw [hsdef]; omega)
    exact (mul_self_eq_one_iff.mp h1).resolve_left h2
  have hne : ζ ≠ 0 := hζ.ne_zero hs.ne'
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := blockExps_pair_distinct hok
  have hx_ne : ζ ^ k ≠ 0 := pow_ne_zero _ hne
  have hdiff : ∀ a b : ℕ, (a : ZMod s) = (b : ZMod s) → ζ ^ a = ζ ^ b := by
    intro a b hab; rw [← zpow_val_eq hs hζ a, ← zpow_val_eq hs hζ b, hab]
  have h_kp : ζ ^ (((k + 2 * 2 ^ d : ℕ) : ZMod s).val) = -(ζ ^ k) := by
    rw [zpow_val_eq hs hζ, pow_add, hhalf]; ring
  have h_nk : ζ ^ ((-(k : ZMod s)).val) = (ζ ^ k)⁻¹ := zpow_neg_val hs hζ k
  have h_mk : ζ ^ ((((2 * 2 ^ d : ℕ) : ZMod s) - k).val) = -(ζ ^ k)⁻¹ := by
    haveI : NeZero s := ⟨hs.ne'⟩
    have := hdiff ((((2 * 2 ^ d : ℕ) : ZMod s) - k).val) (2 * 2 ^ d + (-(k : ZMod s)).val)
      (by push_cast [ZMod.natCast_zmod_val]; ring)
    rw [this, pow_add, hhalf, h_nk]; ring
  have h_k : ζ ^ (((k : ZMod s)).val) = ζ ^ k := zpow_val_eq hs hζ k
  have hsq : ζ ^ (2 * k) = (ζ ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  have hlam_inv : ζ ^ ((((2 * 2 ^ d : ℕ) : ZMod s) - ((2 * k : ℕ) : ZMod s)).val)
      = -((ζ ^ k) ^ 2)⁻¹ := by
    haveI : NeZero s := ⟨hs.ne'⟩
    have := hdiff ((((2 * 2 ^ d : ℕ) : ZMod s) - ((2 * k : ℕ) : ZMod s)).val)
      (2 * 2 ^ d + (-(2 * k : ℕ) : ZMod s).val)
      (by push_cast [ZMod.natCast_zmod_val]; ring)
    rw [this, pow_add, hhalf, zpow_neg_val hs hζ (2 * k), hsq]; ring
  cases e with
  | zero =>
      simp only [blockChoices, mem_singleton] at hV; subst hV
      exact ⟨0, false, by simp [locZ_eval], by simp [locZ_eval], by simp [locZ_eval]⟩
  | succ e' =>
      cases e' with
      | zero =>
          simp only [blockChoices, mem_insert, mem_singleton] at hV
          rcases hV with rfl | rfl | rfl | rfl
          · refine ⟨0, false, ?_, ?_, ?_⟩
            · rw [locZ_eval, prod_pair d1, h_k, h_kp, hsq]; simp only [ZMod.val_zero, pow_zero, one_mul]; rw [pow_one]; ring
            · rw [locZ_eval, locZ_eval, prod_pair d1, prod_pair d1, h_k, h_kp]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; ring
            · rw [locZ_eval, prod_pair d1, h_k, h_kp, hsq]; simp only [ZMod.val_zero, pow_zero, one_pow, one_mul]; rw [pow_one]; ring
          · refine ⟨((2 * 2 ^ d : ℕ) : ZMod s) - ((2 * k : ℕ) : ZMod s), false, ?_, ?_, ?_⟩
            · rw [locZ_eval, prod_pair d4, h_nk, h_mk, hlam_inv, hsq, pow_one]; field_simp [hx_ne]; ring
            · rw [locZ_eval, locZ_eval, prod_pair d4, prod_pair d4, h_nk, h_mk]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; ring
            · rw [locZ_eval, prod_pair d4, h_nk, h_mk, hlam_inv, hsq, pow_one]; field_simp [hx_ne]; ring
          · refine ⟨-(k : ZMod s), true, ?_, ?_, ?_⟩
            · rw [locZ_eval, prod_pair d2, h_k, h_mk, h_nk, hsq, pow_one]; field_simp [hx_ne]; ring
            · rw [locZ_eval, locZ_eval, prod_pair d2, prod_pair d2, h_k, h_mk]; simp only [↓reduceIte]; field_simp [hx_ne]; ring
            · rw [locZ_eval, prod_pair d2, h_k, h_mk, h_nk, hsq, pow_one]; field_simp [hx_ne]; ring
          · refine ⟨((2 * 2 ^ d : ℕ) : ZMod s) - (k : ZMod s), true, ?_, ?_, ?_⟩
            · rw [locZ_eval, prod_pair d3, h_nk, h_kp, h_mk, hsq, pow_one]; field_simp [hx_ne]; ring
            · rw [locZ_eval, locZ_eval, prod_pair d3, prod_pair d3, h_nk, h_kp]; simp only [↓reduceIte]; field_simp [hx_ne]; ring
            · rw [locZ_eval, prod_pair d3, h_nk, h_kp, h_mk, hsq, pow_one]; field_simp [hx_ne]; ring
      | succ e'' =>
          cases e'' with
          | zero =>
              simp only [blockChoices, mem_singleton] at hV; subst hV
              have hprod : ∀ y : F, (locZ ζ (blockExps d k)).eval y
                  = (y - ζ ^ k) * (y - (ζ ^ k)⁻¹) * (y + ζ ^ k) * (y + (ζ ^ k)⁻¹) := by
                intro y
                simp only [locZ_eval, blockExps]
                rw [prod_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0, d1, d2⟩),
                  prod_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3, d4⟩),
                  prod_insert (by simp only [mem_singleton]; exact d5),
                  prod_singleton, h_k, h_nk, h_kp, h_mk]
                ring
              refine ⟨((2 * 2 ^ d : ℕ) : ZMod s) - ((2 * k : ℕ) : ZMod s), false, ?_, ?_, ?_⟩
              · rw [hprod, hlam_inv, hsq]; field_simp; ring
              · rw [hprod, hprod]; simp; ring
              · rw [hprod, hlam_inv, hsq]; field_simp; ring
          | succ _ => simp [blockChoices] at hV

/-- Simultaneous phase identity on the entire depth-`j` subtree rooted at `k`. -/
theorem validSels_phase {F : Type*} [Field F] {d : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (4 * 2 ^ d)) : ∀ j k v m, NodeOK d j k →
    ∀ {U}, U ∈ validSels d j k v m →
    ∃ (lam : ZMod (4 * 2 ^ d)) (sig : Bool),
      (locZ ζ U).eval 1 = ζ ^ lam.val * (1 - ζ ^ (2 * k)) ^ v ∧
      (locZ ζ U).eval (-1) = (if sig then (-1 : F) else 1) * (locZ ζ U).eval 1 ∧
      (locZ ζ U).eval 0 = (ζ ^ lam.val) ^ 2 * (-(ζ ^ (2 * k))) ^ v
  | 0, _, 0, 0, _, _, hU => by
      simp [validSels] at hU; subst hU
      exact ⟨0, false, by simp [locZ_eval], by simp [locZ_eval], by simp [locZ_eval]⟩
  | 0, _, _ + 1, _, _, _, hU => by simp [validSels] at hU
  | 0, _, 0, _ + 1, _, _, hU => by simp [validSels] at hU
  | j + 1, k, v, m, hok, U, hU => by
      set s := 4 * 2 ^ d with hsdef
      have hs : 0 < s := by positivity
      simp only [validSels, mem_biUnion, mem_range] at hU
      obtain ⟨e, _, hev⟩ := hU
      split_ifs at hev with hcond
      · simp only [mem_biUnion, mem_range, mem_image] at hev
        obtain ⟨V, hV, mL, _, L, hL, R, hR, rfl⟩ := hev
        obtain ⟨lV, sV, hV1, hVm, hV0⟩ := blockChoices_phase hζ hok hV
        have hmul_z : ∀ a b : ZMod s, ζ ^ a.val * ζ ^ b.val = ζ ^ (a + b).val := by
          intro a b
          haveI : NeZero s := ⟨hs.ne'⟩
          rw [← pow_add, ← zpow_val_eq hs hζ (a.val + b.val)]
          congr 2; push_cast [ZMod.natCast_zmod_val]; rfl
        cases j with
        | zero =>
            have hLe : L = ∅ := by
              cases hve : v - e with
              | zero =>
                  cases mL with
                  | zero => simp [hve, validSels] at hL; exact hL
                  | succ _ => simp [hve, validSels] at hL
              | succ _ => simp [hve, validSels] at hL
            have hRe : R = ∅ := by
              cases hve : v - e with
              | zero =>
                  cases hm : m - e - mL with
                  | zero => simp [hve, hm, validSels] at hR; exact hR
                  | succ _ => simp [hve, hm, validSels] at hR
              | succ _ => simp [hve, validSels] at hR
            have hve0 : v = e := by
              by_contra hne
              obtain ⟨t, ht⟩ : ∃ t, v - e = t + 1 := ⟨v - e - 1, by omega⟩
              rw [ht] at hL; simp [validSels] at hL
            subst hLe; subst hRe; subst hve0
            simpa only [union_empty] using ⟨lV, sV, hV1, hVm, hV0⟩
        | succ j' =>
            have hokL := nodeOK_left hok (by omega)
            have hokR := nodeOK_right hok (by omega)
            obtain ⟨lL, sL, hL1, hLm, hL0⟩ :=
              validSels_phase hζ (j' + 1) (k / 2) (v - e) mL hokL hL
            obtain ⟨lR, sR, hR1, hRm, hR0⟩ :=
              validSels_phase hζ (j' + 1) (k / 2 + 2 ^ d) (v - e) (m - e - mL) hokR hR
            obtain ⟨dBL, dBR, dLR⟩ := treeExps_children_disjoint hok
            have hVb := blockChoices_subset hok hV
            have hLt := validSels_subset_treeExps (j' + 1) (k / 2) (v - e) mL hL
            have hRt := validSels_subset_treeExps (j' + 1) (k / 2 + 2 ^ d) (v - e) (m - e - mL) hR
            have hsplit : ∀ y : F, (locZ ζ (V ∪ L ∪ R)).eval y
                = (locZ ζ V).eval y * (locZ ζ L).eval y * (locZ ζ R).eval y := by
              intro y
              rw [locZ_union ζ (Finset.disjoint_left.mpr fun x hx hR => by
                    rcases mem_union.mp hx with hV' | hL'
                    · exact Finset.disjoint_left.mp dBR (hVb hV') (hRt hR)
                    · exact Finset.disjoint_left.mp dLR (hLt hL') (hRt hR)),
                locZ_union ζ (Finset.disjoint_left.mpr fun x hV' hL' =>
                  Finset.disjoint_left.mp dBL (hVb hV') (hLt hL'))]
            have h2k : 2 * (k / 2) = k := by
              obtain ⟨_, q, hkq⟩ := hok.2 (by omega)
              rw [show j' + 1 + 1 - 1 = j' + 1 by omega] at hkq
              rw [hkq, pow_succ, show 2 ^ j' * 2 * (4 * q + 1) = 2 * (2 ^ j' * (4 * q + 1)) by ring,
                Nat.mul_div_cancel_left _ (by norm_num)]
            have h2kR : ζ ^ (2 * (k / 2 + 2 ^ d)) = -(ζ ^ k) := by
              have hhalf : ζ ^ (2 * 2 ^ d) = -1 := by
                have h1 : ζ ^ (2 * 2 ^ d) * ζ ^ (2 * 2 ^ d) = 1 := by
                  rw [← pow_add, show 2 * 2 ^ d + 2 * 2 ^ d = s by rw [hsdef]; ring, hζ.pow_eq_one]
                have h2 : ζ ^ (2 * 2 ^ d) ≠ 1 :=
                  hζ.pow_ne_one_of_pos_of_lt (by positivity) (by rw [hsdef]; omega)
                exact (mul_self_eq_one_iff.mp h1).resolve_left h2
              rw [show 2 * (k / 2 + 2 ^ d) = k + 2 * 2 ^ d by omega, pow_add, hhalf]; ring
            have htelescope1 : (1 - ζ ^ (2 * (k / 2))) * (1 - ζ ^ (2 * (k / 2 + 2 ^ d)))
                = 1 - ζ ^ (2 * k) := by
              rw [h2k, h2kR, show 2 * k = k + k by ring, pow_add]; ring
            have htelescope0 : (-(ζ ^ (2 * (k / 2)))) * (-(ζ ^ (2 * (k / 2 + 2 ^ d))))
                = -(ζ ^ (2 * k)) := by
              rw [h2k, h2kR, show 2 * k = k + k by ring, pow_add]; ring
            have hsign : (if sV then (-1 : F) else 1) * (if sL then -1 else 1)
                * (if sR then -1 else 1) = if xor (xor sV sL) sR then -1 else 1 := by
              cases sV <;> cases sL <;> cases sR <;> norm_num
            refine ⟨lV + lL + lR, xor (xor sV sL) sR, ?_, ?_, ?_⟩
            · rw [hsplit 1, hV1, hL1, hR1]
              have : (1 - ζ ^ (2 * (k / 2))) ^ (v - e) * (1 - ζ ^ (2 * (k / 2 + 2 ^ d))) ^ (v - e)
                  = (1 - ζ ^ (2 * k)) ^ (v - e) := by rw [← mul_pow, htelescope1]
              have hlam : ζ ^ lV.val * ζ ^ lL.val * ζ ^ lR.val = ζ ^ (lV + lL + lR).val := by
                rw [hmul_z, hmul_z]
              calc ζ ^ lV.val * (1 - ζ ^ (2 * k)) ^ e
                    * (ζ ^ lL.val * (1 - ζ ^ (2 * (k / 2))) ^ (v - e))
                    * (ζ ^ lR.val * (1 - ζ ^ (2 * (k / 2 + 2 ^ d))) ^ (v - e))
                  = (ζ ^ lV.val * ζ ^ lL.val * ζ ^ lR.val)
                    * ((1 - ζ ^ (2 * k)) ^ e
                      * ((1 - ζ ^ (2 * (k / 2))) ^ (v - e)
                        * (1 - ζ ^ (2 * (k / 2 + 2 ^ d))) ^ (v - e))) := by ring
                _ = ζ ^ (lV + lL + lR).val * ((1 - ζ ^ (2 * k)) ^ e * (1 - ζ ^ (2 * k)) ^ (v - e)) := by
                    rw [hlam, this]
                _ = ζ ^ (lV + lL + lR).val * (1 - ζ ^ (2 * k)) ^ v := by
                    rw [← pow_add, show e + (v - e) = v by omega]
            · rw [hsplit (-1), hVm, hLm, hRm, hsplit 1, ← hsign]; ring
            · rw [hsplit 0, hV0, hL0, hR0]
              have : (-(ζ ^ (2 * (k / 2)))) ^ (v - e) * (-(ζ ^ (2 * (k / 2 + 2 ^ d)))) ^ (v - e)
                  = (-(ζ ^ (2 * k))) ^ (v - e) := by rw [← mul_pow, htelescope0]
              have hlam : ζ ^ lV.val * ζ ^ lL.val * ζ ^ lR.val = ζ ^ (lV + lL + lR).val := by
                rw [hmul_z, hmul_z]
              calc (ζ ^ lV.val) ^ 2 * (-(ζ ^ (2 * k))) ^ e
                    * ((ζ ^ lL.val) ^ 2 * (-(ζ ^ (2 * (k / 2)))) ^ (v - e))
                    * ((ζ ^ lR.val) ^ 2 * (-(ζ ^ (2 * (k / 2 + 2 ^ d)))) ^ (v - e))
                  = (ζ ^ lV.val * ζ ^ lL.val * ζ ^ lR.val) ^ 2
                    * ((-(ζ ^ (2 * k))) ^ e
                      * ((-(ζ ^ (2 * (k / 2)))) ^ (v - e)
                        * (-(ζ ^ (2 * (k / 2 + 2 ^ d)))) ^ (v - e))) := by ring
                _ = (ζ ^ (lV + lL + lR).val) ^ 2 * ((-(ζ ^ (2 * k))) ^ e * (-(ζ ^ (2 * k))) ^ (v - e)) := by
                    rw [hlam, this]
                _ = (ζ ^ (lV + lL + lR).val) ^ 2 * (-(ζ ^ (2 * k))) ^ v := by
                    rw [← pow_add, show e + (v - e) = v by omega]
      · simp at hev

/-! ## 5. Single centre, coset transport, interleaving, and entropy headline -/

/-- Exact finite construction over any field containing a primitive `(4 * 2^d * h)`-th root
of unity, on any multiplicative coset `α * μ_n`, at any positive interleaving width `width ≥ 1`. -/
theorem realize_simultaneous_poles {F : Type*} [Field F] [DecidableEq F]
    {d h width : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (hw : 1 ≤ width) (v : ℕ)
    {ω : F} (hω : IsPrimitiveRoot ω (4 * 2 ^ d * h)) (α : Fˣ) :
    let s := 4 * 2 ^ d
    let n := s * h
    let k := n / 2
    let dom : Fin n → F := fun i => (α : F) * ω ^ (i : ℕ)
    ∃ (W : Fin width → Fin n → F) (L : Finset (Fin width → F[X])),
      2 * s * L.card ≥ (P d v).coeff (2 ^ d) ∧
      (∀ f ∈ L, ∀ r : Fin width, (f r).natDegree < k) ∧
      Set.InjOn (fun f : Fin width → F[X] => fun r i => (f r).eval (dom i)) (L : Set _) ∧
      (∀ f ∈ L, k + 4 * h - 1 ≤ (univ.filter fun i : Fin n =>
        ∀ r : Fin width, (f r).eval (dom i) = W r i).card) := by
  classical
  set s := 4 * 2 ^ d with hsdef
  set n := s * h with hndef
  set k := n / 2 with hkdef
  set dom : Fin n → F := fun i => (α : F) * ω ^ (i : ℕ) with hdomdef
  have hs_pos : 0 < s := by positivity
  have hn_pos : 0 < n := by positivity
  have hk_eq : k = (s / 2) * h := by
    rw [hkdef, hndef, show s = 2 * (2 * 2 ^ d) by rw [hsdef]; ring]
    rw [show 2 * (2 * 2 ^ d) * h = 2 * ((2 * 2 ^ d) * h) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    simp [hsdef]
  set ζ : F := ω ^ h with hζdef
  have hζ : IsPrimitiveRoot ζ s := by
    rw [hζdef]
    exact hω.pow (by positivity) (by rw [hndef, mul_comm])
  haveI : NeZero s := ⟨hs_pos.ne'⟩
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero hs_pos.ne'
  have hζ_inj : ∀ a b : ZMod s, ζ ^ a.val = ζ ^ b.val → a = b := fun a b hab =>
    ZMod.val_injective s (hζ.pow_inj a.val_lt b.val_lt hab)
  set allU := validSels d d (2 ^ (d - 1)) v (2 ^ d) with hallUdef
  have hcard_allU : allU.card = (P d v).coeff (2 ^ d) :=
    card_validSels d (2 ^ (d - 1)) v (2 ^ d) (nodeOK_root hd)
  by_cases hempty : allU.card = 0
  · refine ⟨fun _ _ => 0, ∅, ?_, by simp, by simp, by simp⟩
    rw [← hcard_allU, hempty]; simp
  let phaseOf : Finset (ZMod s) → ZMod s × Bool := fun U =>
    if hU : U ∈ allU then
      let hex := validSels_phase hζ d (2 ^ (d - 1)) v (2 ^ d) (nodeOK_root hd) hU
      (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
    else (0, false)
  have hphase_spec : ∀ U ∈ allU,
      (locZ ζ U).eval 1 = ζ ^ (phaseOf U).1.val * (1 - ζ ^ (2 * 2 ^ (d - 1))) ^ v ∧
      (locZ ζ U).eval (-1) = (if (phaseOf U).2 then (-1 : F) else 1) * (locZ ζ U).eval 1 ∧
      (locZ ζ U).eval 0 = (ζ ^ (phaseOf U).1.val) ^ 2 * (-(ζ ^ (2 * 2 ^ (d - 1)))) ^ v := by
    intro U hU
    have hp : phaseOf U =
        (Classical.choose (validSels_phase hζ d (2 ^ (d - 1)) v (2 ^ d) (nodeOK_root hd) hU),
         Classical.choose (Classical.choose_spec
           (validSels_phase hζ d (2 ^ (d - 1)) v (2 ^ d) (nodeOK_root hd) hU))) := by
      dsimp only [phaseOf]; rw [dite_eq_left hU]
    rw [hp]
    exact Classical.choose_spec (Classical.choose_spec
      (validSels_phase hζ d (2 ^ (d - 1)) v (2 ^ d) (nodeOK_root hd) hU))
  have htot_card : (univ : Finset (ZMod s × Bool)).card = 2 * s := by
    simp [ZMod.card]; ring
  obtain ⟨ph, _, hph_card⟩ : ∃ ph ∈ (univ : Finset (ZMod s × Bool)),
      allU.card ≤ (2 * s) * (allU.filter fun U => phaseOf U = ph).card := by
    have hsum : ∑ ph ∈ (univ : Finset (ZMod s × Bool)), (allU.filter fun U => phaseOf U = ph).card
        = allU.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext U; simp
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro U h1 h2
        simp only [mem_filter] at h1 h2
        exact hab (h1.2.symm.trans h2.2)
    by_contra hnone
    push_neg at hnone
    have hlt : ∑ ph ∈ (univ : Finset (ZMod s × Bool)),
        (2 * s) * (allU.filter fun U => phaseOf U = ph).card < (2 * s) * allU.card := by
      calc ∑ ph ∈ (univ : Finset (ZMod s × Bool)),
            (2 * s) * (allU.filter fun U => phaseOf U = ph).card
          < ∑ _ph ∈ (univ : Finset (ZMod s × Bool)), allU.card :=
            Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := ZMod s × Bool))
              (fun ph hp => hnone ph hp)
        _ = (2 * s) * allU.card := by
            rw [Finset.sum_const, smul_eq_mul, htot_card]
    rw [← Finset.mul_sum, hsum] at hlt
    omega
  set famU := allU.filter fun U => phaseOf U = ph with hfamUdef
  have hfamU_ne : famU.Nonempty := by
    apply card_pos.mp
    by_contra h0
    have : famU.card = 0 := by omega
    rw [this, mul_zero] at hph_card
    exact hempty (by omega)
  set iExp : ZMod s := ((2 ^ d : ℕ) : ZMod s) with hiExpdef
  set miExp : ZMod s := ((3 * 2 ^ d : ℕ) : ZMod s) with hmiExpdef
  set famT : Finset (Finset (ZMod s)) := famU.image (insert iExp) with hfamTdef
  have hi_not_mem : ∀ U ∈ famU, iExp ∉ U := by
    intro U hU hi
    have hsub := validSels_subset_treeExps d (2 ^ (d - 1)) v (2 ^ d) (mem_filter.mp hU).1
    exact (treeExps_disjoint_mu4 hd (hsub hi)).2.1 rfl
  have hfamT_card : famT.card = famU.card := by
    rw [hfamTdef, card_image_of_injOn]
    intro U1 hU1 U2 hU2 heq
    have := congrArg (fun S => S.erase iExp) heq
    simpa [erase_insert (hi_not_mem U1 hU1), erase_insert (hi_not_mem U2 hU2)] using this
  have hT_props : ∀ T ∈ famT,
      T.card = s / 2 + 1 ∧
      (0 : ZMod s) ∉ T ∧ ((2 * 2 ^ d : ℕ) : ZMod s) ∉ T ∧ miExp ∉ T ∧
      (∀ y ∈ ({0, 1, -1} : Finset F), (locZ ζ T).eval y =
        (locZ ζ (insert iExp (Classical.choose hfamU_ne))).eval y) := by
    set U0 := Classical.choose hfamU_ne
    have hU0 : U0 ∈ famU := Classical.choose_spec hfamU_ne
    intro T hT
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hT
    have hUall : U ∈ allU := (mem_filter.mp hU).1
    have hU0all : U0 ∈ allU := (mem_filter.mp hU0).1
    have hph : phaseOf U = ph := (mem_filter.mp hU).2
    have hph0 : phaseOf U0 = ph := (mem_filter.mp hU0).2
    have hUsub := validSels_subset_treeExps d (2 ^ (d - 1)) v (2 ^ d) hUall
    have hUcard : U.card = s / 2 := by
      have := validSels_card_eq d (2 ^ (d - 1)) v (2 ^ d) (nodeOK_root hd) hUall
      rw [this, hsdef]; omega
    have h0U : (0 : ZMod s) ∉ U := fun h => (treeExps_disjoint_mu4 hd (hUsub h)).1 rfl
    have hmU : ((2 * 2 ^ d : ℕ) : ZMod s) ∉ U :=
      fun h => (treeExps_disjoint_mu4 hd (hUsub h)).2.2.1 rfl
    have hmiU : miExp ∉ U := fun h => (treeExps_disjoint_mu4 hd (hUsub h)).2.2.2 rfl
    have hi_ne0 : iExp ≠ 0 := by
      intro h; have := congrArg ZMod.val h
      rw [hiExpdef, zmod_val_eq_of_lt (by rw [hsdef]; omega)] at this; simp at this
    have hi_nem : iExp ≠ ((2 * 2 ^ d : ℕ) : ZMod s) := by
      intro h; have := congrArg ZMod.val h
      rw [hiExpdef, zmod_val_eq_of_lt (by rw [hsdef]; omega),
        zmod_val_eq_of_lt (by rw [hsdef]; omega)] at this; omega
    have hi_nemi : iExp ≠ miExp := by
      intro h; have := congrArg ZMod.val h
      rw [hiExpdef, hmiExpdef, zmod_val_eq_of_lt (by rw [hsdef]; omega),
        zmod_val_eq_of_lt (by rw [hsdef]; omega)] at this; omega
    refine ⟨by rw [card_insert_of_notMem (hi_not_mem U hU), hUcard],
      by simp [h0U, hi_ne0.symm],
      by simp only [mem_insert, not_or]; exact ⟨hi_nem.symm, hmU⟩,
      by simp only [mem_insert, not_or]; exact ⟨hi_nemi.symm, hmiU⟩, ?_⟩
    obtain ⟨h1, hm, h0⟩ := hphase_spec U hUall
    obtain ⟨h10, hm0, h00⟩ := hphase_spec U0 hU0all
    rw [hph] at h1 hm h0
    rw [hph0] at h10 hm0 h00
    have heq1 : (locZ ζ U).eval 1 = (locZ ζ U0).eval 1 := h1.trans h10.symm
    have heqm : (locZ ζ U).eval (-1) = (locZ ζ U0).eval (-1) := by rw [hm, hm0, heq1]
    have heq0 : (locZ ζ U).eval 0 = (locZ ζ U0).eval 0 := h0.trans h00.symm
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rw [locZ_eval, prod_insert (hi_not_mem U hU),
      locZ_eval, prod_insert (hi_not_mem U0 hU0),
      ← locZ_eval, ← locZ_eval]
    rcases hy with rfl | rfl | rfl
    · rw [heq0]
    · rw [heq1]
    · rw [heqm]
  set T0 := insert iExp (Classical.choose hfamU_ne) with hT0def
  have hT0_mem : T0 ∈ famT := mem_image_of_mem _ (Classical.choose_spec hfamU_ne)
  let Q : Finset (ZMod s) → F[X] := fun T => (locZ ζ T0 - locZ ζ T).divX
  have hQ_spec : ∀ T ∈ famT, (Q T).natDegree < s / 2 ∧
      (∀ y : F, y ≠ 0 → (Q T).eval y = ((locZ ζ T0).eval y - (locZ ζ T).eval y) / y) ∧
      (Q T).eval 1 = 0 ∧ (Q T).eval (-1) = 0 := by
    intro T hT
    obtain ⟨hTc, _, _, _, hvals⟩ := hT_props T hT
    obtain ⟨hT0c, _, _, _, _⟩ := hT_props T0 hT0_mem
    have hR : (locZ ζ T0).IsMonicOfDegree (s / 2 + 1) := hT0c ▸ locZ_monic ζ T0
    have hL : (locZ ζ T).IsMonicOfDegree (s / 2 + 1) := hTc ▸ locZ_monic ζ T
    have hdeg_sub := IsMonicOfDegree.natDegree_sub_lt (by omega : s / 2 + 1 ≠ 0) hR hL
    have hz : (locZ ζ T).eval 0 = (locZ ζ T0).eval 0 := hvals 0 (by simp)
    have h1 : (locZ ζ T).eval 1 = (locZ ζ T0).eval 1 := hvals 1 (by simp)
    have hm : (locZ ζ T).eval (-1) = (locZ ζ T0).eval (-1) := hvals (-1) (by simp)
    have hx : Q T * X = locZ ζ T0 - locZ ζ T := by
      have h := divX_mul_X_add (locZ ζ T0 - locZ ζ T)
      simpa only [Q, coeff_zero_eq_eval_zero, eval_sub, hz, sub_self, map_zero, add_zero] using h
    have hdegQ : (Q T).natDegree < s / 2 := by
      dsimp only [Q]
      rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have heval : ∀ y : F, y ≠ 0 → (Q T).eval y = ((locZ ζ T0).eval y - (locZ ζ T).eval y) / y := by
      intro y hy
      apply (eq_div_iff hy).mpr
      have := congrArg (eval y) hx
      simpa [eval_mul, eval_X, eval_sub] using this
    exact ⟨hdegQ, heval,
      by rw [heval 1 one_ne_zero, h1, sub_self, zero_div],
      by rw [heval (-1) (by norm_num), hm, sub_self, zero_div]⟩
  let fibrePt : Fin h → F := fun j => (α : F) * ω ^ (3 * 2 ^ d + s * (j : ℕ))
  let H : F[X] := ∏ j ∈ (univ : Finset (Fin h)).erase ⟨0, hh⟩, (X - Polynomial.C (fibrePt j))
  have hH_deg : H.natDegree = h - 1 := by
    have := natDegree_finsetProd_X_sub_C_eq_card
      ((univ : Finset (Fin h)).erase ⟨0, hh⟩) fibrePt
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    exact this
  have hH_eval_zero : ∀ j : Fin h, j ≠ ⟨0, hh⟩ → H.eval (fibrePt j) = 0 := by
    intro j hj
    simp only [H, eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ _⟩) (by simp)
  have hH_eval_ne_zero : ∀ i : Fin n, ((α : F)⁻¹ * dom i) ^ h ≠ ζ ^ miExp.val →
      H.eval (dom i) ≠ 0 := by
    intro i hne
    simp only [H, eval_prod]
    refine prod_ne_zero_iff.mpr fun j _ hzero => ?_
    have heq : dom i = fibrePt j :=
      sub_eq_zero.mp (by simpa [eval_sub, eval_X, eval_C] using hzero)
    apply hne
    rw [heq]
    dsimp only [fibrePt]
    rw [inv_mul_cancel_left₀ α.ne_zero, ← pow_mul,
      show (3 * 2 ^ d + s * (j : ℕ)) * h = h * (3 * 2 ^ d) + s * h * (j : ℕ) by ring,
      pow_add, pow_mul ω (s * h) (j : ℕ), hω.pow_eq_one, one_pow, mul_one,
      pow_mul ω h (3 * 2 ^ d), ← hζdef, hmiExpdef, zpow_val_eq hs_pos hζ]
  let poly : Finset (ZMod s) → F[X] := fun T => H * (Q T).comp ((Polynomial.C (α : F)⁻¹ * X) ^ h)
  let w : Fin n → F := fun i =>
    let y := ((α : F)⁻¹ * dom i) ^ h
    if y = 1 ∨ y = -1 then 0 else H.eval (dom i) * (locZ ζ T0).eval y / y
  have hpow_dom : ∀ i : Fin n, ((α : F)⁻¹ * dom i) ^ h = ζ ^ ((i : ℕ) % s) := by
    intro i
    dsimp only [dom]
    rw [inv_mul_cancel_left₀ α.ne_zero, ← pow_mul, mul_comm, pow_mul, ← hζdef]
    calc ζ ^ (i : ℕ) = ζ ^ (s * ((i : ℕ) / s) + (i : ℕ) % s) := by rw [Nat.div_add_mod]
      _ = (ζ ^ s) ^ ((i : ℕ) / s) * ζ ^ ((i : ℕ) % s) := by rw [pow_add, pow_mul]
      _ = ζ ^ ((i : ℕ) % s) := by rw [hζ.pow_eq_one, one_pow, one_mul]
  have hpoly_deg : ∀ T ∈ famT, (poly T).natDegree < k := by
    intro T hT
    obtain ⟨hdegQ, _, _, _⟩ := hQ_spec T hT
    have hcomp_deg : ((Q T).comp ((Polynomial.C (α : F)⁻¹ * X) ^ h)).natDegree ≤ (Q T).natDegree * h := by
      refine natDegree_comp_le.trans ?_
      apply Nat.mul_le_mul_left
      refine natDegree_pow_le.trans ?_
      have : (Polynomial.C (α : F)⁻¹ * X).natDegree ≤ 1 := by
        refine natDegree_mul_le.trans ?_; simp
      exact by simpa using Nat.mul_le_mul_left h this
    refine natDegree_mul_le.trans_lt ?_
    have : H.natDegree + (Q T).natDegree * h < k := by
      rw [hH_deg, hk_eq]
      have h1 : (Q T).natDegree ≤ s / 2 - 1 := by omega
      have h2 : (Q T).natDegree * h ≤ (s / 2 - 1) * h := Nat.mul_le_mul_right h h1
      have h3 : (s / 2 - 1) * h + h = (s / 2) * h := by
        rw [← Nat.add_one_mul, show s / 2 - 1 + 1 = s / 2 by rw [hsdef]; omega]
      omega
    exact lt_of_le_of_lt (Nat.add_le_add_left hcomp_deg _) this
  have hpoly_eval : ∀ T (i : Fin n),
      (poly T).eval (dom i) = H.eval (dom i) * (Q T).eval (((α : F)⁻¹ * dom i) ^ h) := by
    intro T i
    simp [poly, eval_mul, eval_comp, eval_pow, eval_C, eval_X]
  have hagree : ∀ T ∈ famT, k + 4 * h - 1 ≤
      (univ.filter fun i : Fin n => (poly T).eval (dom i) = w i).card := by
    intro T hT
    obtain ⟨hTc, h0T, hmT, hmiT, _⟩ := hT_props T hT
    obtain ⟨_, hQev, hQ1, hQm⟩ := hQ_spec T hT
    set goodR : Finset (ZMod s) := insert 0 (insert ((2 * 2 ^ d : ℕ) : ZMod s) T) with hgoodRdef
    have hgoodR_card : goodR.card = s / 2 + 3 := by
      have h0_ne_m : (0 : ZMod s) ≠ ((2 * 2 ^ d : ℕ) : ZMod s) := by
        intro h'; have := congrArg ZMod.val h'
        rw [zmod_val_eq_of_lt (by rw [hsdef]; omega)] at this; simp at this
      rw [hgoodRdef, card_insert_of_notMem (by simp only [mem_insert, not_or]; exact ⟨h0_ne_m, h0T⟩),
        card_insert_of_notMem hmT, hTc]
    have hmi_not_goodR : miExp ∉ goodR := by
      have hmi_ne0 : miExp ≠ 0 := by
        intro h'; have := congrArg ZMod.val h'
        rw [hmiExpdef, zmod_val_eq_of_lt (by rw [hsdef]; omega)] at this; simp at this
      have hmi_nem : miExp ≠ ((2 * 2 ^ d : ℕ) : ZMod s) := by
        intro h'; have := congrArg ZMod.val h'
        rw [hmiExpdef, zmod_val_eq_of_lt (by rw [hsdef]; omega),
          zmod_val_eq_of_lt (by rw [hsdef]; omega)] at this; omega
      simp only [hgoodRdef, mem_insert, not_or]; exact ⟨hmi_ne0, hmi_nem, hmiT⟩
    let idxOf : ZMod s × Fin h → Fin n := fun p =>
      ⟨p.1.val + s * (p.2 : ℕ), by
        have h1 := p.1.val_lt; have h2 := p.2.isLt
        rw [hndef]
        calc p.1.val + s * (p.2 : ℕ) < s + s * (p.2 : ℕ) := Nat.add_lt_add_right h1 _
          _ = s * ((p.2 : ℕ) + 1) := by ring
          _ ≤ s * h := Nat.mul_le_mul_left s h2⟩
    have hidx_inj : Function.Injective idxOf := by
      intro p1 p2 heq
      have hval : p1.1.val + s * (p1.2 : ℕ) = p2.1.val + s * (p2.2 : ℕ) := congrArg Fin.val heq
      have h1 : p1.1.val = p2.1.val := by
        have := congrArg (· % s) hval
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p1.1.val_lt,
          Nat.mod_eq_of_lt p2.1.val_lt] using this
      have h2 : (p1.2 : ℕ) = (p2.2 : ℕ) := by
        have := congrArg (· / s) hval
        simpa [Nat.add_mul_div_left _ _ hs_pos, Nat.div_eq_of_lt p1.1.val_lt,
          Nat.div_eq_of_lt p2.1.val_lt] using this
      exact Prod.ext (ZMod.val_injective s h1) (Fin.ext h2)
    let S1 : Finset (Fin n) := (goodR ×ˢ (univ : Finset (Fin h))).image idxOf
    let S2 : Finset (Fin n) :=
      (((univ : Finset (Fin h)).erase ⟨0, hh⟩).image fun j => idxOf (miExp, j))
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      obtain ⟨⟨r, j1⟩, hmem1, rfl⟩ := mem_image.mp hi1
      obtain ⟨j2, _, heq⟩ := mem_image.mp hi2
      have hr : r = miExp := (Prod.mk.inj (hidx_inj heq)).1.symm
      rw [hr] at hmem1
      exact hmi_not_goodR (mem_product.mp hmem1).1
    have hS1_card : S1.card = (s / 2 + 3) * h := by
      rw [card_image_of_injective _ hidx_inj, card_product, hgoodR_card, card_univ, Fintype.card_fin]
    have hS2_card : S2.card = h - 1 := by
      rw [card_image_of_injective _ (fun j1 j2 heq => (Prod.mk.inj (hidx_inj heq)).2),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hsub : S1 ∪ S2 ⊆ univ.filter fun i : Fin n => (poly T).eval (dom i) = w i := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and]
      rcases mem_union.mp hi with hi1 | hi2
      · obtain ⟨⟨r, j⟩, hmem, rfl⟩ := mem_image.mp hi1
        have hr : r ∈ goodR := (mem_product.mp hmem).1
        have hpow_r : ((α : F)⁻¹ * dom (idxOf (r, j))) ^ h = ζ ^ r.val := by
          rw [hpow_dom]; dsimp only [idxOf]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.val_lt]
        rw [hpoly_eval, hpow_r]
        dsimp only [w]
        rw [hpow_r]
        simp only [hgoodRdef, mem_insert] at hr
        rcases hr with rfl | rfl | hrT
        · simp [hQ1]
        · have hhalf : ζ ^ (((2 * 2 ^ d : ℕ) : ZMod s).val) = -1 := by
            rw [zpow_val_eq hs_pos hζ]
            have h1 : ζ ^ (2 * 2 ^ d) * ζ ^ (2 * 2 ^ d) = 1 := by
              rw [← pow_add, show 2 * 2 ^ d + 2 * 2 ^ d = s by rw [hsdef]; ring, hζ.pow_eq_one]
            have h2 : ζ ^ (2 * 2 ^ d) ≠ 1 :=
              hζ.pow_ne_one_of_pos_of_lt (by positivity) (by rw [hsdef]; omega)
            exact (mul_self_eq_one_iff.mp h1).resolve_left h2
          rw [hhalf, hQm, mul_zero, ite_eq_left (Or.inr rfl)]
        · have hzero : (locZ ζ T).eval (ζ ^ r.val) = 0 := by
            rw [locZ_eval]; exact prod_eq_zero hrT (sub_self _)
          have hne_y : ζ ^ r.val ≠ 0 := pow_ne_zero _ hζ_ne0
          split_ifs with h1m
          · rcases h1m with h1 | hm
            · rw [h1, hQ1, mul_zero]
            · rw [hm, hQm, mul_zero]
          · rw [hQev _ hne_y, hzero, sub_zero, mul_div_assoc]
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi2
        have hdom_eq : dom (idxOf (miExp, j)) = fibrePt j := by
          dsimp only [dom, idxOf, fibrePt]
          rw [hmiExpdef, zmod_val_eq_of_lt (by rw [hsdef]; omega)]
        rw [hpoly_eval, hdom_eq, hH_eval_zero j (mem_erase.mp hj).1, zero_mul]
        dsimp only [w]
        rw [hdom_eq, hH_eval_zero j (mem_erase.mp hj).1, zero_mul, zero_div, ite_self]
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hS1_card, hS2_card] at hcard
    have heq_goal : (s / 2 + 3) * h + (h - 1) = k + 4 * h - 1 := by
      rw [hk_eq, add_mul]; omega
    omega
  have hinjT : Set.InjOn (fun T => fun i : Fin n => (poly T).eval (dom i)) (famT : Set _) := by
    intro T1 hT1 T2 hT2 heq
    rw [mem_coe] at hT1 hT2
    by_contra hne
    have hne_sub : ¬ T1 ⊆ T2 := fun hsub =>
      hne (eq_of_subset_of_card_le hsub (by rw [(hT_props T1 hT1).1, (hT_props T2 hT2).1]))
    obtain ⟨t, ht1, ht2⟩ := not_subset.mp hne_sub
    obtain ⟨_, h01, hm1, hmi1, _⟩ := hT_props T1 hT1
    have ht_nemi : t ≠ miExp := fun h => hmi1 (h ▸ ht1)
    let i : Fin n := ⟨t.val, by have := t.val_lt; rw [hndef]; nlinarith⟩
    have hpow_i : ((α : F)⁻¹ * dom i) ^ h = ζ ^ t.val := by
      rw [hpow_dom]; dsimp only [i]; rw [Nat.mod_eq_of_lt t.val_lt]
    have hHi : H.eval (dom i) ≠ 0 :=
      hH_eval_ne_zero i (by rw [hpow_i]; exact fun h => ht_nemi (hζ_inj _ _ h))
    have hval1 : (poly T1).eval (dom i)
        = H.eval (dom i) * (locZ ζ T0).eval (ζ ^ t.val) / ζ ^ t.val := by
      rw [hpoly_eval, hpow_i, (hQ_spec T1 hT1).2.1 _ (pow_ne_zero _ hζ_ne0)]
      have hz : (locZ ζ T1).eval (ζ ^ t.val) = 0 := by
        rw [locZ_eval]; exact prod_eq_zero ht1 (sub_self _)
      rw [hz, sub_zero, mul_div_assoc]
    have hval2 : (poly T2).eval (dom i)
        = H.eval (dom i) * ((locZ ζ T0).eval (ζ ^ t.val) - (locZ ζ T2).eval (ζ ^ t.val))
          / ζ ^ t.val := by
      rw [hpoly_eval, hpow_i, (hQ_spec T2 hT2).2.1 _ (pow_ne_zero _ hζ_ne0), mul_div_assoc]
    have heq_i := congrFun heq i
    dsimp only at heq_i
    rw [hval1, hval2] at heq_i
    have hloc2_ne : (locZ ζ T2).eval (ζ ^ t.val) ≠ 0 := by
      rw [locZ_eval]
      refine prod_ne_zero_iff.mpr fun z hz hzero => ht2 ?_
      rwa [hζ_inj _ _ (sub_eq_zero.mp hzero)]
    have hnum_eq := (div_left_inj' (pow_ne_zero t.val hζ_ne0)).mp heq_i
    exact (mul_ne_zero hHi hloc2_ne) (by linear_combination hnum_eq)
  let mkInt : Finset (ZMod s) → (Fin width → F[X]) := fun T _ => poly T
  have hmkInt_inj : Set.InjOn mkInt (famT : Set _) := by
    intro T1 hT1 T2 hT2 heq
    apply hinjT hT1 hT2
    funext i
    have := congrFun heq ⟨0, hw⟩
    simpa [mkInt] using congrArg (eval (dom i)) this
  refine ⟨fun _ => w, famT.image mkInt, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hmkInt_inj, hfamT_card, ← hcard_allU]
    exact hph_card
  · intro f hf r
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hf
    exact hpoly_deg T hT
  · intro f1 hf1 f2 hf2 heq
    rw [mem_coe] at hf1 hf2
    obtain ⟨T1, hT1, rfl⟩ := mem_image.mp hf1
    obtain ⟨T2, hT2, rfl⟩ := mem_image.mp hf2
    have hTeq : T1 = T2 := hinjT hT1 hT2 (by
      funext i
      exact congrFun (congrFun heq ⟨0, hw⟩) i)
    rw [hTeq]
  · intro f hf
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hf
    have : (univ.filter fun i : Fin n => ∀ r : Fin width, (mkInt T r).eval (dom i) = w i)
        = (univ.filter fun i : Fin n => (poly T).eval (dom i) = w i) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mkInt]
      exact ⟨fun h' => h' ⟨0, hw⟩, fun h' _ => h'⟩
    rw [this]
    exact hagree T hT

/-- Uniform finite lower bound using `C(d - 1)^2 / (2 * s * (2^d - 1))`. -/
theorem uniform_simultaneous_poles {F : Type*} [Field F] [DecidableEq F]
    {d h width : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (hw : 1 ≤ width)
    {ω : F} (hω : IsPrimitiveRoot ω (4 * 2 ^ d * h)) (α : Fˣ) :
    let s := 4 * 2 ^ d
    let n := s * h
    let k := n / 2
    let dom : Fin n → F := fun i => (α : F) * ω ^ (i : ℕ)
    ∃ (W : Fin width → Fin n → F) (L : Finset (Fin width → F[X])),
      C (d - 1) ^ 2 ≤ 2 * s * (2 ^ d - 1) * L.card ∧
      (∀ f ∈ L, ∀ r : Fin width, (f r).natDegree < k) ∧
      Set.InjOn (fun f : Fin width → F[X] => fun r i => (f r).eval (dom i)) (L : Set _) ∧
      (∀ f ∈ L, k + 4 * h - 1 ≤ (univ.filter fun i : Fin n =>
        ∀ r : Fin width, (f r).eval (dom i) = W r i).card) := by
  obtain ⟨W, L, hcard, hdeg, hinj, hagr⟩ :=
    realize_simultaneous_poles hd hh hw (d + 1) hω α
  refine ⟨W, L, ?_, hdeg, hinj, hagr⟩
  have hlow := P_uniform_lower d hd
  calc C (d - 1) ^ 2 ≤ (2 ^ d - 1) * (P d (d + 1)).coeff (2 ^ d) := hlow
    _ ≤ (2 ^ d - 1) * (2 * (4 * 2 ^ d) * L.card) := Nat.mul_le_mul_left _ hcard
    _ = 2 * (4 * 2 ^ d) * (2 ^ d - 1) * L.card := by ring

/-- **Headline Theorem**: For every `ε > 0`, there exist `D, H` such that for all `d ≥ D`,
`h ≥ H`, all positive interleaving widths, all fields containing a primitive `4 * 2^d * h`-th
root of unity, and all multiplicative cosets `α * μ_n`, there exists a received word with at
least `2^((entropyConst - ε) / η)` distinct degree-`< k` codewords at agreement `k + 4*h - 1`
(relative excess `η = (4 - 1/h) / (4 * 2^d)`), where `2.0288 < entropyConst < 2.0301`. -/
theorem list_size_entropy_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ D H : ℕ, 1 ≤ D ∧ 1 ≤ H ∧ ∀ d ≥ D, ∀ h ≥ H, ∀ width ≥ 1,
    ∀ (F : Type*) [Field F] [DecidableEq F] (ω : F),
      IsPrimitiveRoot ω (4 * 2 ^ d * h) → ∀ α : Fˣ,
      let s := 4 * 2 ^ d
      let n := s * h
      let k := n / 2
      let η : ℝ := (4 - 1 / (h : ℝ)) / (s : ℝ)
      let dom : Fin n → F := fun i => (α : F) * ω ^ (i : ℕ)
      ∃ (W : Fin width → Fin n → F) (L : Finset (Fin width → F[X])),
        (2 : ℝ) ^ ((entropyConst - ε) / η) ≤ (L.card : ℝ) ∧
        (∀ f ∈ L, ∀ r : Fin width, (f r).natDegree < k) ∧
        Set.InjOn (fun f : Fin width → F[X] => fun r i => (f r).eval (dom i)) (L : Set _) ∧
        (∀ f ∈ L, k + 4 * h - 1 ≤ (univ.filter fun i : Fin n =>
          ∀ r : Fin width, (f r).eval (dom i) = W r i).card) := by
  have hc_lo : (20288 / 10000 : ℝ) < entropyConst := entropyConst_bounds.1
  have hc_hi : entropyConst < (20301 / 10000 : ℝ) := entropyConst_bounds.2
  have hc_pos : 0 < entropyConst := by linarith
  by_cases hε_big : entropyConst ≤ ε
  · refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
    intro d hd h hh width hw F _ _ ω hω α
    obtain ⟨W, L, hcard, hdeg, hinj, hagr⟩ := uniform_simultaneous_poles hd hh hw hω α
    refine ⟨W, L, ?_, hdeg, hinj, hagr⟩
    have hLpos : (1 : ℝ) ≤ (L.card : ℝ) := by
      have hCpos : 0 < C (d - 1) ^ 2 := pow_pos (C_pos (d - 1)) 2
      have : 0 < L.card := by
        by_contra h0; push_neg at h0
        have : L.card = 0 := by omega
        rw [this, mul_zero] at hcard; omega
      exact_mod_cast this
    have hη_pos : 0 < (4 - 1 / (h : ℝ)) / ((4 * 2 ^ d : ℕ) : ℝ) := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have : 1 / (h : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hh1
      exact div_pos (by linarith) (by positivity)
    have hexp_le : (entropyConst - ε) / ((4 - 1 / (h : ℝ)) / ((4 * 2 ^ d : ℕ) : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hη_pos.le
    calc (2 : ℝ) ^ ((entropyConst - ε) / ((4 - 1 / (h : ℝ)) / ((4 * 2 ^ d : ℕ) : ℝ)))
        ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = 1 := Real.rpow_zero 2
      _ ≤ (L.card : ℝ) := hLpos
  push_neg at hε_big
  -- Choose `D₁` so `bSeq (d - 1) ≥ entropyConst - ε / 3` for `d ≥ D₁`.
  have hev1 : ∀ᶠ m in atTop, entropyConst - ε / 3 ≤ bSeq m :=
    bSeq_tendsto_entropyConst.eventually (Ici_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev1
  obtain ⟨D1, hD1⟩ := hev1
  -- Choose `D₂` so `(2 * d + 3) / 2^d ≤ ε / 3` for `d ≥ D₂`.
  have hev2 : ∀ᶠ d in atTop, ((2 * d + 3 : ℕ) : ℝ) / (2 : ℝ) ^ d ≤ ε / 3 := by
    have h1 : Tendsto (fun d : ℕ => ((d : ℝ) / (2 : ℝ) ^ d)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2))
    have h2 : Tendsto (fun d : ℕ => (1 : ℝ) / (2 : ℝ) ^ d) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa [div_eq_mul_inv, one_div, inv_pow] using this
    have hcomb : Tendsto (fun d : ℕ => ((2 * d + 3 : ℕ) : ℝ) / (2 : ℝ) ^ d) atTop (𝓝 0) := by
      have := (h1.const_mul 2).add (h2.const_mul 3)
      simp only [mul_zero, add_zero] at this
      refine this.congr fun d => ?_
      push_cast; ring
    exact hcomb.eventually (Iic_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev2
  obtain ⟨D2, hD2⟩ := hev2
  -- Choose `H` so `(entropyConst - ε) * (4 / (4 - 1/h)) ≤ entropyConst - 2*ε/3` for `h ≥ H`.
  obtain ⟨H, hH⟩ : ∃ H : ℕ, 1 ≤ H ∧ (4 : ℝ) * entropyConst ≤ (ε / 3) * (4 * (H : ℝ) - 1) := by
    obtain ⟨H0, hH0⟩ := exists_nat_gt (1 + 12 * entropyConst / ε)
    refine ⟨max H0 1, le_max_right _ _, ?_⟩
    have hHr : 1 + 12 * entropyConst / ε < (max H0 1 : ℝ) :=
      lt_of_lt_of_le hH0 (by exact_mod_cast le_max_left H0 1)
    have hmul := mul_lt_mul_of_pos_left hHr (by linarith : 0 < ε / 3)
    push_cast at hmul ⊢
    field_simp at hmul
    linarith
  refine ⟨max (max (D1 + 1) D2) 1, H, le_max_right _ _, hH.1, ?_⟩
  intro d hd h hh width hw F _ _ ω hω α
  have hd1 : 1 ≤ d := by omega
  have hb : entropyConst - ε / 3 ≤ bSeq (d - 1) := hD1 (d - 1) (by omega)
  have hloss : ((2 * d + 3 : ℕ) : ℝ) / (2 : ℝ) ^ d ≤ ε / 3 := hD2 d (by omega)
  obtain ⟨W, L, hcard, hdeg, hinj, hagr⟩ := uniform_simultaneous_poles hd1 (by omega) hw hω α
  refine ⟨W, L, ?_, hdeg, hinj, hagr⟩
  set s : ℕ := 4 * 2 ^ d
  set η : ℝ := (4 - 1 / (h : ℝ)) / (s : ℝ)
  have hη_pos : 0 < η := by
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
    have : 1 / (h : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hh1
    exact div_pos (by linarith) (by positivity)
  have hfrac : (entropyConst - ε) / η ≤ (entropyConst - 2 * ε / 3) * (2 : ℝ) ^ d := by
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hHle : (H : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hkey : 4 * (entropyConst - ε) ≤ (entropyConst - 2 * ε / 3) * (4 - 1 / (h : ℝ)) := by
      have h1 : (4 : ℝ) * entropyConst ≤ (ε / 3) * (4 * (h : ℝ) - 1) :=
        hH.2.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      have h2 : entropyConst / (h : ℝ) ≤ ε / 3 := by
        rw [div_le_iff₀ hhpos]; linarith
      have : (entropyConst - 2 * ε / 3) * (1 / (h : ℝ)) ≤ entropyConst / (h : ℝ) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hhpos.le
      linarith
    have h4s : (s : ℝ) = 4 * (2 : ℝ) ^ d := by dsimp only [s]; push_cast; rfl
    rw [div_le_iff₀ hη_pos]
    dsimp only [η]
    rw [h4s]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    field_simp
    have hmul := mul_le_mul_of_nonneg_right hkey (by positivity : (0 : ℝ) ≤ 3 * (h : ℝ))
    have hmul' : (entropyConst - ε) * 3 * 4 * (h : ℝ) ≤ (entropyConst * 3 - ε * 2) * (4 * (h : ℝ) - 1) := by
      have hhne : (h : ℝ) ≠ 0 := hhpos.ne'
      field_simp at hmul
      linarith
    linarith
  have hlog_card : (entropyConst - 2 * ε / 3) * (2 : ℝ) ^ d ≤ Real.logb 2 (L.card : ℝ) := by
    have hCpos : (0 : ℝ) < (C (d - 1) : ℝ) := by exact_mod_cast C_pos (d - 1)
    have hden_pos : (0 : ℝ) < (2 * s * (2 ^ d - 1) : ℕ) := by
      have h1 : 1 < 2 ^ d := Nat.one_lt_pow (by omega) (by norm_num)
      have h2 : 0 < 2 * s * (2 ^ d - 1) := Nat.mul_pos (by dsimp only [s]; positivity) (by omega)
      exact_mod_cast h2
    have hden_le : ((2 * s * (2 ^ d - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * d + 3) := by
      have h1 : 2 * s * (2 ^ d - 1) ≤ 2 * (4 * 2 ^ d) * 2 ^ d :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h2 : 2 * (4 * 2 ^ d) * 2 ^ d = 2 ^ (2 * d + 3) := by
        rw [show 2 * d + 3 = 3 + d + d by omega, pow_add, pow_add]; norm_num; ring
      exact_mod_cast h1.trans h2.le
    have hcardR : (C (d - 1) : ℝ) ^ 2 ≤ ((2 * s * (2 ^ d - 1) : ℕ) : ℝ) * (L.card : ℝ) := by
      exact_mod_cast hcard
    have hLpos : (0 : ℝ) < (L.card : ℝ) := by
      by_contra h0; push_neg at h0
      have : (L.card : ℝ) = 0 := le_antisymm h0 (by positivity)
      rw [this, mul_zero] at hcardR; nlinarith [sq_pos_of_pos hCpos]
    have hlog_mul := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
      (pow_pos hCpos 2) hcardR
    rw [Real.logb_pow, Real.logb_mul hden_pos.ne' hLpos.ne'] at hlog_mul
    have hlog_den : Real.logb 2 ((2 * s * (2 ^ d - 1) : ℕ) : ℝ) ≤ ((2 * d + 3 : ℕ) : ℝ) := by
      have := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) hden_pos hden_le
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    have hb_eq : 2 * Real.logb 2 (C (d - 1) : ℝ) = bSeq (d - 1) * (2 : ℝ) ^ d := by
      unfold bSeq
      have hp : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
      have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        ring
      rw [h2d]; field_simp
    have hb_mul : (entropyConst - ε / 3) * (2 : ℝ) ^ d ≤ bSeq (d - 1) * (2 : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    have hloss_mul : ((2 * d + 3 : ℕ) : ℝ) ≤ (ε / 3) * (2 : ℝ) ^ d := by
      rwa [div_le_iff₀ (by positivity)] at hloss
    push_cast at hlog_mul hlog_den hloss_mul
    rw [hb_eq] at hlog_mul
    linarith
  have htot : (entropyConst - ε) / η ≤ Real.logb 2 (L.card : ℝ) := hfrac.trans hlog_card
  have hLpos : (0 : ℝ) < (L.card : ℝ) := by
    have hCpos : 0 < C (d - 1) ^ 2 := pow_pos (C_pos (d - 1)) 2
    have : 0 < L.card := by
      by_contra h0; push_neg at h0
      have : L.card = 0 := by omega
      rw [this, mul_zero] at hcard; omega
    exact_mod_cast this
  calc (2 : ℝ) ^ ((entropyConst - ε) / η)
      ≤ (2 : ℝ) ^ Real.logb 2 (L.card : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) htot
    _ = (L.card : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hLpos

/-- Concrete corollary beating Al Kindi (ePrint 2026/2245) `c = 2`: exponent `2.028 > 2`. -/
theorem beats_al_kindi_entropy :
    ∃ D H : ℕ, 1 ≤ D ∧ 1 ≤ H ∧ ∀ d ≥ D, ∀ h ≥ H, ∀ width ≥ 1,
    ∀ (F : Type*) [Field F] [DecidableEq F] (ω : F),
      IsPrimitiveRoot ω (4 * 2 ^ d * h) → ∀ α : Fˣ,
      let s := 4 * 2 ^ d
      let n := s * h
      let k := n / 2
      let η : ℝ := (4 - 1 / (h : ℝ)) / (s : ℝ)
      let dom : Fin n → F := fun i => (α : F) * ω ^ (i : ℕ)
      ∃ (W : Fin width → Fin n → F) (L : Finset (Fin width → F[X])),
        (2 : ℝ) ^ ((2028 / 1000 : ℝ) / η) ≤ (L.card : ℝ) ∧
        (∀ f ∈ L, ∀ r : Fin width, (f r).natDegree < k) ∧
        Set.InjOn (fun f : Fin width → F[X] => fun r i => (f r).eval (dom i)) (L : Set _) ∧
        (∀ f ∈ L, k + 4 * h - 1 ≤ (univ.filter fun i : Fin n =>
          ∀ r : Fin width, (f r).eval (dom i) = W r i).card) := by
  have hc : (20288 / 10000 : ℝ) < entropyConst := entropyConst_bounds.1
  obtain ⟨D, H, hD, hH, hmain⟩ :=
    list_size_entropy_lower_bound (ε := 8 / 10000) (by norm_num)
  refine ⟨D, H, hD, hH, ?_⟩
  intro d hd h hh width hw F _ _ ω hω α
  obtain ⟨W, L, hcard, hdeg, hinj, hagr⟩ := hmain d hd h hh width hw F ω hω α
  refine ⟨W, L, ?_, hdeg, hinj, hagr⟩
  have hη_pos : 0 < (4 - 1 / (h : ℝ)) / ((4 * 2 ^ d : ℕ) : ℝ) := by
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
    have : 1 / (h : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hh1
    exact div_pos (by linarith) (by positivity)
  have hexp : (2028 / 1000 : ℝ) / ((4 - 1 / (h : ℝ)) / ((4 * 2 ^ d : ℕ) : ℝ))
      ≤ (entropyConst - 8 / 10000) / ((4 - 1 / (h : ℝ)) / ((4 * 2 ^ d : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) hη_pos.le
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hcard

end ProximityGap.SimultaneousPoleLists
