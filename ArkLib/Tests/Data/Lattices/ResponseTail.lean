/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (2aaefea460bb28c211da2976c1739ae6a6e44cad).
-/

import ArkLib.Extensions.Data.Lattices.ResponseTail

/-!
# Signed response examples

Four blocks of two unit weights give a response that can exceed seven. The probability
bound still lies strictly below one. The examples also check the wrap sign and endpoints.

Parts of this file were produced with OpenAI Codex.
-/

open ArkLib.Lattices Real
open scoped BigOperators

example : signedSum (fun _ : Bool ↦ (2 : ℤ)) id = 0 := by decide
example : negacyclicShift (fun i : Fin 3 ↦ (i.val : ℤ) + 1) 1 0 = -3 := by decide
example : negacyclicShift (fun i : Fin 3 ↦ (i.val : ℤ) + 1) 1 1 = 1 := by decide

example : (𝔼 s, if 0 < |signedSum (fun _ : Bool ↦ (0 : ℝ)) s| then (1 : ℝ) else 0) = 0 :=
  prob_abs_signedSum_gt_eq_zero _ (by simp) le_rfl

example : (𝔼 s, if 1 < |signedSum (fun _ : Unit ↦ (1 : ℝ)) s| then (1 : ℝ) else 0) = 0 := by
  apply Finset.expect_eq_zero
  intro s _
  cases h : s () <;> simp [signedSum, h]

example : signedSum (fun p : Fin 4 × Fin 2 ↦
  negacyclicShift (fun _ ↦ (1 : ℤ)) p.2 0) (fun _ ↦ true) = 0 := by decide

example : signedSum (fun p : Fin 4 × Fin 2 ↦
  negacyclicShift (fun _ ↦ (1 : ℤ)) p.2 1) (fun _ ↦ true) = 8 := by decide

example {B : Type*} [Fintype B] [DecidableEq B] (hB : Fintype.card B = 4) :
    (𝔼 s, if ∃ u, 7 < |signedSum (fun p : B × Fin 2 ↦
      negacyclicShift (fun _ ↦ (1 : ℝ)) p.2 u) s| then (1 : ℝ) else 0) < 1 := by
  have h := prob_exists_abs_negacyclic_gt_le (κ := 2) (β := 1) (t := 7)
    (fun _ : B ↦ fun _ : Fin 2 ↦ 1) (fun _ _ ↦ 1)
    (by simp) (by simp) (by rw [hB]; positivity) (by norm_num)
  simp only [one_mul, hB] at h
  refine lt_of_le_of_lt h ?_
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), one_mul]
  exact lt_of_lt_of_le (by norm_num) (Real.add_one_le_exp _)

example (s : Bool → Bool) :
    signedSum (fun _ ↦ (1 : ℤ)) s ∉ Set.Icc (-1) 1 ↔ s true = s false := by
  cases ht : s true <;> cases hf : s false <;> norm_num [signedSum, ht, hf]

example {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = 4) :
    (𝔼 s, if ∃ _j : Unit, signedSum (fun _ : ι ↦ (1 : ℤ)) s ∉ Set.Icc (-3) 3
      then (1 : ℝ) else 0) < 1 := by
  have h := prob_exists_signedSum_notMem_Icc_le (V := 4)
    (fun _ : Unit ↦ fun _ : ι ↦ (1 : ℤ)) 3 (by simp [hι]) (by norm_num)
  refine lt_of_le_of_lt h ?_
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), one_mul]
  exact lt_of_lt_of_le (by norm_num) (Real.add_one_le_exp _)
