/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (2aaefea460bb28c211da2976c1739ae6a6e44cad).
-/

import ArkLib.Extensions.Data.Lattices.ResponseTail.Filtered
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Response tails with correlated signs

The filter accepts exactly half of the draws by requiring the first two signs to agree.
The all-positive draw exceeds the threshold, and the filtered bound is below one.
For four blocks of unit coefficients modulo 17, the ring bound also lies below one
when the filter accepts only the true support bit.
The test uses the noncomputable sampler `SampleableType.finsetCoe`, which chooses an
enumeration of the accepted set.

Parts of this file were produced with OpenAI Codex.
-/

open ArkLib.Lattices Real

private def accepted : Finset (Bool × (Fin 4 → Bool)) :=
  Finset.univ.filter fun z ↦ z.2 0 = z.2 1

private theorem accepts_positive : (true, fun _ ↦ true) ∈ accepted := by
  simp [accepted]

noncomputable local instance : SampleableType ↥accepted :=
  SampleableType.finsetCoe accepted ⟨_, accepts_positive⟩

example : Pr{let s ← $ᵗ (Fin 4 → Bool)}[∃ _j : Unit, 7 / 2 < |signedSum (fun _ ↦ (1 : ℝ)) s|]
    ≤ ENNReal.ofReal (2 * exp (-((7 / 2) ^ 2) / (2 * 4))) := by
  simpa using pr_exists_abs_signedSum_gt_le (V := 4) (t := 7 / 2)
    (fun _ : Unit ↦ fun _ : Fin 4 ↦ 1) (by simp) (by norm_num) (by norm_num)

example : 0 < Pr{let z ← $ᵗ ↥accepted}[∃ _j : Unit,
    7 / 2 < |signedSum (fun _ ↦ (1 : ℝ)) z.val.2|] := by
  rw [SampleableType.prEvent_uniformSample_pos_iff]
  exact ⟨⟨_, accepts_positive⟩, (), by norm_num [signedSum]⟩

example : Pr{let z ← $ᵗ ↥accepted}[∃ _j : Unit,
    7 / 2 < |signedSum (fun _ ↦ (1 : ℝ)) z.val.2|] < 1 := by
  have hcard : accepted.card = 16 := by decide
  have h := pr_exists_abs_signedSum_gt_le_of_accepted accepted
    (ρ := 1 / 2) (V := 4) (t := 7 / 2) (by norm_num)
    (by norm_num [hcard, Fintype.card_fun])
    (fun _ _ ↦ fun _ ↦ 1 : Bool → Unit → Fin 4 → ℝ)
    (by simp) (by norm_num) (by norm_num)
  refine lt_of_le_of_lt h ?_
  rw [ENNReal.ofReal_lt_one, Fintype.card_unit, neg_div, Real.exp_neg]
  have he : 4 < exp ((7 / 2) ^ 2 / (2 * 4)) := by
    calc
      _ < exp 1 * exp (1 / 2) := by
        have hhalf := Real.add_one_le_exp (1 / 2)
        nlinarith [Real.exp_one_gt_d9]
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; norm_num
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 / 2), ← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _)]
  norm_num
  linarith

private def acceptedBlocks : Finset (Bool × (Fin 4 × Fin (2 ^ 1) → Bool)) :=
  {true} ×ˢ Finset.univ

noncomputable local instance : SampleableType ↥acceptedBlocks :=
  SampleableType.finsetCoe acceptedBlocks ⟨(true, fun _ ↦ true), by simp [acceptedBlocks]⟩

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

example : Pr{let z ← $ᵗ ↥acceptedBlocks}[∃ u : Fin (2 ^ 1),
    7 < |(((signedResponse (α := 1) 17 (fun _ _ ↦ if z.val.1 then 1 else 0)
      (fun _ _ ↦ 1) z.val.2).1.coeff
      u.val).valMinAbs : ℝ)|] < 1 := by
  have h := pr_exists_abs_signedResponse_gt_le_of_accepted (α := 1) 17 acceptedBlocks
    (ρ := 1 / 2) (κ := 2) (β := 1) (t := 7) (by norm_num)
    (by norm_num [acceptedBlocks, Fintype.card_fun])
    (fun r _ _ ↦ if r then 1 else 0) (fun _ _ ↦ 1)
    (by intro r b; cases r <;> norm_num) (by simp) (by positivity) (by norm_num)
  refine lt_of_le_of_lt h ?_
  rw [ENNReal.ofReal_lt_one, neg_div, Real.exp_neg,
    div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 / 2), ← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _)]
  have he : (8 : ℝ) < exp (7 ^ 2 / (2 * (Fintype.card (Fin 4) * 2 * 1 ^ 2))) := by
    calc
      _ = (2 : ℝ) ^ 3 := by norm_num
      _ < exp 1 ^ 3 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
      _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; norm_num
  linarith
