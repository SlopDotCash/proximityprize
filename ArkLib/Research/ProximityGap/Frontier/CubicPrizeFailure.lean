/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ProximityGap.GrandChallenges
import ArkLib.Research.ProximityGap.Frontier.CubicSynthesis

/-!
# Quarter-rate list failure in the prize conventions

The common centre from the cubic construction witnesses a strict violation
of the threshold at a specified grid point for every positive width.
-/

namespace ProximityGap.CubicPrizeFailure

open Code Finset
open scoped NNReal ENNReal

set_option maxRecDepth 4096 in
private theorem budget_lt {q s : ℕ} (h : q / 2 ^ 128 < s) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * q < ((s : ℕ∞) : ℝ≥0∞) := by
  have hε : (prizeThreshold : ℝ≥0) = 1 / 2 ^ 128 := by norm_num [prizeThreshold]
  rw [hε, ENat.toENNReal_coe, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    ENNReal.coe_lt_coe, one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
  exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 128)).mp h

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]

/-- At rate one quarter, the prize list-size inequality fails by 794820609 errors. -/
theorem quarter (D : I ↪ F) [hD : ReedSolomon.Smooth D]
    (hn : Fintype.card I = 1073741824) (hq : Fintype.card F < 2 ^ 256)
    (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D (prizeDimension (ι := I) 1) : Set (I → F)))
        (gridPt (ι := I) 794820609 : ℝ) : ℝ≥0∞) := by
  obtain ⟨w, words, hsize, hwords⟩ :=
    CubicSynthesis.quarter_failure D hD.H hD.a hD.h_coset hn hq width (NeZero.pos _)
  have dim : prizeDimension (ι := I) 1 = 268435456 := by
    rw [prizeDimension, hn]
    decide
  rw [dim]
  apply (budget_lt hsize).trans_le
  apply ENat.toENNReal_mono
  rw [← Set.encard_coe_eq_coe_finsetCard]
  let C : Set (I → Fin width → F) :=
    {v | ∀ j, (fun i => v i j) ∈ ReedSolomon.code D 268435456}
  have hsub : (↑words : Set (I → Fin width → F)) ⊆ closeCodewords C w 794820609 := by
    intro v hv
    obtain ⟨hcode, hdist⟩ := hwords v hv
    refine ⟨?_, ?_⟩
    · intro j
      obtain ⟨P, deg, he⟩ := hcode j
      exact ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval P deg he
    · apply le_trans _ hdist
      apply Finset.card_le_card
      intro i hi
      simp only [mem_filter] at hi ⊢
      exact ⟨hi.1, Ne.symm hi.2⟩
  rw [closeCodewords_eq_closeCodewordsRel] at hsub
  have h := encard_le_Lambda_of_subset_closeCodewordsRel hsub
  simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast]
  exact h

#print axioms quarter

end ProximityGap.CubicPrizeFailure
