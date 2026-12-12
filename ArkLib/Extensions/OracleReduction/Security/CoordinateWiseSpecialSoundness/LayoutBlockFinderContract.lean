/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aryaethn

Adapted from Verified-zkEVM/ArkLib PR #1628 (38480091dcc93aafdbc6e42b2d81f1e406d3671e).
-/
module

public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.LayoutBlockFinder

/-! # The single-block finder contract in layout coordinates -/

@[expose] public section

open scoped ENNReal NNReal NNRat

namespace CoordinateWise.Block

variable (B : Block) [∀ u, Fintype (B.Alphabet u)]

/-- **The contract of the block finder at a block.** VCVio's block finder on the coordinates of a
block meets its finder contract at the block's error and arity: every returned set is a block star
of accepted points, and the error is `Block.error` and the cost `Block.arity`. The sampler of the
points makes every alphabet nonempty, which is the hypothesis of `Block.coe_error`. -/
theorem isFinder_blockFinder [∀ u, DecidableEq (B.Alphabet u)] [∀ u, FinEnum (B.Alphabet u)]
    [SampleableType B.Point] :
    Rewinding.IsFinder (fun ρ X => IsBlockSpecialSound B.threshold X ∧ ∀ c ∈ X, ρ c = true)
      (OracleComp.blockFinder (S := B.Alphabet) B.threshold) ((B.error : ℝ≥0) : ℝ≥0∞)
      (B.arity : ℝ≥0∞) := by
  have hne (u : Fin B.width) : Nonempty (B.Alphabet u) :=
    have ⟨x⟩ := SampleableType.nonempty B.Point
    ⟨x u⟩
  have h := OracleComp.isFinder_blockFinder (S := B.Alphabet) B.threshold
  rwa [← B.coe_error hne, ← B.coe_arity] at h

end CoordinateWise.Block
