/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointQuarterColumns
import ArkLib.Research.ProximityGap.Frontier.ThirdJointQuarterTerminal
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixQuarter

/-! # Unconditional ThirdJointRateQuarter bracket at rate 1/4

Discharges all three `ThirdJointRateQuarter.Counts` obligations purely inside
the Lean kernel, yielding an unconditional all-width bracket of
`594,678,544` (+15678 safe errors over `594,662,866`) at length `2^30`,
tolerance `2^-128`, and primes `BlsScalarSubgroup.P ≤ p < 2^256`.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointRateQuarterProof
open ReedSolomon ProximityPrize
open scoped NNReal ENNReal
noncomputable section

theorem counts : ThirdJointRateQuarter.Counts :=
  ⟨ThirdJointPrefixQuarter.prefixRank,
   ThirdJointQuarterTerminal.terminalRank,
   ThirdJointQuarterColumns.columns⟩

variable {p : ℕ} [Fact p.Prime]

theorem safe_unconditional (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 1) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 594678543 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) :=
  ThirdJointRateQuarter.safe counts hp D width

theorem bracket_unconditional (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e ∧
      594678544 ≤ e.val ∧ e.val ≤ StaircaseListBracket.ceiling p 1 :=
  ThirdJointRateQuarter.bracket counts hlo hhi D width

#print axioms counts
#print axioms safe_unconditional
#print axioms bracket_unconditional
end
end ProximityGap.ThirdJointRateQuarterProof
