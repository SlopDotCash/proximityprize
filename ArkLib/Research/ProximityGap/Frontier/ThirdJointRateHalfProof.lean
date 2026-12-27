/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointHalfColumns
import ArkLib.Research.ProximityGap.Frontier.ThirdJointHalfTerminal
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixHalf

/-! # Unconditional ThirdJointRateHalf bracket at rate 1/2

Discharges all three `ThirdJointRateHalf.Counts` obligations purely inside
the Lean kernel, yielding an unconditional all-width bracket of
`347,803,019` (+20,137 safe errors over `347,782,882`) at length `2^30`,
tolerance `2^-128`, and primes `BlsScalarSubgroup.P ≤ p < 2^256`.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointRateHalfProof
open ReedSolomon ProximityPrize
open scoped NNReal ENNReal
noncomputable section

theorem counts : ThirdJointRateHalf.Counts :=
  ⟨ThirdJointPrefixHalf.prefixRank,
   ThirdJointHalfTerminal.terminalRank,
   ThirdJointHalfColumns.columns⟩

variable {p : ℕ} [Fact p.Prime]

theorem safe_unconditional (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 0) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 347803018 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) :=
  ThirdJointRateHalf.safe counts hp D width

theorem bracket_unconditional (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e ∧
      347803019 ≤ e.val ∧ e.val ≤ StaircaseListBracket.ceiling p 0 :=
  ThirdJointRateHalf.bracket counts hlo hhi D width

#print axioms counts
#print axioms safe_unconditional
#print axioms bracket_unconditional
end
end ProximityGap.ThirdJointRateHalfProof
