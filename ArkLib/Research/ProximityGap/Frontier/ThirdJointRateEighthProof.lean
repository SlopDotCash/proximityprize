/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointEighthColumns
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixEighth

/-! # Unconditional ThirdJointRateEighth bracket at rate 1/8

Discharges both `ThirdJointRateEighth.Counts` obligations purely inside
the Lean kernel (the terminal tail vanishes identically), yielding an
unconditional all-width bracket of `757,046,052` (+24113 safe errors
over `757,021,939`) at length `2^30`, tolerance `2^-128`, and primes
`BlsScalarSubgroup.P ≤ p < 2^256`.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointRateEighthProof
open ReedSolomon ProximityPrize
open scoped NNReal ENNReal
noncomputable section

theorem counts : ThirdJointRateEighth.Counts :=
  ⟨ThirdJointPrefixEighth.prefixRank,
   ThirdJointEighthColumns.columns⟩

variable {p : ℕ} [Fact p.Prime]

theorem safe_unconditional (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 2) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 757046051 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) :=
  ThirdJointRateEighth.safe counts hp D width

theorem bracket_unconditional (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e ∧
      757046052 ≤ e.val ∧ e.val ≤ StaircaseListBracket.ceiling p 2 :=
  ThirdJointRateEighth.bracket counts hlo hhi D width

#print axioms counts
#print axioms safe_unconditional
#print axioms bracket_unconditional
end
end ProximityGap.ThirdJointRateEighthProof
