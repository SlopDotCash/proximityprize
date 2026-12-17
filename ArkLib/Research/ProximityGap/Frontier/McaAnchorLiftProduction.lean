/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftNorm
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftMass
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftPalette

/-! # A strict half-rate MCA failure at 520,093,694 errors -/
set_option autoImplicit false
namespace ProximityGap.McaAnchorLift
open Code ProximityPrize
open scoped NNReal ENNReal

/-- All finite fields below the sponsor cap, all smooth domains of the benchmark
length and every positive interleaving width. This bounds the first failure above. -/
theorem production {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2^30)
    (field : Fintype.card F < 2^256) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) 520093694) :=
  of_counts mass_lower palette_upper D hn field width

#print axioms production
end ProximityGap.McaAnchorLift
