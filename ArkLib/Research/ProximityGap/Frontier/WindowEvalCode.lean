/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WindowPaddedMca
import ArkLib.Research.ProximityGap.KKH26RegimeSplit
import ArkLib.Research.ProximityGap.Support.DyadicPowerDomain

/-!
# Padded MCA bounds for power-domain evaluation codes

The KKH degree parameter is inclusive. A degree limit of `2^27` therefore uses the
dimension `2^27 + 1` in the eighth-rate window.
-/

set_option autoImplicit false

namespace ProximityGap.WindowPaddedMca

open ArkLib.ProximityGap.KKH26 MCAThresholdLedger
open scoped NNReal ENNReal

variable {p : ℕ} [Fact p.Prime]

/-- Apply the smooth-domain bound to any degree in the indicated dimension window. -/
theorem evalCode_band (g : ZMod p) (hg : orderOf g = 2^30) (hp : p ≤ 2^181)
    (i : Fin 4) {d : ℕ}
    (lo : prizeDimension (ι := Fin (2^30)) i ≤ d + 1)
    (hi : d + 1 < (dim i + 2) * (2^30 / base i)) :
    mcaDeltaStar (F := ZMod p) (evalCode g (2^30) d) (1 / 2^128 : ℝ≥0∞) ≤
      gridPt (ι := Fin (2^30)) (ceiling i) := by
  have h0 := KKH26RegimeSplit.ne_zero_of_orderOf_eq hg
  let u : (ZMod p)ˣ := Units.mk0 g h0
  have hu : orderOf u = 2^30 := by rw [← orderOf_units]; exact hg
  let D := MCADeltaStarLiteralEps.smoothDom p u hu
  let : ReedSolomon.Smooth D := DyadicPowerDomain.smooth u hu
  have domain : KKH26RegimeSplit.powDomain g hg h0 = D := by
    ext j
    exact (MCADeltaStarLiteralEps.smoothDom_apply p u hu j).symm
  rw [KKH26RegimeSplit.evalCode_eq_reedSolomon g hg h0, domain]
  have bad := production_band D (by rwa [ZMod.card]) i lo hi 1
  have tol : ((prizeThreshold : ℝ≥0) : ℝ≥0∞) = 1 / 2^128 := by
    norm_num [prizeThreshold]
  rw [epsMCA_interleaved_eq, tol] at bad
  exact mcaDeltaStar_le_of_bad _ _ bad

/-- Every order-`2^30` generator over every prime field in the 181-bit window
has this upper bound at the literal error tolerance and inclusive degree `2^27`. -/
theorem evalCode_eighth_le (g : ZMod p) (hg : orderOf g = 2^30) (hp : p ≤ 2^181) :
    mcaDeltaStar (F := ZMod p) (evalCode g (2^30) (2^27)) (1 / 2^128 : ℝ≥0∞) ≤
      914358273 / 1073741824 := by
  have bound := evalCode_band g hg hp 2 (d := 2^27)
    (by rw [prizeDimension, Fintype.card_fin]; decide) (by decide)
  have grid : gridPt (ι := Fin (2^30)) (ceiling 2) = 914358273 / 1073741824 := by
    rw [gridPt, Fintype.card_fin, show ceiling 2 = 914358273 by decide]
    norm_num
  exact bound.trans_eq grid

#print axioms evalCode_band
#print axioms evalCode_eighth_le

end ProximityGap.WindowPaddedMca
