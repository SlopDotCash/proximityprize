/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.Cubic18Half
import ArkLib.Research.ProximityGap.Frontier.Cubic18Quarter
import ArkLib.Research.ProximityGap.Frontier.Cubic18Eighth
import ArkLib.Research.ProximityGap.Frontier.Cubic18Sixteenth

/-! # MCA bounds at four rates with nested jet support -/
set_option autoImplicit false
namespace ProximityGap.Cubic18
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

def safe : Fin 4 → ℕ := ![339863060, 582921400, 744940681, 852453928]
def ceiling : Fin 4 → ℕ := ![520093677, 792723457, 926941185, 1000341505]

/-- Compare by value with S16L30OneCubicProduction.safe. -/
theorem gain (j : Fin 4) :
    safe j = ![339297731, 582159338, 744433326, 852074255] j +
      ![565329, 762062, 507355, 379673] j := by
  fin_cases j <;> decide

variable {p : ℕ} [Fact p.Prime]

theorem all_width (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) (safe j)) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  fin_cases j
  · exact Half.all_width hlo D width
  · exact Quarter.all_width hlo D width
  · exact Eighth.all_width hlo D width
  · exact Sixteenth.all_width hlo D width

theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe j + 1 ≤ e.val ∧ e.val ≤ ceiling j := by
  fin_cases j
  · exact Half.production hlo hhi D
  · exact Quarter.production hlo hhi D
  · exact Eighth.production hlo hhi D
  · exact Sixteenth.production hlo hhi D

end ProximityGap.Cubic18
