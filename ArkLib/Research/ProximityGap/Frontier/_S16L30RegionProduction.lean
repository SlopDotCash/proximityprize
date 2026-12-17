/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionCubic
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionShaped
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaProduction

/-! # Region-priced pinned MCA safety, best profile at each rate

The cubic-parent profile is used at quarter rate and the shaped profile at the other rates
(they coincide at half rate). Second-order stages are charged with the least of the bidegree
price and the index-capped region price (`S16L30Region.stageCharge`). This formalises steps 1b
and 1c of the written MCA chain for second-order stages on top of the Lean interpolation
profiles; it does not formalise any written floor.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30RegionProduction

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error counts at tolerance 2^(-128), in sponsor rate order. -/
def safe : Fin 4 → ℕ := ![335959853, 578055009, 740684153, 849317017]

/-- Gains over lane 27's best pinned counts `S16L27PinnedShiftedProduction.safe`
(`335774564, 577781914, 740334393, 848899590`). -/
theorem gain (j : Fin 4) :
    safe j = ![335774564, 577781914, 740334393, 848899590] j +
      ![185289, 273095, 349760, 417427] j := by
  fin_cases j <;> decide

variable {p : ℕ} [Fact p.Prime]

/-- Safety at the region-priced pinned safe count, on all injective prime-field grids. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (safe j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  fin_cases j
  · exact S16L30RegionShaped.safety hlo D 0
  · exact S16L30RegionCubic.safety hlo D 1
  · exact S16L30RegionShaped.safety hlo D 2
  · exact S16L30RegionShaped.safety hlo D 3

/-- The region-priced safe counts hold at every positive interleaving width. -/
theorem all_width (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) (safe j)) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D j

/-- Region-priced pinned lower endpoints with the previously proved failure bounds. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe j + 1 ≤ e.val ∧ e.val ≤ CubicParentMca.ceiling j := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hu⟩ := CubicParentMca.production hlo hhi D j
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; fin_cases j <;> decide)
    (safety hlo D j) he, hu⟩

#print axioms gain
#print axioms safety
#print axioms all_width
#print axioms production

end ProximityGap.S16L30RegionProduction
