/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicHalf
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicQuarter
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicEighth
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicSixteenth

/-! # Pinned MCA safety with one cubic top charge (step 1d)

At every rate one note-scale interpolation profile (multiplicity 121 to 151, the full index
triangle truncated at 30 to 43 first-jet layers, every block charged the smaller of its row and
column counts), with the chain of `S16L30Region.line_onecubic`: all top stages of the separant
chain together pay the region degree once at the cubic power of the price and once per later
top stage at the square. The kernel decides each graded row count in separately checked chunks.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30OneCubicProduction

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error counts at tolerance 2^(-128), in sponsor rate order. -/
def safe : Fin 4 → ℕ := ![339297731, 582159338, 744433326, 852074255]

/-- Gains over lane 30's large-profile floors, `S16L30LargeProduction.safe` (stated by value so
that this file does not import the earlier constants modules). -/
theorem gain (j : Fin 4) :
    safe j = ![338165785, 580540356, 742834877, 850690764] j +
      ![1131946, 1618982, 1598449, 1383491] j := by
  fin_cases j <;> decide

variable {p : ℕ} [Fact p.Prime]

/-- Safety at the one-cubic safe counts, on all injective prime-field grids. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (safe j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  fin_cases j
  · exact S16L30OneCubicHalf.safety hlo D
  · exact S16L30OneCubicQuarter.safety hlo D
  · exact S16L30OneCubicEighth.safety hlo D
  · exact S16L30OneCubicSixteenth.safety hlo D

/-- The one-cubic safe counts hold at every positive interleaving width. -/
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

/-- One-cubic pinned lower endpoints with the previously proved failure bounds. -/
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

end ProximityGap.S16L30OneCubicProduction
