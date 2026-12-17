/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.RecursiveCappedList
import ArkLib.Research.ProximityGap.Frontier.SaturatedBlsQuarter

/-! # A rate 1/4 list bound from three successive eliminations

At the displayed agreement count, the previous one-step estimate exceeds
the BLS budget on this support. The iterated estimate fits. The source and
the rank bound are checked by kernel reduction, including the one-agreement
boundary for this particular support.
-/
set_option autoImplicit false
namespace ProximityGap.RecursiveQuarter
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists SaturatedCappedSource
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨268435456, 480325332, 206, 166, 367, 55, 1463260527, 1571164027876276029⟩
def budget : ℕ := 152852480866451515624835690687749554366

set_option maxRecDepth 1000000
private def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 206 (367 + 1 - a - j - i) (TriangularThree.allowance 166 i j a))
    (166 + 1 - 3 * a - 2 * j)) ((166 - 3 * a) / 2 + 1)

private theorem row_0 : row 0 = 63683632 := by decide +kernel
private theorem row_1 : row 1 = 61935241 := by decide +kernel
private theorem row_2 : row 2 = 60223056 := by decide +kernel
private theorem row_3 : row 3 = 58536674 := by decide +kernel
private theorem row_4 : row 4 = 56888442 := by decide +kernel
private theorem row_5 : row 5 = 55267412 := by decide +kernel
private theorem row_6 : row 6 = 53683025 := by decide +kernel
private theorem row_7 : row 7 = 52121201 := by decide +kernel
private theorem row_8 : row 8 = 50591328 := by decide +kernel
private theorem row_9 : row 9 = 49079449 := by decide +kernel
private theorem row_10 : row 10 = 47595441 := by decide +kernel
private theorem row_11 : row 11 = 46125452 := by decide +kernel
private theorem row_12 : row 12 = 44679866 := by decide +kernel
private theorem row_13 : row 13 = 43244918 := by decide +kernel
private theorem row_14 : row 14 = 41831517 := by decide +kernel
private theorem row_15 : row 15 = 40425967 := by decide +kernel
private theorem row_16 : row 16 = 39039720 := by decide +kernel
private theorem row_17 : row 17 = 37659131 := by decide +kernel
private theorem row_18 : row 18 = 36296213 := by decide +kernel
private theorem row_19 : row 19 = 34937354 := by decide +kernel
private theorem row_20 : row 20 = 33595146 := by decide +kernel
private theorem row_21 : row 21 = 32255992 := by decide +kernel
private theorem row_22 : row 22 = 30933081 := by decide +kernel
private theorem row_23 : row 23 = 29612813 := by decide +kernel
private theorem row_24 : row 24 = 28308992 := by decide +kernel
private theorem row_25 : row 25 = 27007997 := by decide +kernel
private theorem row_26 : row 26 = 25724265 := by decide +kernel
private theorem row_27 : row 27 = 24444136 := by decide +kernel
private theorem row_28 : row 28 = 23182698 := by decide +kernel
private theorem row_29 : row 29 = 21926234 := by decide +kernel
private theorem row_30 : row 30 = 20690501 := by decide +kernel
private theorem row_31 : row 31 = 19461707 := by decide +kernel
private theorem row_32 : row 32 = 18256296 := by decide +kernel
private theorem row_33 : row 33 = 17060383 := by decide +kernel
private theorem row_34 : row 34 = 15891117 := by decide +kernel
private theorem row_35 : row 35 = 14734502 := by decide +kernel
private theorem row_36 : row 36 = 13608410 := by decide +kernel
private theorem row_37 : row 37 = 12498716 := by decide +kernel
private theorem row_38 : row 38 = 11424033 := by decide +kernel
private theorem row_39 : row 39 = 10370089 := by decide +kernel
private theorem row_40 : row 40 = 9356256 := by decide +kernel
private theorem row_41 : row 41 = 8368097 := by decide +kernel
private theorem row_42 : row 42 = 7425761 := by decide +kernel
private theorem row_43 : row 43 = 6514628 := by decide +kernel
private theorem row_44 : row 44 = 5655642 := by decide +kernel
private theorem row_45 : row 45 = 4833982 := by decide +kernel
private theorem row_46 : row 46 = 4071405 := by decide +kernel
private theorem row_47 : row 47 = 3352871 := by decide +kernel
private theorem row_48 : row 48 = 2700968 := by decide +kernel
private theorem row_49 : row 49 = 2100419 := by decide +kernel
private theorem row_50 : row 50 = 1574661 := by decide +kernel
private theorem row_51 : row 51 = 1108162 := by decide +kernel
private theorem row_52 : row 52 = 725226 := by decide +kernel
private theorem row_53 : row 53 = 410048 := by decide +kernel
private theorem row_54 : row 54 = 187817 := by decide +kernel
private theorem row_55 : row 55 = 42437 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- The kernel adds the full table of certified slices.
private theorem block : TriangularThree.fast 206 166 367 = 1463260527 := by
  change sumTo row 56 = _
  norm_num only [sumTo,
    row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9,
    row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18, row_19,
    row_20, row_21, row_22, row_23, row_24, row_25, row_26, row_27, row_28, row_29,
    row_30, row_31, row_32, row_33, row_34, row_35, row_36, row_37, row_38, row_39,
    row_40, row_41, row_42, row_43, row_44, row_45, row_46, row_47, row_48, row_49,
    row_50, row_51, row_52, row_53, row_54, row_55]

set_option maxHeartbeats 10000000 in
-- The saturated source sum has 368 terms.
private theorem cols :
    source (268435456 - 1) (206 * 480325332) 166 367 55 = 1571164027876276029 := by
  decide +kernel

set_option maxHeartbeats 10000000 in
-- Evaluate the three rational incidence products with exact integer coefficients.
private theorem charge : (367 : ℚ) * RecursiveResultantLists.price
    (2 ^ 30) 480325332 268435456 268435456 3 55 367 ≤ (budget : ℚ) := by
  norm_num [RecursiveResultantLists.price, AllOrderResultantLists.stepPrice,
    dimensionSensitiveIncidenceProduct, budget]

theorem sound : RecursiveCappedLists.OutputSound profile budget := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, block, cols, by decide, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 profile.c profile.v < BlsScalarSubgroup.P := by
  decide +kernel

set_option maxHeartbeats 10000000 in
-- This is a second evaluation of the source sum, one agreement lower.
/-- One fewer agreement fails this fixed source test. -/
theorem boundary : 2 ^ 30 * 1463260527 < 1571164027876276029 ∧
    source (268435456 - 1) (206 * 480325331) 166 367 55 ≤ 2 ^ 30 * 1463260527 := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 1) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 593416492 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 1 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 593416492 = 2 ^ 30 - profile.A)]
  apply (sound.all_width (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e) :
    593416493 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 1)
    (by rw [Fintype.card_fin]; decide : 593416492 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e ∧
      593416493 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 1 := by
  obtain ⟨e, he, _, hu⟩ := SaturatedBlsQuarter.bracket hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 593416493 = 593377011 + 39482 := by decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.RecursiveQuarter
