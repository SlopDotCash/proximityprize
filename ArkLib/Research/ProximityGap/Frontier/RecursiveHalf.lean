/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.RecursiveCappedList
import ArkLib.Research.ProximityGap.Frontier.ResultantBlsHalf

/-! # A rate 1/2 list bound from three successive eliminations

At the displayed agreement count, the previous one-step estimate exceeds
the BLS budget on this support. The iterated estimate fits. The source and
the rank bound are checked by kernel reduction, including the one-agreement
boundary for this particular support.
-/
set_option autoImplicit false
namespace ProximityGap.RecursiveHalf
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists SaturatedCappedSource
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨536870912, 727179293, 203, 119, 273, 39, 627245396, 673499616526687275⟩
def budget : ℕ := 152688064847577740546876680236246011208

set_option maxRecDepth 1000000
private def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 203 (273 + 1 - a - j - i) (TriangularThree.allowance 119 i j a))
    (119 + 1 - 3 * a - 2 * j)) ((119 - 3 * a) / 2 + 1)

private theorem row_0 : row 0 = 37972690 := by decide +kernel
private theorem row_1 : row 1 = 36657011 := by decide +kernel
private theorem row_2 : row 2 = 35345545 := by decide +kernel
private theorem row_3 : row 3 = 34050073 := by decide +kernel
private theorem row_4 : row 4 = 32757457 := by decide +kernel
private theorem row_5 : row 5 = 31480046 := by decide +kernel
private theorem row_6 : row 6 = 30204712 := by decide +kernel
private theorem row_7 : row 7 = 28944390 := by decide +kernel
private theorem row_8 : row 8 = 27685944 := by decide +kernel
private theorem row_9 : row 9 = 26442913 := by decide +kernel
private theorem row_10 : row 10 = 25202135 := by decide +kernel
private theorem row_11 : row 11 = 23977771 := by decide +kernel
private theorem row_12 : row 12 = 22756615 := by decide +kernel
private theorem row_13 : row 13 = 21553468 := by decide +kernel
private theorem row_14 : row 14 = 20355062 := by decide +kernel
private theorem row_15 : row 15 = 19176856 := by decide +kernel
private theorem row_16 : row 16 = 18005502 := by decide +kernel
private theorem row_17 : row 17 = 16857135 := by decide +kernel
private theorem row_18 : row 18 = 15718309 := by decide +kernel
private theorem row_19 : row 19 = 14605853 := by decide +kernel
private theorem row_20 : row 20 = 13506205 := by decide +kernel
private theorem row_21 : row 21 = 12436906 := by decide +kernel
private theorem row_22 : row 22 = 11384260 := by decide +kernel
private theorem row_23 : row 23 = 10366538 := by decide +kernel
private theorem row_24 : row 24 = 9369892 := by decide +kernel
private theorem row_25 : row 25 = 8413341 := by decide +kernel
private theorem row_26 : row 26 = 7482867 := by decide +kernel
private theorem row_27 : row 27 = 6598255 := by decide +kernel
private theorem row_28 : row 28 = 5745303 := by decide +kernel
private theorem row_29 : row 29 = 4944588 := by decide +kernel
private theorem row_30 : row 30 = 4181710 := by decide +kernel
private theorem row_31 : row 31 = 3478056 := by decide +kernel
private theorem row_32 : row 32 = 2819010 := by decide +kernel
private theorem row_33 : row 33 = 2226787 := by decide +kernel
private theorem row_34 : row 34 = 1686537 := by decide +kernel
private theorem row_35 : row 35 = 1221321 := by decide +kernel
private theorem row_36 : row 36 = 816037 := by decide +kernel
private theorem row_37 : row 37 = 494610 := by decide +kernel
private theorem row_38 : row 38 = 241668 := by decide +kernel
private theorem row_39 : row 39 = 82018 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- The kernel adds the full table of certified slices.
private theorem block : TriangularThree.fast 203 119 273 = 627245396 := by
  change sumTo row 40 = _
  norm_num only [sumTo,
    row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9,
    row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18, row_19,
    row_20, row_21, row_22, row_23, row_24, row_25, row_26, row_27, row_28, row_29,
    row_30, row_31, row_32, row_33, row_34, row_35, row_36, row_37, row_38, row_39]

set_option maxHeartbeats 10000000 in
-- The saturated source sum has 274 terms.
private theorem cols :
    source (536870912 - 1) (203 * 727179293) 119 273 39 = 673499616526687275 := by
  decide +kernel

set_option maxHeartbeats 10000000 in
-- Evaluate the three rational incidence products with exact integer coefficients.
private theorem charge : (273 : ℚ) * RecursiveResultantLists.price
    (2 ^ 30) 727179293 536870912 536870912 3 39 273 ≤ (budget : ℚ) := by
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
theorem boundary : 2 ^ 30 * 627245396 < 673499616526687275 ∧
    source (536870912 - 1) (203 * 727179292) 119 273 39 ≤ 2 ^ 30 * 627245396 := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 0) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 346562531 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 346562531 = 2 ^ 30 - profile.A)]
  apply (sound.all_width (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e) :
    346562532 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 0)
    (by rw [Fintype.card_fin]; decide : 346562531 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e ∧
      max 346562532 (StaircaseHalfAdaptive.adaptiveFloor p) ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 0 := by
  obtain ⟨e, he, hl, hu⟩ := ResultantBlsHalf.bracket hlo hhi D width
  exact ⟨e, he, max_le (floor_of_answer hlo D width he) ((le_max_right _ _).trans hl), hu⟩

theorem gain : 346562532 = 346557504 + 5028 := by decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.RecursiveHalf
