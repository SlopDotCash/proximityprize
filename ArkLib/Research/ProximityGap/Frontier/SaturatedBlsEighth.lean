/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.UnrestrictedResultantList
import ArkLib.Research.ProximityGap.Frontier.LowerRateExchange

/-! # An unbounded-degree rate 1/8 operational floor from resultant counting

The singular highest-jet locus is counted at order two. Factorization is
internal to `ResultantListCounting.card_le`. All-width list safety and
operational existence below have no irreducibility or rank assumptions.
-/
set_option autoImplicit false
namespace ProximityGap.SaturatedBlsEighth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists UnrestrictedResultantLists
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile := ⟨134217728,317838248,200,198,471,65,2101140585,2256082540039949390⟩
def budget : ℕ := 153220408780339146020199256822915985445

set_option maxRecDepth 1000000
private def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 200 (471 + 1 - a - j - i) (TriangularThree.allowance 198 i j a))
    (198 + 1 - 3 * a - 2 * j)) ((198 - 3 * a) / 2 + 1)

private theorem row_0 : row 0 = 78380626 := by decide +kernel
private theorem row_1 : row 1 = 76473246 := by decide +kernel
private theorem row_2 : row 2 = 74594011 := by decide +kernel
private theorem row_3 : row 3 = 72732840 := by decide +kernel
private theorem row_4 : row 4 = 70900150 := by decide +kernel
private theorem row_5 : row 5 = 69085953 := by decide +kernel
private theorem row_6 : row 6 = 67300825 := by decide +kernel
private theorem row_7 : row 7 = 65534853 := by decide +kernel
private theorem row_8 : row 8 = 63798790 := by decide +kernel
private theorem row_9 : row 9 = 62082780 := by decide +kernel
private theorem row_10 : row 10 = 60397771 := by decide +kernel
private theorem row_11 : row 11 = 58733946 := by decide +kernel
private theorem row_12 : row 12 = 57102466 := by decide +kernel
private theorem row_13 : row 13 = 55493535 := by decide +kernel
private theorem row_14 : row 14 = 53918545 := by decide +kernel
private theorem row_15 : row 15 = 52367703 := by decide +kernel
private theorem row_16 : row 16 = 50852650 := by decide +kernel
private theorem row_17 : row 17 = 49363175 := by decide +kernel
private theorem row_18 : row 18 = 47908596 := by decide +kernel
private theorem row_19 : row 19 = 46475556 := by decide +kernel
private theorem row_20 : row 20 = 45072822 := by decide +kernel
private theorem row_21 : row 21 = 43687166 := by decide +kernel
private theorem row_22 : row 22 = 42327838 := by decide +kernel
private theorem row_23 : row 23 = 40981721 := by decide +kernel
private theorem row_24 : row 24 = 39658566 := by decide +kernel
private theorem row_25 : row 25 = 38345349 := by decide +kernel
private theorem row_26 : row 26 = 37052340 := by decide +kernel
private theorem row_27 : row 27 = 35766590 := by decide +kernel
private theorem row_28 : row 28 = 34498906 := by decide +kernel
private theorem row_29 : row 29 = 33236396 := by decide +kernel
private theorem row_30 : row 30 = 31990422 := by decide +kernel
private theorem row_31 : row 31 = 30748131 := by decide +kernel
private theorem row_32 : row 32 = 29521458 := by decide +kernel
private theorem row_33 : row 33 = 28297571 := by decide +kernel
private theorem row_34 : row 34 = 27088996 := by decide +kernel
private theorem row_35 : row 35 = 25882904 := by decide +kernel
private theorem row_36 : row 36 = 24692430 := by decide +kernel
private theorem row_37 : row 37 = 23504730 := by decide +kernel
private theorem row_38 : row 38 = 22333566 := by decide +kernel
private theorem row_39 : row 39 = 21166061 := by decide +kernel
private theorem row_40 : row 40 = 20016622 := by decide +kernel
private theorem row_41 : row 41 = 18872321 := by decide +kernel
private theorem row_42 : row 42 = 17748228 := by decide +kernel
private theorem row_43 : row 43 = 16631346 := by decide +kernel
private theorem row_44 : row 44 = 15537426 := by decide +kernel
private theorem row_45 : row 45 = 14453384 := by decide +kernel
private theorem row_46 : row 46 = 13395670 := by decide +kernel
private theorem row_47 : row 47 = 12351095 := by decide +kernel
private theorem row_48 : row 48 = 11336826 := by decide +kernel
private theorem row_49 : row 49 = 10339551 := by decide +kernel
private theorem row_50 : row 50 = 9377172 := by decide +kernel
private theorem row_51 : row 51 = 8436236 := by decide +kernel
private theorem row_52 : row 52 = 7535398 := by decide +kernel
private theorem row_53 : row 53 = 6661046 := by decide +kernel
private theorem row_54 : row 54 = 5832606 := by decide +kernel
private theorem row_55 : row 55 = 5036289 := by decide +kernel
private theorem row_56 : row 56 = 4292310 := by decide +kernel
private theorem row_57 : row 57 = 3586685 := by decide +kernel
private theorem row_58 : row 58 = 2940436 := by decide +kernel
private theorem row_59 : row 59 = 2339366 := by decide +kernel
private theorem row_60 : row 60 = 1805322 := by decide +kernel
private theorem row_61 : row 61 = 1323876 := by decide +kernel
private theorem row_62 : row 62 = 917718 := by decide +kernel
private theorem row_63 : row 63 = 572171 := by decide +kernel
private theorem row_64 : row 64 = 310786 := by decide +kernel
private theorem row_65 : row 65 = 118619 := by decide +kernel
private theorem row_66 : row 66 = 20100 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- Reduce the production-sized coefficient or rank sums in the kernel.
private theorem block : TriangularThree.fast 200 198 471 = 2101140585 := by
  change sumTo row 67 = _
  norm_num only [sumTo,
    row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9,
    row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18, row_19,
    row_20, row_21, row_22, row_23, row_24, row_25, row_26, row_27, row_28, row_29,
    row_30, row_31, row_32, row_33, row_34, row_35, row_36, row_37, row_38, row_39,
    row_40, row_41, row_42, row_43, row_44, row_45, row_46, row_47, row_48, row_49,
    row_50, row_51, row_52, row_53, row_54, row_55, row_56, row_57, row_58, row_59,
    row_60, row_61, row_62, row_63, row_64, row_65, row_66]
set_option maxHeartbeats 10000000 in
-- Reduce the production-sized coefficient or rank sums in the kernel.
private theorem cols :
    source (134217728 - 1) (200 * 317838248) 198 471 65 = 2256082540039949390 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- Reduce the production-sized coefficient or rank sums in the kernel.
private theorem charge : (471 : ℚ) * ResultantListCounting.unitCharge
    (2 ^ 30) 317838248 134217728 134217728 65 471 ≤ (budget : ℚ) := by
  norm_num [ResultantListCounting.unitCharge, dimensionSensitiveIncidenceProduct, budget]

theorem sound : UnrestrictedResultantLists.OutputSound profile budget := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    block, cols, by decide, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- Reduce the production-sized coefficient or rank sums in the kernel.
/-- One fewer agreement fails only this fixed interpolation source test. -/
theorem boundary : 2 ^ 30 * 2101140585 < 2256082540039949390 ∧
    source (134217728 - 1) (200 * 317838247) 198 471 65 ≤ 2 ^ 30 * 2101140585 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 2) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 755903576 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 2 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 755903576 = 2 ^ 30 - profile.A)]
  apply (sound.all_width D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e) :
    755903577 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 2)
    (by rw [Fintype.card_fin]; decide : 755903576 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e ∧
      755903577 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 2 := by
  obtain ⟨e, he, _, hu⟩ := LowerRateExchange.bracket 1 hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 755903577 = 755056943 + 846634 := by decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.SaturatedBlsEighth
