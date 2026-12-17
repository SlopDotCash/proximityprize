/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SaturatedResultantList
import ArkLib.Research.ProximityGap.Frontier.LowerRateExchange

/-! # An unbounded-degree rate 1/4 operational floor from resultant counting

The singular highest-jet locus is counted at order two. Factorization is
internal to `ResultantListCounting.card_le`. All-width list safety and
operational existence below have no irreducibility or rank assumptions.
-/
set_option autoImplicit false
namespace ProximityGap.SaturatedBlsQuarter
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists SaturatedCappedSource
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile := ⟨268435456,480364814,202,162,360,54,1313168454,1410003893493556991⟩
def budget : ℕ := 150927865424543030515865119686180957374

set_option maxRecDepth 1000000
private def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 202 (360 + 1 - a - j - i) (TriangularThree.allowance 162 i j a))
    (162 + 1 - 3 * a - 2 * j)) ((162 - 3 * a) / 2 + 1)

private theorem row_0 : row 0 = 58499270 := by decide +kernel
private theorem row_1 : row 1 = 56857505 := by decide +kernel
private theorem row_2 : row 2 = 55250817 := by decide +kernel
private theorem row_3 : row 3 = 53669214 := by decide +kernel
private theorem row_4 : row 4 = 52124628 := by decide +kernel
private theorem row_5 : row 5 = 50605725 := by decide +kernel
private theorem row_6 : row 6 = 49121215 := by decide +kernel
private theorem row_7 : row 7 = 47657532 := by decide +kernel
private theorem row_8 : row 8 = 46223754 := by decide +kernel
private theorem row_9 : row 9 = 44806438 := by decide +kernel
private theorem row_10 : row 10 = 43415151 := by decide +kernel
private theorem row_11 : row 11 = 42036555 := by decide +kernel
private theorem row_12 : row 12 = 40680724 := by decide +kernel
private theorem row_13 : row 13 = 39334407 := by decide +kernel
private theorem row_14 : row 14 = 38008203 := by decide +kernel
private theorem row_15 : row 15 = 36688930 := by decide +kernel
private theorem row_16 : row 16 = 35387730 := by decide +kernel
private theorem row_17 : row 17 = 34091472 := by decide +kernel
private theorem row_18 : row 18 = 32811859 := by decide +kernel
private theorem row_19 : row 19 = 31535793 := by decide +kernel
private theorem row_20 : row 20 = 30275556 := by decide +kernel
private theorem row_21 : row 21 = 29018065 := by decide +kernel
private theorem row_22 : row 22 = 27776199 := by decide +kernel
private theorem row_23 : row 23 = 26536872 := by decide +kernel
private theorem row_24 : row 24 = 25313578 := by decide +kernel
private theorem row_25 : row 25 = 24093210 := by decide +kernel
private theorem row_26 : row 26 = 22889895 := by decide +kernel
private theorem row_27 : row 27 = 21690487 := by decide +kernel
private theorem row_28 : row 28 = 20509764 := by decide +kernel
private theorem row_29 : row 29 = 19334523 := by decide +kernel
private theorem row_30 : row 30 = 18180211 := by decide +kernel
private theorem row_31 : row 31 = 17033550 := by decide +kernel
private theorem row_32 : row 32 = 15910674 := by decide +kernel
private theorem row_33 : row 33 = 14798212 := by decide +kernel
private theorem row_34 : row 34 = 13713003 := by decide +kernel
private theorem row_35 : row 35 = 12641565 := by decide +kernel
private theorem row_36 : row 36 = 11601460 := by decide +kernel
private theorem row_37 : row 37 = 10579077 := by decide +kernel
private theorem row_38 : row 38 = 9592719 := by decide +kernel
private theorem row_39 : row 39 = 8628628 := by decide +kernel
private theorem row_40 : row 40 = 7705866 := by decide +kernel
private theorem row_41 : row 41 = 6810510 := by decide +kernel
private theorem row_42 : row 42 = 5962399 := by decide +kernel
private theorem row_43 : row 43 = 5147427 := by decide +kernel
private theorem row_44 : row 44 = 4386228 := by decide +kernel
private theorem row_45 : row 45 = 3664495 := by decide +kernel
private theorem row_46 : row 46 = 3003675 := by decide +kernel
private theorem row_47 : row 47 = 2389242 := by decide +kernel
private theorem row_48 : row 48 = 1843474 := by decide +kernel
private theorem row_49 : row 49 = 1351608 := by decide +kernel
private theorem row_50 : row 50 = 936771 := by decide +kernel
private theorem row_51 : row 51 = 583945 := by decide +kernel
private theorem row_52 : row 52 = 317124 := by decide +kernel
private theorem row_53 : row 53 = 121017 := by decide +kernel
private theorem row_54 : row 54 = 20503 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- The kernel reduces the full production coefficient and rank sums.
private theorem block : TriangularThree.fast 202 162 360 = 1313168454 := by
  change sumTo row 55 = _
  norm_num only [sumTo,
    row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9,
    row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18, row_19,
    row_20, row_21, row_22, row_23, row_24, row_25, row_26, row_27, row_28, row_29,
    row_30, row_31, row_32, row_33, row_34, row_35, row_36, row_37, row_38, row_39,
    row_40, row_41, row_42, row_43, row_44, row_45, row_46, row_47, row_48, row_49,
    row_50, row_51, row_52, row_53, row_54]
set_option maxHeartbeats 10000000 in
-- The kernel reduces the full production coefficient and rank sums.
private theorem cols :
    source (268435456 - 1) (202 * 480364814) 162 360 54 = 1410003893493556991 := by
  decide +kernel
set_option maxHeartbeats 10000000 in
-- The kernel reduces the full production coefficient and rank sums.
private theorem charge : (360 : ℚ) * ResultantListCounting.unitCharge
    (2 ^ 30) 480364814 268435456 268435456 54 360 ≤ (budget : ℚ) := by
  norm_num [ResultantListCounting.unitCharge, dimensionSensitiveIncidenceProduct, budget]

theorem sound : SaturatedResultantLists.OutputSound profile budget := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,block,cols,by decide,charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- The kernel reduces the full production coefficient and rank sums.
/-- One fewer agreement fails only this fixed interpolation source test. -/
theorem boundary : 2 ^ 30 * 1313168454 < 1410003893493556991 ∧
    source (268435456 - 1) (202 * 480364813) 162 360 54 ≤ 2 ^ 30 * 1313168454 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 1) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 593377010 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 1 = profile.k := by
    rw [prizeDimension,Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 593377010 = 2 ^ 30 - profile.A)]
  apply (sound.all_width D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e) :
    593377011 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 1)
    (by rw [Fintype.card_fin]; decide : 593377010 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e ∧
      593377011 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 1 := by
  obtain ⟨e,he,hl,hu⟩ := LowerRateExchange.bracket 0 hlo hhi D width
  exact ⟨e,he,floor_of_answer hlo D width he,hu⟩

theorem gain : 593377011 = 593120906 + 256105 := by decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.SaturatedBlsQuarter
