/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ResultantStaircaseList
import ArkLib.Research.ProximityGap.Frontier.LowerRateExchange

/-! # A rate 1/16 operational floor from resultant counting

The singular highest-jet locus is counted at order two. Factorization is
internal to `ResultantListCounting.card_le`. All-width list safety and
operational existence below have no irreducibility or rank assumptions.
-/
set_option autoImplicit false
namespace ProximityGap.ResultantBlsSixteenth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists StaircaseLists
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile := ⟨67108864,212707713,102,122,320,40,123696384,132817981225598508⟩
def cap (_t : ℕ) : ℕ := 40
def height (_a : ℕ) : ℕ := 320
def budget : ℕ := 8670056356973716426663665517057192959

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem block : TriangularThree.fast 102 122 320 = 123696384 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem cols :
    source (67108864 - 1) (102 * 212707713) 122 320 cap = 132817981225598508 := by
  decide +kernel
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem clip : check cap height 320 40 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem charge : (320 : ℚ) * ResultantListCounting.unitCharge
    (2 ^ 30) 212707713 67108864 67108864 40 320 ≤ (budget : ℚ) := by
  norm_num [ResultantListCounting.unitCharge, dimensionSensitiveIncidenceProduct, budget]

theorem sound : ResultantStaircaseLists.OutputSound profile budget cap height := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, clip, block, cols, by decide, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
/-- One fewer agreement fails only this fixed interpolation source test. -/
theorem boundary : 2 ^ 30 * 123696384 < 132817981225598508 ∧
    source (67108864 - 1) (102 * 212707712) 122 320 cap ≤ 2 ^ 30 * 123696384 := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 3) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 861034111 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 3 = profile.k := by
    rw [prizeDimension,Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 861034111 = 2 ^ 30 - profile.A)]
  apply (sound.all_width D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e) :
    861034112 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 3)
    (by rw [Fintype.card_fin]; decide : 861034111 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e ∧
      861034112 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 3 := by
  obtain ⟨e, he, _, hu⟩ := LowerRateExchange.bracket 2 hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 861034112 = LowerRateExchange.firstFloor 2 + 272701 := by decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.ResultantBlsSixteenth
