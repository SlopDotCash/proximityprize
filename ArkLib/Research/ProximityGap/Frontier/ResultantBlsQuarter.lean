/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ResultantStaircaseList
import ArkLib.Research.ProximityGap.Frontier.LowerRateExchange

/-! # A rate 1/4 operational floor from resultant counting

The singular highest-jet locus is counted at order two. Factorization is
internal to `ResultantListCounting.card_le`. All-width list safety and
operational existence below have no irreducibility or rank assumptions.
-/
set_option autoImplicit false
namespace ProximityGap.ResultantBlsQuarter
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists StaircaseLists
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile := ⟨268435456,480620919,180,145,320,48,752835495,808350960980555250⟩
def cap (_t : ℕ) : ℕ := 48
def height (_a : ℕ) : ℕ := 320
def budget : ℕ := 91572893653523228364334405785754724131

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem block : TriangularThree.fast 180 145 320 = 752835495 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem cols :
    source (268435456 - 1) (180 * 480620919) 145 320 cap = 808350960980555250 := by
  decide +kernel
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem clip : check cap height 320 48 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem charge : (320 : ℚ) * ResultantListCounting.unitCharge
    (2 ^ 30) 480620919 268435456 268435456 48 320 ≤ (budget : ℚ) := by
  norm_num [ResultantListCounting.unitCharge, dimensionSensitiveIncidenceProduct, budget]

theorem sound : ResultantStaircaseLists.OutputSound profile budget cap height := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, clip, block, cols, by decide, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
/-- One fewer agreement fails only this fixed interpolation source test. -/
theorem boundary : 2 ^ 30 * 752835495 < 808350960980555250 ∧
    source (268435456 - 1) (180 * 480620918) 145 320 cap ≤ 2 ^ 30 * 752835495 := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 1) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 593120905 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 1 = profile.k := by
    rw [prizeDimension,Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 593120905 = 2 ^ 30 - profile.A)]
  apply (sound.all_width D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e) :
    593120906 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 1)
    (by rw [Fintype.card_fin]; decide : 593120905 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e ∧
      593120906 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 1 := by
  obtain ⟨e, he, _, hu⟩ := LowerRateExchange.bracket 0 hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 593120906 = LowerRateExchange.firstFloor 0 + 1829137 := by decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.ResultantBlsQuarter
