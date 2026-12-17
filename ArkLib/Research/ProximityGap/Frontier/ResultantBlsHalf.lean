/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ResultantStaircaseList
import ArkLib.Research.ProximityGap.Frontier.FlagBlsHalf104

/-! # A half-rate operational floor from resultant counting

The singular highest-jet locus is counted at order two. Factorization is
internal to `ResultantListCounting.card_le`. All-width list safety and
operational existence below have no irreducibility or rank assumptions.
-/
set_option autoImplicit false
namespace ProximityGap.ResultantBlsHalf
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists StaircaseLists
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile := ⟨536870912,727184321,203,119,272,39,627205993,673457308054218355⟩
def cap (_t : ℕ) : ℕ := 39
def height (_a : ℕ) : ℕ := 272
def budget : ℕ := 152303745467228781456205590954091708125

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem block : TriangularThree.fast 203 119 272 = 627205993 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem cols :
    source (536870912 - 1) (203 * 727184321) 119 272 cap = 673457308054218355 := by
  decide +kernel
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem clip : check cap height 272 39 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
private theorem charge : (272 : ℚ) * ResultantListCounting.unitCharge
    (2 ^ 30) 727184321 536870912 536870912 39 272 ≤ (budget : ℚ) := by
  norm_num [ResultantListCounting.unitCharge, dimensionSensitiveIncidenceProduct, budget]

theorem sound : ResultantStaircaseLists.OutputSound profile budget cap height := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, clip, block, cols, by decide, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- The production-sized coefficient and rank calculations use kernel reduction.
/-- One fewer agreement fails only this fixed interpolation source test. -/
theorem boundary : 2 ^ 30 * 627205993 < 673457308054218355 ∧
    source (536870912 - 1) (203 * 727184320) 119 272 cap ≤ 2 ^ 30 * 627205993 := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 0) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 346557503 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = profile.k := by
    rw [prizeDimension,Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 346557503 = 2 ^ 30 - profile.A)]
  apply (sound.all_width D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e) :
    346557504 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 0)
    (by rw [Fintype.card_fin]; decide : 346557503 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e ∧
      max 346557504 (StaircaseHalfAdaptive.adaptiveFloor p) ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 0 := by
  obtain ⟨e, he, hl, hu⟩ := FlagBlsHalf104.bracket hlo hhi D width
  exact ⟨e,he,max_le (floor_of_answer hlo D width he) ((le_max_right _ _).trans hl),hu⟩

theorem gain : 346557504 = 345008792 + 1548712 := by decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.ResultantBlsHalf
