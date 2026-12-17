/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FlagStaircaseList
import ArkLib.Research.ProximityGap.Frontier.ConstantFlagRank
import ArkLib.Research.ProximityGap.Frontier.LowerRateExchange
import ArkLib.Research.ProximityGap.Frontier.StaircaseChargeThreshold

/-! # Two-ceiling operational list floor at rate 1/16

A constant cap on positive-order jet factors improves the BLS-band floor
from 860761411 to 860761853. No smoothness is needed for safety.
The bracket uses smoothness only to inherit existence and the upper endpoint.
-/
set_option autoImplicit false
namespace ProximityGap.FlagBlsSixteenth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists StaircaseLists
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile := ⟨67108864,212979972,93,110,294,36,76631054,82281968312820579⟩
def height (a : ℕ) : ℕ :=
  if a < 6 then 294 else
  if a < 16 then 293 else
  if a < 20 then 292 else
  if a < 23 then 291 else
  if a < 25 then 290 else
  if a < 26 then 289 else
  if a < 27 then 288 else
  if a < 28 then 287 else
  if a < 29 then 285 else
  if a < 30 then 283 else
  if a < 31 then 281 else
  if a < 32 then 276 else
  if a < 33 then 272 else
  if a < 34 then 263 else
  if a < 35 then 251 else 238
def cap (t : ℕ) : ℕ :=
  if t ≤ 238 then 36 else
  if t ≤ 251 then 34 else
  if t ≤ 263 then 33 else
  if t ≤ 272 then 32 else
  if t ≤ 276 then 31 else
  if t ≤ 281 then 30 else
  if t ≤ 283 then 29 else
  if t ≤ 285 then 28 else
  if t ≤ 287 then 27 else
  if t ≤ 288 then 26 else
  if t ≤ 289 then 25 else
  if t ≤ 290 then 24 else
  if t ≤ 291 then 22 else
  if t ≤ 292 then 19 else
  if t ≤ 293 then 15 else 5
def budget : ℕ := 154094589600551646889683475673234995843

set_option maxRecDepth 1000000

set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem block :
    FlagTriangularThree.fast 93 (fun _ => 110) (fun _ => 105) 294 = 76631054 := by
  rw [ConstantFlagRank.fast_eq]
  decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem cols : FlagStaircaseLists.source (67108864 - 1) (93 * 212979972)
    294 (fun _ => 110) (fun _ => 105) cap = 82281968312820579 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem clip : check cap height 294 36 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem high :
    sumTo (fun a => (height a - a) * (1 + 2 * 67108864 * (height a - a - 1)) ^ 3) 36 =
    468901705216063649900990317188883938 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem low :
    sumTo (fun t => t * (1 + 2 * 67108864 * (t - 1)) ^ 2) 295 =
    33570526980475960615283045 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem charge : cost (2 ^ 30) 212979972 67108864 67108864 294 36 3 0 height ≤
    (budget : ℚ) := by
  rw [cost_eq,high,low]
  apply (StaircaseChargeThreshold.charge_le_iff _ _ _ _ _ _).mpr
  norm_num [StaircaseChargeThreshold.numerator, StaircaseChargeThreshold.denominator,budget]

theorem sound :
    FlagStaircaseLists.OutputSound profile budget (fun _ => 110) (fun _ => 105) cap height := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,
    (by intro a b _; rfl),(by intro a b _; rfl),clip,block,cols,by decide,charge⟩
  intro t _
  decide

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
/-- One fewer agreement fails this fixed source certificate, not necessarily list safety. -/
theorem boundary :
    2 ^ 30 * 76631054 < 82281968312820579 ∧
    FlagStaircaseLists.source (67108864 - 1) (93 * 212979971)
      294 (fun _ => 110) (fun _ => 105) cap ≤
      2 ^ 30 * 76631054 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 3) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 860761852 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 3 = profile.k := by
    rw [prizeDimension,Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 860761852 = 2 ^ 30 - profile.A)]
  apply (sound.all_width D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Any operational first failure is at least the new floor. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e) :
    860761853 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 3)
    (by rw [Fintype.card_fin]; decide : 860761852 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional operational answer on every smooth domain in the sponsor band. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e ∧
      860761853 ≤ e.val ∧ e.val ≤ StaircaseListBracket.ceiling p 3 := by
  obtain ⟨e,he,_,hu⟩ := LowerRateExchange.bracket 2 hlo hhi D width
  exact ⟨e,he,floor_of_answer hlo D width he,hu⟩

theorem gain : 860761853 = LowerRateExchange.firstFloor 2 + 442 := by
  decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.FlagBlsSixteenth
