/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FlagStaircaseList
import ArkLib.Research.ProximityGap.Frontier.ConstantFlagRank
import ArkLib.Research.ProximityGap.Frontier.LowerRateExchange
import ArkLib.Research.ProximityGap.Frontier.StaircaseChargeThreshold

/-! # Two-ceiling operational list floor at rate 1/8

A constant cap on positive-order jet factors improves the BLS-band floor
from 753993260 to 753993936. No smoothness is needed for safety.
The bracket uses smoothness only to inherit existence and the upper endpoint.
-/
set_option autoImplicit false
namespace ProximityGap.FlagBlsEighth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists StaircaseLists
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile := ⟨134217728,319747889,97,95,230,31,58973141,63321928241528610⟩
def height (a : ℕ) : ℕ :=
  if a < 8 then 230 else
  if a < 16 then 229 else
  if a < 19 then 228 else
  if a < 21 then 227 else
  if a < 23 then 226 else
  if a < 24 then 225 else
  if a < 25 then 223 else
  if a < 26 then 222 else
  if a < 27 then 219 else
  if a < 28 then 216 else
  if a < 29 then 210 else
  if a < 30 then 201 else 193
def cap (t : ℕ) : ℕ :=
  if t ≤ 193 then 31 else
  if t ≤ 201 then 29 else
  if t ≤ 210 then 28 else
  if t ≤ 216 then 27 else
  if t ≤ 219 then 26 else
  if t ≤ 222 then 25 else
  if t ≤ 223 then 24 else
  if t ≤ 225 then 23 else
  if t ≤ 226 then 22 else
  if t ≤ 227 then 20 else
  if t ≤ 228 then 18 else
  if t ≤ 229 then 15 else 7
def budget : ℕ := 154094875022335601509511051685784972560

set_option maxRecDepth 1000000

set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem block :
    FlagTriangularThree.fast 97 (fun _ => 95) (fun _ => 91) 230 = 58973141 := by
  rw [ConstantFlagRank.fast_eq]
  decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem cols : FlagStaircaseLists.source (134217728 - 1) (97 * 319747889)
    230 (fun _ => 95) (fun _ => 91) cap = 63321928241528610 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem clip : check cap height 230 31 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem high :
    sumTo (fun a => (height a - a) * (1 + 2 * 134217728 * (height a - a - 1)) ^ 3) 31 =
    1186609993866044905481818730171210090 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem low :
    sumTo (fun t => t * (1 + 2 * 134217728 * (t - 1)) ^ 2) 231 =
    50264601944513515471529925 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
private theorem charge : cost (2 ^ 30) 319747889 134217728 134217728 230 31 3 0 height ≤
    (budget : ℚ) := by
  rw [cost_eq,high,low]
  apply (StaircaseChargeThreshold.charge_le_iff _ _ _ _ _ _).mpr
  norm_num [StaircaseChargeThreshold.numerator, StaircaseChargeThreshold.denominator,budget]

theorem sound :
    FlagStaircaseLists.OutputSound profile budget (fun _ => 95) (fun _ => 91) cap height := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,
    (by intro a b _; rfl),(by intro a b _; rfl),clip,block,cols,by decide,charge⟩
  intro t _
  decide

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- Kernel evaluation of the production profile needs more than the default limit.
/-- One fewer agreement fails this fixed source certificate, not necessarily list safety. -/
theorem boundary :
    2 ^ 30 * 58973141 < 63321928241528610 ∧
    FlagStaircaseLists.source (134217728 - 1) (97 * 319747888)
      230 (fun _ => 95) (fun _ => 91) cap ≤
      2 ^ 30 * 58973141 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 2) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 753993935 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 2 = profile.k := by
    rw [prizeDimension,Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 753993935 = 2 ^ 30 - profile.A)]
  apply (sound.all_width D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Any operational first failure is at least the new floor. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e) :
    753993936 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 2)
    (by rw [Fintype.card_fin]; decide : 753993935 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional operational answer on every smooth domain in the sponsor band. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e ∧
      753993936 ≤ e.val ∧ e.val ≤ StaircaseListBracket.ceiling p 2 := by
  obtain ⟨e,he,_,hu⟩ := LowerRateExchange.bracket 1 hlo hhi D width
  exact ⟨e,he,floor_of_answer hlo D width he,hu⟩

theorem gain : 753993936 = LowerRateExchange.firstFloor 1 + 676 := by
  decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.FlagBlsEighth
