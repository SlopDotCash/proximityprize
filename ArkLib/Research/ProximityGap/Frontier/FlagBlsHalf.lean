/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FlagStaircaseList
import ArkLib.Research.ProximityGap.Frontier.FlagRankEvaluation
import ArkLib.Research.ProximityGap.Frontier.StaircaseHalfAdaptive
import ArkLib.Research.ProximityGap.Frontier.StaircaseChargeThreshold

/-! # Positive-factor flags improve the unconditional BLS half-rate floor

At length `2^30`, the positive-factor ceiling decreases in the final slices.
The resulting operational floor is 345006491, a gain of 135204 over the
original BLS Lean floor. The written 351392825 floor remains separate.
-/
set_option autoImplicit false
namespace ProximityGap.FlagBlsHalf
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists StaircaseLists
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨536870912,728735334,105,61,142,20,24776983,26604083002366272⟩
def positive (t : ℕ) : ℕ := min (if t < 141 then 61 else 36) (179 - 2 * ((t + 1) / 2))
def height (a : ℕ) : ℕ :=
  if a < 1 then 142 else if a < 13 then 141 else if a < 15 then 140 else
    if a < 16 then 139 else if a < 17 then 138 else if a < 18 then 135 else
    if a < 19 then 132 else 126
def cap (t : ℕ) : ℕ :=
  if t ≤ 126 then 20 else if t ≤ 132 then 18 else if t ≤ 135 then 17 else
    if t ≤ 138 then 16 else if t ≤ 139 then 15 else if t ≤ 140 then 14 else
    if t ≤ 141 then 12 else 0
def budget : ℕ := 154094857729692129924773222237253539776

theorem positive_antitone : Antitone positive := by
  intro a b hab
  unfold positive
  split_ifs <;> omega

set_option maxRecDepth 1000000

set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem front_rank : TriangularThree.fast 105 61 118 = 24484557 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem tail : FlagTriangularThree.tail 105 61 118 positive 24 = 292426 := by
  decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem block : FlagTriangularThree.fast 105 (fun _ => 61) positive 142 = 24776983 := by
  rw [FlagTriangularThree.fast_block 105 61 142 118 24 positive (by decide) (by
    intro t ht
    unfold positive
    split_ifs <;> omega),front_rank,tail]
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem cols : FlagStaircaseLists.source (536870912 - 1) (105 * 728735334)
    142 (fun _ => 61) positive cap = 26604083002366272 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem clip : check cap height 142 20 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem high :
    sumTo (fun a => (height a - a) * (1 + 2 * 536870912 * (height a - a - 1)) ^ 3) 20 =
    7033344355042752607330717199845296674 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem low : sumTo (fun t => t * (1 + 2 * 536870912 * (t - 1)) ^ 2) 143 =
    116634718331476853787731881 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem charge : cost (2 ^ 30) 728735334 536870912 536870912 142 20 3 0 height ≤
    (budget : ℚ) := by
  rw [cost_eq,high,low]
  apply (StaircaseChargeThreshold.charge_le_iff _ _ _ _ _ _).mpr
  norm_num [StaircaseChargeThreshold.numerator, StaircaseChargeThreshold.denominator,budget]

theorem sound :
    FlagStaircaseLists.OutputSound profile budget (fun _ => 61) positive cap height := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,
    (by intro a b _; rfl),positive_antitone,clip,block,cols,by decide,charge⟩
  intro t _
  decide

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
/-- The source surplus is strict; the same fixed shape fails at one fewer agreement. -/
theorem boundary :
    2 ^ 30 * 24776983 < 26604083002366272 ∧
    FlagStaircaseLists.source (536870912 - 1) (105 * 728735333) 142 (fun _ => 61) positive cap ≤
      2 ^ 30 * 24776983 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 0) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 345006490 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = profile.k := by
    rw [prizeDimension,Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 345006490 = 2 ^ 30 - profile.A)]
  apply (sound.all_width D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e) :
    345006491 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 0)
    (by rw [Fintype.card_fin]; decide : 345006490 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e ∧
      max 345006491 (StaircaseHalfAdaptive.adaptiveFloor p) ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 0 := by
  obtain ⟨e,he,hl,hu⟩ := StaircaseHalfAdaptive.bracket hlo hhi D width
  exact ⟨e,he,max_le (floor_of_answer hlo D width he) hl,hu⟩

theorem bls_gain :
    345006491 = StaircaseListBracket.safeErrors BlsScalarSubgroup.P 0 + 1 + 135204 := by
  decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms bls_gain
end
end ProximityGap.FlagBlsHalf
