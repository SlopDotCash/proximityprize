/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LayeredStaircaseList
import ArkLib.Research.ProximityGap.Frontier.StaircaseHalfAdaptive
import ArkLib.Research.ProximityGap.Frontier.StaircaseChargeThreshold

/-! # An unconditional larger BLS half-rate operational floor

At length `2^30`, the nonrectangular support has weight ceilings 59, 58, 53,
46 on degrees at most 139, 140, 141, 142 respectively. This improves the
BLS first-failure floor by 8461. The written 351392825 bound is separate.
-/
set_option autoImplicit false
namespace ProximityGap.LayeredBlsHalf
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists StaircaseLists
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨536870912,728862077,105,59,142,19,22923146,24613540598990450⟩
def weight (t : ℕ) : ℕ :=
  if t < 140 then 59 else if t = 140 then 58 else if t = 141 then 53 else 46
def height (a : ℕ) : ℕ :=
  if a < 8 then 142 else if a < 13 then 141 else if a < 17 then 140 else
    if a < 18 then 138 else 136
def cap (t : ℕ) : ℕ :=
  if t ≤ 136 then 19 else if t ≤ 138 then 17 else if t ≤ 140 then 16 else
    if t ≤ 141 then 12 else 7
def budget : ℕ := 154087832010777052429757950435850238240

theorem weight_antitone : Antitone weight := by
  intro a b hab
  unfold weight
  split_ifs <;> omega

set_option maxRecDepth 1000000

private theorem fast_step (m v w : ℕ) (W : ℕ → ℕ) (h : v + 1 = w) :
    LayeredTriangularThree.fast m W w = LayeredTriangularThree.fast m W v +
      LayeredTriangularThree.layer m (W w) w := by
  subst w
  rfl
private theorem fast_congr (m v : ℕ) (W U : ℕ → ℕ) (h : ∀ t ≤ v, W t = U t) :
    LayeredTriangularThree.fast m W v = LayeredTriangularThree.fast m U v := by
  simp only [LayeredTriangularThree.fast,sumTo_eq]
  apply Finset.sum_congr rfl
  intro t ht
  rw [h t (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using ht)]
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem rect : TriangularThree.fast 105 59 139 = 22919606 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem edge140 : LayeredTriangularThree.layer 105 58 140 = 2527 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem edge141 : LayeredTriangularThree.layer 105 53 141 = 895 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem edge142 : LayeredTriangularThree.layer 105 46 142 = 118 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem block : LayeredTriangularThree.fast 105 weight 142 = 22923146 := by
  rw [fast_step 105 141 142 weight rfl,fast_step 105 140 141 weight rfl,
    fast_step 105 139 140 weight rfl]
  have hp : LayeredTriangularThree.fast 105 weight 139 =
      LayeredTriangularThree.fast 105 (fun _ => 59) 139 :=
    fast_congr 105 139 weight (fun _ => 59) (by intro t ht; exact ite_eq_left (by omega))
  rw [hp,LayeredTriangularThree.constant_fast,
    show weight 140=58 by decide, show weight 141=53 by decide,
    show weight 142=46 by decide]
  rw [rect,edge140,edge141,edge142]
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem cols : LayeredStaircaseLists.source (536870912 - 1) (105 * 728862077)
    142 weight cap = 24613540598990450 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem clip : check cap height 142 19 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem high :
    sumTo (fun a => (height a - a) * (1 + 2 * 536870912 * (height a - a - 1)) ^ 3) 19 =
    7046970645780039197942664491020847560 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem low : sumTo (fun t => t * (1 + 2 * 536870912 * (t - 1)) ^ 2) 143 =
    116634718331476853787731881 := by decide +kernel
set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
private theorem charge : cost (2 ^ 30) 728862077 536870912 536870912 142 19 3 0 height ≤
    (budget : ℚ) := by
  rw [cost_eq,high,low]
  apply (StaircaseChargeThreshold.charge_le_iff _ _ _ _ _ _).mpr
  norm_num [StaircaseChargeThreshold.numerator, StaircaseChargeThreshold.denominator,budget]

theorem sound : LayeredStaircaseLists.OutputSound profile budget weight cap height := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,
    weight_antitone,clip,block,cols,by decide,charge⟩
  intro t _
  unfold weight
  split_ifs <;> decide

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- Kernel reduction evaluates the full production profile for this certificate.
/-- The source surplus is strict; the same fixed shape fails at one fewer agreement. -/
theorem boundary :
    2 ^ 30 * 22923146 < 24613540598990450 ∧
    LayeredStaircaseLists.source (536870912 - 1) (105 * 728862076) 142 weight cap ≤
      2 ^ 30 * 22923146 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 0) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 344879747 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = profile.k := by
    rw [prizeDimension,Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 344879747 = 2 ^ 30 - profile.A)]
  apply (sound.all_width D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e) :
    344879748 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 0)
    (by rw [Fintype.card_fin]; decide : 344879747 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e ∧
      max 344879748 (StaircaseHalfAdaptive.adaptiveFloor p) ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 0 := by
  obtain ⟨e,he,hl,hu⟩ := StaircaseHalfAdaptive.bracket hlo hhi D width
  exact ⟨e,he,max_le (floor_of_answer hlo D width he) hl,hu⟩

theorem bls_gain :
    344879748 = StaircaseListBracket.safeErrors BlsScalarSubgroup.P 0 + 1 + 8461 := by
  decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms bls_gain
end
end ProximityGap.LayeredBlsHalf
