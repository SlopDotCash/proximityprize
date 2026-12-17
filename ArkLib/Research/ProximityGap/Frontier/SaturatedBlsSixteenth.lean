/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.UnrestrictedResultantList
import ArkLib.Research.ProximityGap.Frontier.WideSixteenthRank0
import ArkLib.Research.ProximityGap.Frontier.WideSixteenthRank1
import ArkLib.Research.ProximityGap.Frontier.WideSixteenthRank2
import ArkLib.Research.ProximityGap.Frontier.WideSixteenthRank3
import ArkLib.Research.ProximityGap.Frontier.LowerRateExchange

/-! # An unbounded-degree rate 1/16 operational floor from resultant counting

The singular highest-jet locus is counted at order two. Factorization is
internal to `ResultantListCounting.card_le`. All-width list safety and
operational existence below have no irreducibility or rank assumptions.
-/
set_option autoImplicit false
namespace ProximityGap.SaturatedBlsSixteenth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists UnrestrictedResultantLists
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile := ⟨67108864,211429663,190,228,594,74,2648109556,2843385997093709304⟩
def budget : ℕ := 153972883308768517945671336189783822799

set_option maxRecDepth 1000000
private def rankRow (m W v a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice m (v + 1 - a - j - i) (TriangularThree.allowance W i j a))
    (W + 1 - 3 * a - 2 * j)) ((W - 3 * a) / 2 + 1)

private theorem fast_rows (m W v : ℕ) :
    TriangularThree.fast m W v = sumTo (rankRow m W v) (W / 3 + 1) := rfl

set_option maxHeartbeats 10000000 in
-- Reduce the production-sized coefficient or rank sums in the kernel.
private theorem block : TriangularThree.fast 190 228 594 = 2648109556 := by
  have hfast : TriangularThree.fast 190 228 594 = sumTo WideSixteenthRank0.row 77 :=
    (fast_rows 190 228 594).trans
      (congrArg (fun f : ℕ → ℕ => sumTo f 77)
        (show rankRow 190 228 594 = WideSixteenthRank0.row from rfl))
  have split (f : ℕ → ℕ) (a b : ℕ) :
      sumTo f (a + b) = sumTo f a + sumTo (fun i => f (a + i)) b := by
    simp only [sumTo_eq, Finset.sum_range_add]
  have split4 (f : ℕ → ℕ) (a b c d : ℕ) :
      sumTo f (a + b + c + d) =
      ((sumTo f a + sumTo (fun i => f (a + i)) b) +
        sumTo (fun i => f (a + b + i)) c) + sumTo (fun i => f (a + b + c + i)) d := by
    rw [split f (a + b + c) d, split f (a + b) c, split f a b]
  have split_fixed (f : ℕ → ℕ) :
      sumTo f 77 = ((sumTo f 20 + sumTo (fun i => f (20 + i)) 20) +
        sumTo (fun i => f (40 + i)) 20) + sumTo (fun i => f (60 + i)) 17 :=
    split4 f 20 20 20 17
  have h0 : sumTo WideSixteenthRank0.row 20 = 1414474374 := by
    simpa only [Nat.zero_add] using WideSixteenthRank0.block
  have h1 : sumTo (fun a => WideSixteenthRank0.row (20 + a)) 20 = 812782218 :=
    (congrArg (fun f : ℕ → ℕ => sumTo (fun a => f (20 + a)) 20)
      (show WideSixteenthRank1.row = WideSixteenthRank0.row from rfl)).symm.trans
        WideSixteenthRank1.block
  have h2 : sumTo (fun a => WideSixteenthRank0.row (40 + a)) 20 = 366316963 :=
    (congrArg (fun f : ℕ → ℕ => sumTo (fun a => f (40 + a)) 20)
      (show WideSixteenthRank2.row = WideSixteenthRank0.row from rfl)).symm.trans
        WideSixteenthRank2.block
  have h3 : sumTo (fun a => WideSixteenthRank0.row (60 + a)) 17 = 54536001 :=
    (congrArg (fun f : ℕ → ℕ => sumTo (fun a => f (60 + a)) 17)
      (show WideSixteenthRank3.row = WideSixteenthRank0.row from rfl)).symm.trans
        WideSixteenthRank3.block
  have combine (f : ℕ → ℕ) (r0 r1 r2 r3 : ℕ)
      (h0 : sumTo f 20 = r0) (h1 : sumTo (fun i => f (20 + i)) 20 = r1)
      (h2 : sumTo (fun i => f (40 + i)) 20 = r2)
      (h3 : sumTo (fun i => f (60 + i)) 17 = r3) :
      sumTo f 77 = ((r0 + r1) + r2) + r3 :=
    (split_fixed f).trans (congrArg₂ Nat.add
      (congrArg₂ Nat.add (congrArg₂ Nat.add h0 h1) h2) h3)
  have hsum : sumTo WideSixteenthRank0.row 77 = 2648109556 :=
    (combine WideSixteenthRank0.row 1414474374 812782218 366316963 54536001
      h0 h1 h2 h3).trans (by decide)
  exact hfast.trans hsum
set_option maxHeartbeats 10000000 in
-- Reduce the production-sized coefficient or rank sums in the kernel.
private theorem cols :
    source (67108864 - 1) (190 * 211429663) 228 594 74 = 2843385997093709304 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- Reduce the production-sized coefficient or rank sums in the kernel.
private theorem charge : (594 : ℚ) * ResultantListCounting.unitCharge
    (2 ^ 30) 211429663 67108864 67108864 74 594 ≤ (budget : ℚ) := by
  norm_num [ResultantListCounting.unitCharge, dimensionSensitiveIncidenceProduct, budget]

theorem sound : UnrestrictedResultantLists.OutputSound profile budget := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    block, cols, by decide, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- Reduce the production-sized coefficient or rank sums in the kernel.
/-- One fewer agreement fails only this fixed interpolation source test. -/
theorem boundary : 2 ^ 30 * 2648109556 < 2843385997093709304 ∧
    source (67108864 - 1) (190 * 211429662) 228 594 74 ≤ 2 ^ 30 * 2648109556 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 3) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 862312161 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 3 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 862312161 = 2 ^ 30 - profile.A)]
  apply (sound.all_width D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e) :
    862312162 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 3)
    (by rw [Fintype.card_fin]; decide : 862312161 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e ∧
      862312162 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 3 := by
  obtain ⟨e, he, _, hu⟩ := LowerRateExchange.bracket 2 hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 862312162 = 861034112 + 1278050 := by decide +kernel

#print axioms sound
#print axioms boundary
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.SaturatedBlsSixteenth
