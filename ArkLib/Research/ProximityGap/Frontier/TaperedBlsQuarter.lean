/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixQuarter
import ArkLib.Research.ProximityGap.Frontier.TaperedLayersQuarter
import ArkLib.Research.ProximityGap.Frontier.PinnedBlsQuarter

/-! # Tapered all-width list safety at rate 1/4

The derivative limit decreases with degree. The price uses a single
affine grade for the interpolation polynomial and ordinary elimination
for its singular part. Both the interpolation surplus and the final
list price are checked at the stated number of agreements.
-/
set_option autoImplicit false
namespace ProximityGap.TaperedBlsQuarter
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderCappedLists Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨268435456, 479078959, 541, 437, 965, 145, 175467978496, 188407307787565644419⟩

def budget : ℕ := 154076572353382359729035289244751024149

private theorem mult : WeightedPinnedTaylor.multiplicity 3 4 17 = 175560 := by
  decide +kernel

private theorem admissible :
    GradedPinnedLists.Admissible 3 (2 ^ 30) 479078959 268435456 11197 4 17 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mult]
  norm_num [WeightedPinnedTaylor.rate, AffineGradeTaylor.cost, AffineGradeTaylor.loss]

set_option maxHeartbeats 5000000 in
-- Compare the exact rational charge, including the recursive terms, to the list budget.
private theorem charge :
    GradedPinnedLists.charge 2 (2 ^ 30) 479078959 268435456 145 965 11197 4 17 ≤
      (budget : ℚ) := by
  norm_num [GradedPinnedLists.charge, AffineGradeTaylor.price, WeightedPinnedTaylor.rate,
    AffineGradeTaylor.cost, AffineGradeTaylor.loss, mult, PinnedResultantLists.price,
    PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound :
    GradedLayeredLists.OutputSound profile 11197 4 17 budget TaperedLayersQuarter.weight := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    TaperedLayersQuarter.decreasing, LayerBounds.constant_clip _ _,
    TaperedLayersQuarter.block TaperedPrefixQuarter.block,
    TaperedLayersQuarter.cols, TaperedLayersQuarter.surplus,
    TaperedLayersQuarter.grade_bound, admissible, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 profile.c profile.v < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 1) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 594662865 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 1 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 594662865 = 2 ^ 30 - profile.A)]
  apply (sound.all_width (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e) :
    594662866 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 1)
    (by rw [Fintype.card_fin]; decide : 594662865 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e ∧
      594662866 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 1 := by
  obtain ⟨e, he, _, hu⟩ := PinnedBlsQuarter.bracket hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 594662866 = 594658991 + 3875 := by decide +kernel

#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.TaperedBlsQuarter
