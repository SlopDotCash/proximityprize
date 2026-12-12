/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.HalfMcaSlots
import ArkLib.Research.ProximityGap.Frontier.TieredMca
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeBracket
import ArkLib.Research.ProximityGap.Frontier.SponsorPaddedDeepMca

/-! # Four-rate MCA bounds at length `2 ^ 30`

Use a full-length squarefree certificate at half rate and tiered mixed degrees
at the other three rates. On the failure side use padded divided differences.
These are bounds on the first failure. The endpoints need not be sharp.
-/
set_option autoImplicit false
namespace ProximityGap.SponsorTieredMca
open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open ScaledSquarefreeSafety
open scoped NNReal ENNReal

/-- Safe closed counts in rate order. -/
def safe : Fin 4 → ℕ := ![332963471,572154166,735539095,844696437]

/-- Improvement in the number of safe counts over the previous BLS bracket. -/
theorem gain (j : Fin 4) :
    safe j = blsMcaSafeErrors j + ![40591,1728822,1535895,1641333] j := by
  fin_cases j <;> decide

private def half : ScaledSquarefreeSafety.Case :=
  ⟨536870912,740778353,45000,13955,62090,1023197827,66⟩

private theorem half_charge :
    charge (2^30) half.k half.v half.M half.h
      (((2^30-half.k:ℕ):ℝ)/(half.A-half.k:ℕ)) ≤
        (2:ℝ)^half.bits*((2^30:ℕ):ℝ)^2 := by
  norm_num [charge,half]

variable {p : ℕ} [Fact p.Prime]

/-- Safety on all injective prime-field grids, without the smoothness assumption. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (safe j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  by_cases hj : j = 0
  · subst j
    have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = 1*half.k := by
      rw [prizeDimension, Fintype.card_fin]
      decide
    have hr : ((gridPt (ι := Fin (2 ^ 30)) (safe 0) : ℝ≥0) : ℝ) ≤
        1 - (half.A:ℝ)/((2^30 : ℕ):ℝ) := by
      norm_num [gridPt,safe,half]
    rw [hk, ← ofReal_threshold]
    exact security_of_squarefree_slots (b := 1) (by decide) half (by decide)
      HalfMcaSlots.slots half_charge D hr (le_trans (by decide) hlo)
  · let c := TieredMca.row (stratIndex j)
    have hk : prizeDimension (ι := Fin (2 ^ 30)) j = c.k := by
      rw [prizeDimension, Fintype.card_fin]
      fin_cases j
      · exact absurd rfl hj
      all_goals decide
    have ha : c.A + safe j = 2 ^ 30 := by
      fin_cases j
      · exact absurd rfl hj
      all_goals decide
    have hchar : ringChar (ZMod p) = 0 ∨ max (c.k-1) c.v < ringChar (ZMod p) := by
      right
      rw [ZMod.ringChar_zmod_n]
      exact lt_of_lt_of_le (by fin_cases j <;> decide) hlo
    have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
      (fun u w => TieredMca.recover (stratIndex j) D u w hchar)
    rw [epsMCA_eq_mcaError] at heps
    rw [hk]
    refine heps.trans ?_
    rw [ZMod.card, threshold_eq]
    exact (BoundarySecurityBudget.count_ratio_le_iff (Fact.out : p.Prime).pos (by decide)).mpr
      (Nat.div_le_div_right hlo)

/-- Bounds on the scalar answer, which is invariant under positive interleaving. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe j + 1 ≤ e.val ∧ e.val ≤ SponsorPaddedDeepMca.ceiling j := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  have fail := SponsorPaddedDeepMca.production D (by rwa [ZMod.card]) j 1
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError] at fail
  obtain ⟨e, he, hle⟩ :=
    mca_le_of_fail D (by rw [Fintype.card_fin]; fin_cases j <;> decide) fail
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; fin_cases j <;> decide)
    (safety hlo D j) he, hle⟩

#print axioms safety
#print axioms production

end ProximityGap.SponsorTieredMca
