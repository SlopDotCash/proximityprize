/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.StaircaseBls
import ArkLib.Research.ProximityGap.Frontier.StaircaseUpper
import ArkLib.Research.ProximityGap.Frontier.TriangularListBracket

/-! # Operational list intervals from staircase interpolation

Both bounds concern the same supplied domain, width and operational
answer. The prime selects the applicable profile on each side.
-/
set_option autoImplicit false

namespace ProximityGap.StaircaseListBracket

open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

/-- Closed safe radius in integer errors. -/
def safeErrors (p : ℕ) : Fin 4 → ℕ :=
  if 2^255 ≤ p then ![344938523, 591366765, 754062226, 860825112]
  else ![344871286, 591291301, 753992955, 860761348]

/-- First failing error count is at most this many errors. -/
abbrev ceiling := TriangularListBracket.ceiling

variable {p : ℕ} [Fact p.Prime]

/-- All-width safety in the units used by the operational threshold. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2^30) ↪ ZMod p)
    (j : Fin 4) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code D (prizeDimension (ι := Fin (2^30)) j) :
        Set (Fin (2^30) → ZMod p)))
        ((gridPt (ι := Fin (2^30)) (safeErrors p j) : ℝ≥0) : ℝ) ≤
      ((p / 2^128 : ℕ) : ℕ∞) := by
  unfold safeErrors
  split
  · rename_i hh
    have hk : prizeDimension (ι := Fin (2^30)) j = (StaircaseLists.upper j).k := by
      rw [prizeDimension, Fintype.card_fin]
      fin_cases j <;> decide
    rw [hk, SponsorRegimeBracketV2.grid_real30 (StaircaseLists.upper_sound j).An
      (StaircaseLists.upper_errors j).1.symm]
    exact StaircaseLists.upper_production hh j D width
  · have hk : prizeDimension (ι := Fin (2^30)) j = (StaircaseLists.certified j).k := by
      rw [prizeDimension, Fintype.card_fin]
      fin_cases j <;> decide
    rw [hk, SponsorRegimeBracketV2.grid_real30 (StaircaseLists.certified_sound j).An
      (StaircaseLists.certified_errors j).1.symm]
    exact StaircaseLists.certified_production hp j D width

/-- The first failing list count exists and lies in the indicated interval
at all four rates on every smooth sponsor grid and every positive width. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2^256)
    (D : Fin (2^30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4)
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2^30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2^30)) j)
        width = some e ∧
      safeErrors p j + 1 ≤ e.val ∧ e.val ≤ ceiling p j := by
  obtain ⟨e, he, _, hub⟩ := TriangularListBracket.bracket hlo hhi D j width
  have ha : safeErrors p j ≤ Fintype.card (Fin (2^30)) := by
    rw [Fintype.card_fin]
    unfold safeErrors
    split <;> fin_cases j <;> decide
  have hfloor := SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le j)
    ha (safe hlo D j width) he
  exact ⟨e, he, hfloor, hub⟩

#print axioms safe
#print axioms bracket

end ProximityGap.StaircaseListBracket
