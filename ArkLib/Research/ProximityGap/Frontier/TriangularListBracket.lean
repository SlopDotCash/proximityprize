/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeUpper
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeBracketV2
import ArkLib.Research.ProximityGap.Frontier.SponsorListLift
import ArkLib.Research.ProximityGap.Frontier.CubicPrizeFailure

/-! # Operational list intervals from triangular interpolation

Both bounds concern the same supplied domain, width and operational
answer. The prime selects the applicable profile on each side.
-/
set_option autoImplicit false

namespace ProximityGap.TriangularListBracket

open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

/-- Closed safe radius in integer errors. -/
def safeErrors (p : ℕ) : Fin 4 → ℕ :=
  if 2^255 ≤ p then ![344919093, 591345956, 754031693, 860784864]
  else ![344852780, 591253865, 753963566, 860726177]

/-- First failing error count is at most this many errors. -/
def ceiling (p : ℕ) : Fin 4 → ℕ :=
  ![if p < 2^255 then 524287991 else 524288000, 794820609, 931135489, 1002438657]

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
    have hk : prizeDimension (ι := Fin (2^30)) j = (TriangularThree.upper j).k := by
      rw [prizeDimension, Fintype.card_fin]
      fin_cases j <;> decide
    rw [hk, SponsorRegimeBracketV2.grid_real30 (TriangularThree.upper_sound j).An
      (TriangularThree.upper_errors j).1.symm]
    exact TriangularThree.upper_production hh j D width
  · have hk : prizeDimension (ι := Fin (2^30)) j = (TriangularThree.certified j).k := by
      rw [prizeDimension, Fintype.card_fin]
      fin_cases j <;> decide
    rw [hk, SponsorRegimeBracketV2.grid_real30 (TriangularThree.certified_sound j).An
      (TriangularThree.certified_errors j).1.symm]
    exact TriangularThree.certified_production hp j D width

private theorem quarter_bound {I : Type} [Fintype I] [DecidableEq I]
    (D : I ↪ ZMod p) [ReedSolomon.Smooth D] (hn : Fintype.card I = 1073741824)
    (hp : p < 2 ^ 256) (width : ℕ) [NeZero width]
    {e : Fin (Fintype.card I + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := I) 1) width = some e) : e.val ≤ 794820609 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; positivity)
  have fail := CubicPrizeFailure.quarter D hn (by rwa [ZMod.card]) width
  have room : 794820609 ≤ Fintype.card I := by rw [hn]; decide
  have cert := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0)
    (prizeDimension (ι := I) 1) width (Nat.div_le_self _ _)
    (gridPt (ι := I) 794820609) (gridPt_le_one room)
  rw [he] at cert
  have cutoff := le_of_not_gt fun h => fail.not_ge (cert.mpr h)
  change (e.val : ℝ≥0) / Fintype.card I ≤ ((794820609 : ℕ) : ℝ≥0) / Fintype.card I at cutoff
  have pos : 0 < (Fintype.card I : ℝ≥0) := by exact_mod_cast Fintype.card_pos (α := I)
  exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right pos).mp cutoff)

private theorem ceiling_eq (j : Fin 4) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    SponsorRegimeBracketV2.listCeiling j = ceiling p j := by
  fin_cases j <;> first | rfl | exact (h0 rfl).elim | exact (h1 rfl).elim

/-- The first failing list count exists and lies in the indicated interval
at all four rates on every smooth sponsor grid and every positive width. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2^256)
    (D : Fin (2^30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4)
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2^30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2^30)) j)
        width = some e ∧
      safeErrors p j + 1 ≤ e.val ∧ e.val ≤ ceiling p j := by
  obtain ⟨e, he, hub⟩ := SponsorRegimeBracketV2.list_ceiling_v2 hhi D j width
  have ha : safeErrors p j ≤ Fintype.card (Fin (2^30)) := by
    rw [Fintype.card_fin]
    unfold safeErrors
    split <;> fin_cases j <;> decide
  have hfloor := SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le j)
    ha (safe hlo D j width) he
  refine ⟨e, he, hfloor, ?_⟩
  by_cases h0 : j = 0
  · subst j
    change e.val ≤ if p < 2^255 then 524287991 else 524288000
    split
    · rename_i hs
      obtain ⟨e', he', hb⟩ := SponsorListLift.shell_first_failure_le D (Fintype.card_fin _)
        (by rwa [ZMod.card]) width
      have h : e = e' := Option.some.inj (he.symm.trans he')
      exact h.symm ▸ hb
    · obtain ⟨e', he', hb⟩ := SponsorListLift.first_failure_le D (Fintype.card_fin _)
        (by rwa [ZMod.card]) width
      have h : e = e' := Option.some.inj (he.symm.trans he')
      exact h.symm ▸ hb
  by_cases h1 : j = 1
  · subst j
    exact quarter_bound D (Fintype.card_fin _) hhi width he
  exact hub.trans_eq (ceiling_eq j h0 h1)

#print axioms safe
#print axioms bracket

end ProximityGap.TriangularListBracket
