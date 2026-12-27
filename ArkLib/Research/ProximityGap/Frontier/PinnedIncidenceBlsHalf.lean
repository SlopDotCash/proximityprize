/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FrobeniusListFactor
import ArkLib.Research.ProximityGap.Frontier.PinnedEvalEMHalf
import ArkLib.Research.ProximityGap.Frontier.PinnedBlsHalf

/-! # Operational rate 1/2 list bounds from Frobenius jet compression

Certifies `RankReview.listAnswer ≥ 348043214` (preserving `StaircaseHalfAdaptive.adaptiveFloor`)
over BLS-to-256 prime fields and arbitrary interleaving width.
-/
set_option autoImplicit false
namespace ProximityGap.PinnedIncidenceBlsHalf
open ProximityGap.FrobeniusListFactor ProximityGap.TiltedHilbertAssembly
open ProximityGap.CompressedListCertificate
open ReedSolomon Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

theorem segs_ok : segsValid PinnedEvalEMHalf.m PinnedEvalEMHalf.W PinnedEvalEMHalf.c
    PinnedEvalEMHalf.B PinnedEvalEMHalf.tT PinnedEvalEMHalf.tEnd
    PinnedEvalEMHalf.segs = true := by
  decide +kernel

theorem fits_ok : fits bls 2 94500 56388 126832 135 45 725698611 68553026942222
    12133406662773813175307 13028146201420507058289369939969 true = true := by
  decide +kernel

theorem sound : OutputSound 2 94500 56388 126832 135 45 15338 134542
    725698611 68553026942222 12133406662773813175307
    13028146201420507058289369939969 38112 126833 PinnedEvalEMHalf.segs bls :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by norm_num, by norm_num, segs_ok, fits_ok,
    by simpa only [PinnedEvalEMHalf.rankEM, PinnedEvalEMHalf.NloEM,
      PinnedEvalEMHalf.srcEM, PinnedEvalEMHalf.m, PinnedEvalEMHalf.W,
      PinnedEvalEMHalf.v, PinnedEvalEMHalf.c, PinnedEvalEMHalf.B,
      PinnedEvalEMHalf.L, PinnedEvalEMHalf.tT,
      PinnedEvalEMHalf.k] using PinnedEvalEMHalf.surplus⟩

theorem budget_bls : bls ≤ BlsScalarSubgroup.P / 2 ^ 128 := le_rfl

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 0) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 348043213 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = 2 ^ 30 / 2 := by
    rw [prizeDimension, Fintype.card_fin]; decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 (by decide : 725698611 ≤ 2 ^ 30)
    (by decide : 348043213 = 2 ^ 30 - 725698611)]
  exact sound.all_width (budget_bls.trans (Nat.div_le_div_right hp)) D width

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e) :
    348043214 ≤ e.val :=
  SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 0)
    (by rw [Fintype.card_fin]; decide : 348043213 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e ∧
      max 348043214 (StaircaseHalfAdaptive.adaptiveFloor p) ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 0 := by
  obtain ⟨e, he, hl, hu⟩ := PinnedBlsHalf.bracket hlo hhi D width
  exact ⟨e, he, max_le (floor_of_answer hlo D width he) ((le_max_right _ _).trans hl), hu⟩

theorem gain : 348043214 = 347262784 + 780430 := by decide +kernel

end
end ProximityGap.PinnedIncidenceBlsHalf
