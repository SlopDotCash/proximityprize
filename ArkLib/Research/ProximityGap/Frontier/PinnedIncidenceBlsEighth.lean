/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FrobeniusListFactor
import ArkLib.Research.ProximityGap.Frontier.PinnedEvalEMEighth
import ArkLib.Research.ProximityGap.Frontier.PinnedBlsEighth

/-! # Operational rate 1/8 list bounds from Frobenius jet compression

Certifies `RankReview.listAnswer ≥ 757425687` over BLS-to-256 prime fields and arbitrary
interleaving width.
-/
set_option autoImplicit false
namespace ProximityGap.PinnedIncidenceBlsEighth
open ProximityGap.FrobeniusListFactor ProximityGap.TiltedHilbertAssembly
open ProximityGap.CompressedListCertificate
open ReedSolomon Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

theorem segs_ok : segsValid PinnedEvalEMEighth.m PinnedEvalEMEighth.W PinnedEvalEMEighth.c
    PinnedEvalEMEighth.B PinnedEvalEMEighth.tT PinnedEvalEMEighth.tEnd
    PinnedEvalEMEighth.segs = true := by
  decide +kernel

theorem fits_ok : fits bls 8 68000 68898 160104 110 49 316316138 21489466516141
    8624876697018616045209 9260890836431864154338378121217 true = true := by
  decide +kernel

theorem sound : OutputSound 8 68000 68898 160104 110 49 17142 162599
    316316138 21489466516141 8624876697018616045209
    9260890836431864154338378121217 10351 136899 PinnedEvalEMEighth.segs bls :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by norm_num, by norm_num, segs_ok, fits_ok,
    by simpa only [PinnedEvalEMEighth.rankEM, PinnedEvalEMEighth.NloEM,
      PinnedEvalEMEighth.srcEM, PinnedEvalEMEighth.m, PinnedEvalEMEighth.W,
      PinnedEvalEMEighth.v, PinnedEvalEMEighth.c, PinnedEvalEMEighth.B,
      PinnedEvalEMEighth.L, PinnedEvalEMEighth.tT,
      PinnedEvalEMEighth.k] using PinnedEvalEMEighth.surplus⟩

theorem budget_bls : bls ≤ BlsScalarSubgroup.P / 2 ^ 128 := le_rfl

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 2) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 757425686 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 2 = 2 ^ 30 / 8 := by
    rw [prizeDimension, Fintype.card_fin]; decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 (by decide : 316316138 ≤ 2 ^ 30)
    (by decide : 757425686 = 2 ^ 30 - 316316138)]
  exact sound.all_width (budget_bls.trans (Nat.div_le_div_right hp)) D width

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e) :
    757425687 ≤ e.val :=
  SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 2)
    (by rw [Fintype.card_fin]; decide : 757425686 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e ∧
      757425687 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 2 := by
  obtain ⟨e, he, _, hu⟩ := PinnedBlsEighth.bracket hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 757425687 = 756446319 + 979368 := by decide +kernel

end
end ProximityGap.PinnedIncidenceBlsEighth
