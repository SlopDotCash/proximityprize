/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FrobeniusListFactor
import ArkLib.Research.ProximityGap.Frontier.PinnedEvalEMQuarter
import ArkLib.Research.ProximityGap.Frontier.PinnedBlsQuarter

/-! # Operational rate 1/4 list bounds from Frobenius jet compression

Certifies `RankReview.listAnswer ≥ 594841547` over BLS-to-256 prime fields and arbitrary
interleaving width.
-/
set_option autoImplicit false
namespace ProximityGap.PinnedIncidenceBlsQuarter
open ProximityGap.FrobeniusListFactor ProximityGap.TiltedHilbertAssembly
open ProximityGap.CompressedListCertificate
open ReedSolomon Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

theorem segs_ok : segsValid PinnedEvalEMQuarter.m PinnedEvalEMQuarter.W PinnedEvalEMQuarter.c
    PinnedEvalEMQuarter.B PinnedEvalEMQuarter.tT PinnedEvalEMQuarter.tEnd
    PinnedEvalEMQuarter.segs = true := by
  decide +kernel

theorem fits_ok : fits bls 4 78940 64391 140584 124 43 478900278 37778290240846
    10964305119782206085590 11772832978207484445085306716161 true = true := by
  decide +kernel

theorem sound : OutputSound 4 78940 64391 140584 124 43 16652 155826
    478900278 37778290240846 10964305119782206085590
    11772832978207484445085306716161 20249 140585 PinnedEvalEMQuarter.segs bls :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by norm_num, by norm_num, segs_ok, fits_ok,
    by simpa only [PinnedEvalEMQuarter.rankEM, PinnedEvalEMQuarter.NloEM,
      PinnedEvalEMQuarter.srcEM, PinnedEvalEMQuarter.m, PinnedEvalEMQuarter.W,
      PinnedEvalEMQuarter.v, PinnedEvalEMQuarter.c, PinnedEvalEMQuarter.B,
      PinnedEvalEMQuarter.L, PinnedEvalEMQuarter.tT,
      PinnedEvalEMQuarter.k] using PinnedEvalEMQuarter.surplus⟩

theorem budget_bls : bls ≤ BlsScalarSubgroup.P / 2 ^ 128 := le_rfl

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 1) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 594841546 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 1 = 2 ^ 30 / 4 := by
    rw [prizeDimension, Fintype.card_fin]; decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 (by decide : 478900278 ≤ 2 ^ 30)
    (by decide : 594841546 = 2 ^ 30 - 478900278)]
  exact sound.all_width (budget_bls.trans (Nat.div_le_div_right hp)) D width

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e) :
    594841547 ≤ e.val :=
  SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 1)
    (by rw [Fintype.card_fin]; decide : 594841546 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e ∧
      594841547 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 1 := by
  obtain ⟨e, he, _, hu⟩ := PinnedBlsQuarter.bracket hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 594841547 = 594075857 + 765690 := by decide +kernel

end
end ProximityGap.PinnedIncidenceBlsQuarter
