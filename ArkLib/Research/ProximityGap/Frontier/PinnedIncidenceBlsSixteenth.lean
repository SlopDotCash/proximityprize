/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FrobeniusListFactor
import ArkLib.Research.ProximityGap.Frontier.PinnedEvalEMSixteenth
import ArkLib.Research.ProximityGap.Frontier.PinnedBlsSixteenth

/-! # Operational rate 1/16 list bounds from Frobenius jet compression

Certifies `RankReview.listAnswer ≥ 863732758` over BLS-to-256 prime fields and arbitrary
interleaving width.
-/
set_option autoImplicit false
namespace ProximityGap.PinnedIncidenceBlsSixteenth
open ProximityGap.FrobeniusListFactor ProximityGap.TiltedHilbertAssembly
open ProximityGap.CompressedListCertificate
open ReedSolomon Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

theorem segs_ok : segsValid PinnedEvalEMSixteenth.m PinnedEvalEMSixteenth.W
    PinnedEvalEMSixteenth.c PinnedEvalEMSixteenth.B PinnedEvalEMSixteenth.tT
    PinnedEvalEMSixteenth.tEnd PinnedEvalEMSixteenth.segs = true := by
  decide +kernel

theorem fits_ok : fits bls 16 60100 73388 187864 98 60 210009067 12607540665643
    7362292937045878300207 7905201847045958537746283757569 true = true := by
  decide +kernel

theorem sound : OutputSound 16 60100 73388 187864 98 60 17496 171728
    210009067 12607540665643 7362292937045878300207
    7905201847045958537746283757569 2143 133489 PinnedEvalEMSixteenth.segs bls :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by norm_num, by norm_num, segs_ok, fits_ok,
    by simpa only [PinnedEvalEMSixteenth.rankEM, PinnedEvalEMSixteenth.NloEM,
      PinnedEvalEMSixteenth.srcEM, PinnedEvalEMSixteenth.m, PinnedEvalEMSixteenth.W,
      PinnedEvalEMSixteenth.v, PinnedEvalEMSixteenth.c, PinnedEvalEMSixteenth.B,
      PinnedEvalEMSixteenth.L, PinnedEvalEMSixteenth.tT,
      PinnedEvalEMSixteenth.k] using PinnedEvalEMSixteenth.surplus⟩

theorem budget_bls : bls ≤ BlsScalarSubgroup.P / 2 ^ 128 := le_rfl

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 3) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 863732757 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 3 = 2 ^ 30 / 16 := by
    rw [prizeDimension, Fintype.card_fin]; decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 (by decide : 210009067 ≤ 2 ^ 30)
    (by decide : 863732757 = 2 ^ 30 - 210009067)]
  exact sound.all_width (budget_bls.trans (Nat.div_le_div_right hp)) D width

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e) :
    863732758 ≤ e.val :=
  SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 3)
    (by rw [Fintype.card_fin]; decide : 863732757 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e ∧
      863732758 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 3 := by
  obtain ⟨e, he, _, hu⟩ := PinnedBlsSixteenth.bracket hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 863732758 = 862745374 + 987384 := by decide +kernel

end
end ProximityGap.PinnedIncidenceBlsSixteenth
