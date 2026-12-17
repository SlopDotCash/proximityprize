/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ProximityGap.GrandChallenges
import ArkLib.Data.CodingTheory.ProximityGap.InterleavingStabilityMCA
import ArkLib.Research.ProximityGap.Frontier.InterleavedListProjection
import ArkLib.Research.ProximityGap.Frontier.Puncture

/-! # Transferring full-domain MCA safety to arbitrary interleaved punctures -/
set_option autoImplicit false
namespace ProximityGap.Puncture
open Polynomial Finset Code
open scoped NNReal ENNReal
variable {F I : Type} [Field F] [DecidableEq F] [Fintype F] [Fintype I] [DecidableEq I]
section

/-- A full-domain MCA guarantee controls every positive interleaving width
of a punctured list at the same integer error count. -/
theorem interleaved_list_of_mca {J K : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [Nonempty J] [Nonempty I]
    (D : I ↪ F) (e : J ↪ I) (a : I) (hne : ∀ i, i ≠ a → ∃ j, e j = i)
    (δ : ℝ≥0) {k t Q L w : ℕ} [NeZero w]
    (hk : 0 < k) (hkt : k < Fintype.card I - Fintype.card J + t)
    (ht : 0 < t) (htn : t ≤ Fintype.card J)
    (hδ : (1-δ)*Fintype.card I ≤ ((Fintype.card I - Fintype.card J + t : ℕ) : ℝ≥0))
    (hQ : 0 < Q) (hproj : (L+1).choose 2 ≤ Nat.card F)
    (hr : room (Fintype.card I) (Fintype.card F) (Fintype.card J) (k-1) t (L+1)
      (Fintype.card F / Q))
    (hmca : epsMCA (F:=F) (interleavedCodeSet (κ:=Fin w)
      (ReedSolomon.code D k : Set (I → F))) δ ≤ 1/(Q:ℝ≥0∞)) :
    Lambda (interleavedCodeSet (κ:=K) (ReedSolomon.code (e.trans D) k : Set (J → F)))
      (((Fintype.card J - t : ℕ) : ℝ) / (Fintype.card J : ℝ)) ≤ (L : ℕ∞) := by
  classical
  have hbase := (epsMCA_le_epsMCA_interleaved (ReedSolomon.code D k) w δ).trans hmca
  apply InterleavedListProjection.interleaved_le_of_scalar_le
    (ReedSolomon.code (e.trans D) k) _ _ hproj
  by_contra! hlist
  obtain ⟨u,v,hbad⟩ := bad_of_punctured_list D e a hne δ hk hkt ht htn hδ hlist hr
  let C := (ReedSolomon.code D k : Set (I → F))
  let G := univ.filter (mcaEvent (F:=F) C δ u v)
  have hrate := MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set C δ
    (![u,v] : WordStack F (Fin 2) I) G (fun γ hγ => (mem_filter.mp hγ).2)
  exact hbad.not_ge ((BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos hQ).1
    (hrate.trans hbase))

#print axioms interleaved_list_of_mca

end

variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J] [Nonempty I]

/-- On any grid with at most 2^30 sites, a full-domain MCA guarantee controls
the list after any single deletion. The two widths can be different. -/
theorem transfer (K : Type) [Fintype K]
    (D : I ↪ F) (e : J ↪ I) (a : I) (hne : ∀ i, i ≠ a → ∃ j, e j = i)
    (hn : Fintype.card I ≤ 2^30) (hlo : 2^128 ≤ Fintype.card F) (hhi : Fintype.card F < 2^256)
    (δ : ℝ≥0) {k t w : ℕ} [NeZero w] (hk : 0 < k) (ht : k ≤ t) (htn : t ≤ Fintype.card J)
    (hkt : k < Fintype.card I - Fintype.card J + t)
    (hδ : (1-δ)*Fintype.card I ≤ ((Fintype.card I - Fintype.card J + t : ℕ) : ℝ≥0))
    (hmca : epsMCA (F:=F) (interleavedCodeSet (κ:=Fin w)
      (ReedSolomon.code D k : Set (I → F))) δ ≤ 1/((2^128:ℕ):ℝ≥0∞)) :
    let B := Fintype.card F / 2^128
    Lambda (interleavedCodeSet (κ:=K) (ReedSolomon.code (e.trans D) k : Set (J → F)))
      (((Fintype.card J - t : ℕ) : ℝ) / (Fintype.card J : ℝ)) ≤ ((B + extra B - 1 : ℕ) : ℕ∞) := by
  intro B
  have hB : 1 ≤ B := by omega
  have hR : B + extra B - 1 + 1 = B + extra B := by omega
  refine interleaved_list_of_mca D e a hne δ hk hkt (hk.trans_le ht) htn hδ
    (by decide : 0 < 2^128) ?_ ?_ hmca
  · rw [Nat.card_eq_fintype_card, hR]
    exact project_extra hlo hhi
  · rw [hR]
    exact room_extra hn Fintype.card_pos (Fintype.card_le_of_embedding e)
      (by omega : k - 1 < t) hlo hhi

/-- Exact preservation of the 128-bit list budget up to field size 2^229. -/
theorem transfer_exact (K : Type) [Fintype K]
    (D : I ↪ F) (e : J ↪ I) (a : I) (hne : ∀ i, i ≠ a → ∃ j, e j = i)
    (hn : Fintype.card I ≤ 2^30) (hlo : 2^128 ≤ Fintype.card F) (hhi : Fintype.card F ≤ 2^229)
    (δ : ℝ≥0) {k t w : ℕ} [NeZero w] (hk : 0 < k) (ht : k ≤ t) (htn : t ≤ Fintype.card J)
    (hkt : k < Fintype.card I - Fintype.card J + t)
    (hδ : (1-δ)*Fintype.card I ≤ ((Fintype.card I - Fintype.card J + t : ℕ) : ℝ≥0))
    (hmca : epsMCA (F:=F) (interleavedCodeSet (κ:=Fin w)
      (ReedSolomon.code D k : Set (I → F))) δ ≤ 1/((2^128:ℕ):ℝ≥0∞)) :
    Lambda (interleavedCodeSet (κ:=K) (ReedSolomon.code (e.trans D) k : Set (J → F)))
      (((Fintype.card J - t : ℕ) : ℝ) / (Fintype.card J : ℝ)) ≤ ((Fintype.card F / 2^128 : ℕ) : ℕ∞) := by
  have h := transfer K D e a hne hn hlo (hhi.trans_lt (by decide : 2^229 < 2^256))
    δ hk ht htn hkt hδ hmca
  simpa only [extra_eq_one hlo hhi, Nat.add_sub_cancel] using h

#print axioms transfer
#print axioms transfer_exact

open ProximityPrize in
/-- The two closed radii use the same number of errors. This covers the identity
and any single puncture, on arbitrary injective domains. -/
theorem grid_transfer (K : Type) [Fintype K]
    (D : I ↪ F) (e : J ↪ I) (a : I) (hne : ∀ i, i ≠ a → ∃ j, e j = i)
    (hn : Fintype.card I ≤ 2^30) (hlo : 2^128 ≤ Fintype.card F) (hhi : Fintype.card F ≤ 2^229)
    {k r w : ℕ} [NeZero w] (hk : 0 < k) (hr : k + r < Fintype.card I)
    (hmca : epsMCA (F:=F) (interleavedCodeSet (κ:=Fin w)
      (ReedSolomon.code D k : Set (I → F))) (gridPt (ι:=I) r) ≤ 1/((2^128:ℕ):ℝ≥0∞)) :
    Lambda (interleavedCodeSet (κ:=K) (ReedSolomon.code (e.trans D) k : Set (J → F)))
      (gridPt (ι:=J) r : ℝ) ≤ ((Fintype.card F / 2^128 : ℕ) : ℕ∞) := by
  classical
  have hsize : Fintype.card I ≤ Fintype.card J + 1 := by
    have hsub : (univ : Finset I) ⊆ insert a (univ.map e) := by
      intro i _
      by_cases ha : i = a
      · exact mem_insert.mpr (Or.inl ha)
      · obtain ⟨j,rfl⟩ := hne i ha
        exact mem_insert.mpr (Or.inr (mem_map.mpr ⟨j,mem_univ _,rfl⟩))
    simpa only [card_univ,card_map] using
      (card_le_card hsub).trans (card_insert_le a (univ.map e))
  have hji := Fintype.card_le_of_embedding e
  let t := Fintype.card J - r
  have hδ : (1-gridPt (ι:=I) r) * Fintype.card I ≤
      ((Fintype.card I - Fintype.card J + t : ℕ) : ℝ≥0) := by
    rw [tsub_mul, one_mul, gridPt_mul_card, ← Nat.cast_tsub]
    exact Nat.cast_le.mpr (by omega)
  have h := transfer_exact K D e a hne hn hlo hhi (gridPt (ι:=I) r)
    hk (by omega : k ≤ t) (Nat.sub_le _ _) (by omega) hδ hmca
  rw [show Fintype.card J - t = r by omega] at h
  simpa only [gridPt, NNReal.coe_div, NNReal.coe_natCast] using h

#print axioms grid_transfer

end ProximityGap.Puncture
