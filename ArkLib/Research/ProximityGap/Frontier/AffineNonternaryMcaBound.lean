/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineGeometricMcaBound
import ArkLib.Research.ProximityGap.Frontier.SmallGraphLines
import ArkLib.Research.ProximityGap.Frontier.ThirtyTwoAffineOperational

/-! # A fully geometric 704-label affine MCA bound outside characteristic three

The thirteen-site exclusion removes the old projective-plane-of-order-three
local extremizer. The remaining certificate has ratio 25/17. The proof runs
from arbitrary received pairs through full planes to literal nonjoint MCA.
-/
set_option autoImplicit false
namespace ProximityGap.AffineNonternaryMcaBound
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds
open scoped NNReal
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

set_option maxHeartbeats 16000000 in
/-- The sharpened local certificate after the universal thirteen-site exclusion. -/
theorem local_price (s l N T : ℕ) (hs : 7 ≤ s) (upper : s ≤ 32)
    (small : s=13 → l ≤ 10)
    (pop : 4*l ≤ s*((s-1)/3))
    (pairs : N ≤ l*(l-1)) (stars : N ≤ 4*l*((s-1)/3-1))
    (flags : 12*(s-4)*l ≤ 6*T) (anchors : 9*N ≤ 6*T) (supply : 27 ≤ T) :
    136+25*N ≤ 17*T := by
  have hl : l ≤ s*((s-1)/3)/4 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  interval_cases s <;> norm_num at pop stars flags small hl
  all_goals interval_cases l <;> norm_num at pairs stars flags <;> omega

/-- The new local price is derived from actual received-pair cores. -/
theorem five_surplus [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (h3 : (3 : F) ≠ 0) {S : Finset I} (hs : IsPlane D u v S) (big : 5 ≤ S.card) :
    136+25*(edges (localCores (cores D u v 4) S)).card ≤
      17*(triples D u v S).card+34*exceptional (cores D u v 4) 4 S := by
  classical
  let L := localCores (cores D u v 4) S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp (mem_filter.mp hK).1).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hK =>
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hK).1).1).2
  have inside : ∀ K ∈ L, K ⊆ S := fun K hK => (mem_filter.mp hK).2
  have base := five_base D u v hs big
  change 136+25*(edges L).card ≤ _
  by_cases zero : (edges L).card=0
  · change _+25*(edges L).card ≤ _
    omega
  have pop := population_bounds D u v S L 4 (by decide) hc sz inside
  have flags := pair_flags D u v S L 4 hc sz inside
  have anchors := triangle_charge D u v S L 4 hc sz inside
  have den := edge_density D u v S 4 (Nat.pos_of_ne_zero zero)
  change 35 ≤ (triples D u v S).card+8 at den
  have ss := AffineGeometricMcaBound.edge_sites D u v S 4 (Nat.pos_of_ne_zero zero)
  have upper : S.card ≤ 32 := by simpa [hn] using card_le_card (subset_univ S)
  have small : S.card=13 → L.card ≤ 10 := by
    intro hS
    exact SmallCoreBounds.at_most_ten_cores_of_three_ne_zero D u v S L hS sz inside hc h3
  have price := local_price S.card L.card (edges L).card (triples D u v S).card
    ss upper small pop.1 pop.2.2 pop.2.1 flags anchors (by omega)
  omega

/-- An unconditional 704-plane cap on any injective 32-site grid, if 3 is nonzero. -/
theorem five_plane_count [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (h3 : (3 : F) ≠ 0) : (planes D u v 5).card ≤ 704 := by
  classical
  let L := cores D u v 4
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp hK).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hK => (mem_powersetCard.mp (mem_filter.mp hK).1).2
  have d2 := degree_tangent D u v L 2 4 hc sz
  have d3 := degree_tangent D u v L 3 4 hc sz
  have resource := triple_resource D u v L (t := 5) hc sz
  have collapse := collapse_sum D u v 4 5 (by decide)
  have rows := sum_le_sum (s := planes D u v 5) (fun S hs =>
    five_surplus D u v hn h3 (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rows
  rw [edge_partition D u v L (by decide) (by decide) hc sz] at rows
  rw [hn] at d2 d3 resource collapse
  change _+4*L.card ≤ 4960 at resource
  change 16*L.card ≤ (edges L).card+192 at d2
  change 24*L.card ≤ (edges L).card+384 at d3
  change 4* _+3*(edges L).card ≤ 112*L.card at collapse
  omega

open Classical in
/-- Literal nonjoint MCA at five agreements has at most 704 labels. -/
theorem mca_five_count [Fintype F] [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (h3 : (3 : F) ≠ 0) (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 5 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤704 :=
  (mca_count_le_planes D u v 5 δ hδ).trans (five_plane_count D u v hn h3)

/-- Budget 704 cannot occur in characteristic three, even without smoothness. -/
theorem three_ne_zero_of_budget_704 [Fintype F]
    (hB : Fintype.card F / 2^128=704) : (3 : F) ≠ 0 := by
  intro hz
  letI : CharP F 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr hz
  obtain ⟨e,_,hq⟩ := FiniteField.card F 3
  rw [hq] at hB
  by_cases he : (e : ℕ) ≤ 86
  · have hh := Nat.pow_le_pow_right (by decide : 0<3) he
    norm_num at hh hB
    omega
  · have hh := Nat.pow_le_pow_right (by decide : 0<3) (show 87 ≤ (e : ℕ) by omega)
    norm_num at hh hB
    omega

end ProximityGap.AffineNonternaryMcaBound

namespace ProximityGap.AffineSmallGridOperational
open Finset GrandChallenges Code
open scoped NNReal ENNReal
variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F]
    [DecidableEq F] (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 32)
include hn

/-- At budgets 704 through 1127 the scalar MCA first failure is exactly 28 errors. -/
theorem scalar_iff (low : 704 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (δ : ℝ≥0) :
    epsMCA (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  classical
  have step : (1-δ) * (Fintype.card I : ℝ≥0) ≤ 4 ↔ 28/32 ≤ δ := by
    rw [hn]
    norm_num [tsub_mul,tsub_le_iff_right]
    constructor <;> intro h <;> linarith
  constructor
  · intro safe
    exact lt_of_not_ge fun h =>
      (ThirtyTwoAffineOperational.four_failure D hn (by omega) high δ (step.mpr h)).not_ge safe
  · intro hδ
    apply le_trans ?_ (FourRateSmoothMca128.prize_band _ (Fintype.card_pos (α := F))).1
    apply epsMCA_le_of_badCount_le
    intro u
    have hit : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 5 ≤ S.card := by
      intro S hs
      by_contra! h
      exact hδ.not_ge (step.mp (hs.trans (by exact_mod_cast (show S.card ≤ 4 by omega))))
    by_cases h3 : (3 : F) ≠ 0
    · exact (AffineNonternaryMcaBound.mca_five_count D (u 0) (u 1) hn h3 δ hit).trans low
    · have hB : Fintype.card F / 2^128 ≠ 704 :=
        fun he => h3 (AffineNonternaryMcaBound.three_ne_zero_of_budget_704 he)
      exact (AffineGeometricMcaBound.mca_five_count D (u 0) (u 1) hn δ hit).trans (by omega)

/-- The literal nonjoint operational result at every positive width. -/
theorem positive_width_iff (low : 704 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := F) (A := Fin width → F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  classical
  rw [epsMCA_interleaved_eq]
  exact scalar_iff D hn low high δ

/-- The good radii have supremum 7/8, with equality excluded. -/
theorem threshold (low : 704 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (width : ℕ) [NeZero width] :
    MCAThresholdLedger.mcaDeltaStar (F := F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width))
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) = 28/32 := by
  classical
  apply MCAThresholdLedger.mcaDeltaStar_eq_of_good_below_of_bad_above _ _ (by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 32)]
    norm_num)
  · intro δ hδ
    exact (positive_width_iff D hn low high width δ).mpr hδ
  · intro δ hδ
    exact lt_of_not_ge fun h => hδ.not_gt ((positive_width_iff D hn low high width δ).mp h)

/-- The independently determined list endpoint on this same field interval. -/
theorem list_iff (low : 704 ≤ Fintype.card F / 2^128)
    (width : ℕ) (hw : 0 < width) (δ : ℝ) :
    (Lambda (ListInterpolationBoundary.words D 2 width) δ : ENNReal) ≤
      ((prizeThreshold : ℝ≥0) : ENNReal) * Fintype.card F ↔ δ < 31/32 :=
  ThirtyTwoAffineOperational.list_iff D hn (by omega) width hw δ

end ProximityGap.AffineSmallGridOperational

/-! A concrete field at the newly kernel-certified budget 704. -/
namespace ProximityGap.AffineSmallGridEndpoint
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)
open GrandChallenges Code
open scoped NNReal ENNReal
set_option maxRecDepth 12000

abbrev P : ℕ := 180271 * 2^120 + 1

theorem prime : Nat.Prime P := by
  apply lucas_primality P 3 (by rw [← binaryPow_eq_pow]; decide)
  intro v hv hd
  rw [show P-1=2^120*(7^2*(13*283)) by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hodd with hseven | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 7)).mp
        (hv.dvd_of_dvd_pow hseven)
      rw [← binaryPow_eq_pow]
      decide
    · rcases hv.dvd_mul.mp hrest with hthirteen | hlast
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 13)).mp hthirteen
        rw [← binaryPow_eq_pow]
        decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 283)).mp hlast
        rw [← binaryPow_eq_pow]
        decide

instance : Fact P.Prime := ⟨prime⟩
abbrev generator : ZMod P := 12886696528258569212875921644798894722234

theorem primitive : IsPrimitiveRoot generator 32 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 4)
  all_goals rw [← binaryPow_eq_pow]; decide

theorem budget : P/2^128=704 := by decide
theorem field_size : P<2^256 := by decide

noncomputable def H : Subgroup (ZMod P)ˣ := rootsOfUnity 32 (ZMod P)
noncomputable instance : Fintype H := Fintype.ofFinite H

theorem card_H : Fintype.card H=32 :=
  Nat.card_eq_fintype_card.symm.trans primitive.card_rootsOfUnity

noncomputable abbrev grid := FourRateList128.domain H
noncomputable instance : ReedSolomon.Smooth grid := FourRateList128.smooth_of_two_pow H (e := 5) card_H

/-- Literal positive-width MCA cutoff at the new concrete budget endpoint. -/
theorem certified_mca (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := ZMod P) ((ReedSolomon.code grid 2 : Set (H → ZMod P)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  apply AffineSmallGridOperational.positive_width_iff grid card_H
  · rw [ZMod.card,budget]
  · rw [ZMod.card,budget]
    decide

/-- The exact independent list cutoff at this same field and grid. -/
theorem certified_list (width : ℕ) (hw : 0<width) (δ : ℝ) :
    (Lambda (ListInterpolationBoundary.words grid 2 width) δ : ENNReal) ≤
      ((prizeThreshold : ℝ≥0) : ENNReal)*Fintype.card (ZMod P) ↔ δ < 31/32 := by
  apply AffineSmallGridOperational.list_iff grid card_H _ width hw δ
  rw [ZMod.card,budget]

end ProximityGap.AffineSmallGridEndpoint
