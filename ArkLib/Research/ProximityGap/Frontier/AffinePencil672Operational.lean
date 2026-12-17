/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirtyTwoAffineOperational
import ArkLib.Research.ProximityGap.Frontier.AffinePencil672Kernel
import ArkLib.Research.ProximityGap.Frontier.AffinePencilMcaKernel

/-! # The full operational 672–1127 affine budget interval

The geometric cap requires characteristic different from three.
The operational interval covers every finite field by excluding the only
small-characteristic gap through its field-order budget.
The adjacent four-agreement failure is on every supplied smooth coset.
-/
set_option autoImplicit false

set_option maxRecDepth 12000
namespace ProximityGap.AffinePencil672Endpoint
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)
abbrev P : ℕ := 688147 * 2^118 + 1
theorem prime : Nat.Prime P := by
  apply lucas_primality P 3 (by rw [← binaryPow_eq_pow]; decide)
  intro v hv hd
  rw [show P-1=2^118*688147 by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by norm_num : Nat.Prime 688147)).mp hodd
    rw [← binaryPow_eq_pow]
    decide
instance : Fact P.Prime := ⟨prime⟩
abbrev generator : ZMod P := 14019090853166627249017992706499909897808
theorem primitive : IsPrimitiveRoot generator 32 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 4)
  all_goals rw [← binaryPow_eq_pow]; decide
theorem budget : P/2^128=672 := by decide
theorem field_size : P<2^256 := by decide
noncomputable def H : Subgroup (ZMod P)ˣ := rootsOfUnity 32 (ZMod P)
noncomputable instance : Fintype H := Fintype.ofFinite H
theorem card_H : Fintype.card H=32 := Nat.card_eq_fintype_card.symm.trans primitive.card_rootsOfUnity
noncomputable abbrev grid := FourRateList128.domain H
noncomputable instance : ReedSolomon.Smooth grid := FourRateList128.smooth_of_two_pow H (e := 5) card_H
#print axioms prime
#print axioms primitive
end ProximityGap.AffinePencil672Endpoint

namespace ProximityGap.AffinePencil672Operational
open Finset GrandChallenges Code
open scoped NNReal ENNReal
variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F]
    [DecidableEq F] (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 32)
include hn

omit hn [DecidableEq F] [ReedSolomon.Smooth D] in
/-- No power of three lies in the budgets where the stronger bound is needed. -/
theorem three_ne_zero_of_low_budget (low : 672 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 < 686) : (3 : F) ≠ 0 := by
  intro hz
  let : CharP F 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr hz
  obtain ⟨e,_,hq⟩ := FiniteField.card F 3
  rw [hq] at low high
  by_cases he : (e : ℕ) ≤ 86
  · have h := Nat.pow_le_pow_right (by decide : 0<3) he
    norm_num at h low high
    omega
  · have h := Nat.pow_le_pow_right (by decide : 0<3) (show 87 ≤ (e : ℕ) by omega)
    norm_num at h low high
    omega

/-- The scalar first failing error count is exactly 28 on the whole budget interval. -/
theorem scalar_iff (low : 672 ≤ Fintype.card F / 2^128)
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
    by_cases highEnough : 686 ≤ Fintype.card F / 2^128
    · exact (AffinePencilMcaKernel.mca_five_count D (u 0) (u 1) hn δ hit).trans highEnough
    · have h3 := three_ne_zero_of_low_budget (F := F) low (by omega)
      exact (AffinePencil672Kernel.mca_five_count D (u 0) (u 1) hn h3 δ hit).trans low

/-- Every positive finite width has exactly the same literal nonjoint cutoff. -/
theorem positive_width_iff (low : 672 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := F) (A := Fin width → F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  classical
  rw [epsMCA_interleaved_eq]
  exact scalar_iff D hn low high δ

/-- The safe-radius supremum is 7/8; the endpoint itself is unsafe. -/
theorem threshold (low : 672 ≤ Fintype.card F / 2^128)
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

omit [ReedSolomon.Smooth D] in
/-- List decoding has its independently established endpoint at 31 errors. -/
theorem list_iff (low : 672 ≤ Fintype.card F / 2^128)
    (width : ℕ) (hw : 0 < width) (δ : ℝ) :
    (Lambda (ListInterpolationBoundary.words D 2 width) δ : ENNReal) ≤
      ((prizeThreshold : ℝ≥0) : ENNReal) * Fintype.card F ↔ δ < 31/32 :=
  ThirtyTwoAffineOperational.list_iff D hn (by omega) width hw δ

omit hn in
/-- A completely certified budget-672 instance, without field hypotheses. -/
theorem certified_endpoint (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := ZMod AffinePencil672Endpoint.P)
      ((ReedSolomon.code AffinePencil672Endpoint.grid 2 : Set
        (AffinePencil672Endpoint.H → ZMod AffinePencil672Endpoint.P)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  apply positive_width_iff AffinePencil672Endpoint.grid AffinePencil672Endpoint.card_H
  · rw [ZMod.card,AffinePencil672Endpoint.budget]
  · rw [ZMod.card,AffinePencil672Endpoint.budget]
    decide

#print axioms scalar_iff
#print axioms positive_width_iff
#print axioms threshold
#print axioms list_iff
#print axioms certified_endpoint
end ProximityGap.AffinePencil672Operational
