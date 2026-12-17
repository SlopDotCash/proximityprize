/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineStrongBound07i
import ArkLib.Research.ProximityGap.Frontier.AffinePencil672Operational
import ArkLib.Research.ProximityGap.Frontier.ThirtyTwoAffineOperational

/-! # End-to-end smooth affine cutoffs at budgets 635 through 1127

This closes the complete scalar and positive-width operational chain using the
mixed-core transfer. The kernel checks both boundary failures and every
local geometric estimate used in the count.
-/
set_option autoImplicit false
set_option maxRecDepth 12000
namespace ProximityGap.AffineMixed635Endpoint
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)
abbrev P : ℕ := 81299 * 2^121 + 1
theorem prime : Nat.Prime P := by
  apply lucas_primality P 3 (by rw [← binaryPow_eq_pow]; decide)
  intro v hv hd
  rw [show P-1=2^121*81299 by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by norm_num : Nat.Prime 81299)).mp hodd
    rw [← binaryPow_eq_pow]
    decide
instance : Fact P.Prime := ⟨prime⟩
abbrev generator : ZMod P := 95537133857711971877827156682102921425540
theorem primitive : IsPrimitiveRoot generator 32 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 4)
  all_goals rw [← binaryPow_eq_pow]; decide
theorem budget : P/2^128=635 := by decide
theorem field_size : P<2^256 := by decide
noncomputable def H : Subgroup (ZMod P)ˣ := rootsOfUnity 32 (ZMod P)
noncomputable instance : Fintype H := Fintype.ofFinite H
theorem card_H : Fintype.card H=32 := Nat.card_eq_fintype_card.symm.trans primitive.card_rootsOfUnity
noncomputable abbrev grid := FourRateList128.domain H
noncomputable instance : ReedSolomon.Smooth grid := FourRateList128.smooth_of_two_pow H (e := 5) card_H
#print axioms prime
#print axioms primitive
end ProximityGap.AffineMixed635Endpoint

namespace ProximityGap.AffineStrongOperational07i
open Finset GrandChallenges Code
open scoped NNReal ENNReal
/-- No characteristic-three field has a 128-bit budget between 635 and 671. -/
theorem three_ne_zero_of_small_budget {F : Type} [Field F] [Fintype F]
    (low : 635 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 671) : (3 : F) ≠ 0 := by
  intro hz
  let _ : CharP F 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr hz
  obtain ⟨e,_,hq⟩ := FiniteField.card F 3
  rw [hq] at low high
  by_cases he : (e : ℕ) ≤ 86
  · have hh := Nat.pow_le_pow_right (by decide : 0<3) he
    norm_num at hh low high
    omega
  · have hh := Nat.pow_le_pow_right (by decide : 0<3) (show 87 ≤ (e : ℕ) by omega)
    norm_num at hh low high
    omega

/-- Powers of two cannot have any budget in this new interval. -/
theorem two_ne_zero_of_small_budget {F : Type} [Field F] [Fintype F]
    (low : 635 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 671) : (2 : F) ≠ 0 := by
  intro hz
  let _ : CharP F 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr hz
  obtain ⟨e,_,hq⟩ := FiniteField.card F 2
  rw [hq] at low high
  by_cases he : (e : ℕ) ≤ 137
  · have hh := Nat.pow_le_pow_right (by decide : 0<2) he
    norm_num at hh low high
    omega
  · have hh := Nat.pow_le_pow_right (by decide : 0<2) (show 138 ≤ (e : ℕ) by omega)
    norm_num at hh low high
    omega

/-- Powers of 5 cannot have a budget in the newly certified interval. -/
theorem five_ne_zero_of_small_budget {F : Type} [Field F] [Fintype F]
    (low : 635 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 671) : (5 : F) ≠ 0 := by
  intro hz
  let _ : CharP F 5 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr hz
  obtain ⟨e,_,hq⟩ := FiniteField.card F 5
  rw [hq] at low high
  by_cases he : (e : ℕ) ≤ 59
  · have hh := Nat.pow_le_pow_right (by decide : 0<5) he
    norm_num at hh low high
    omega
  · have hh := Nat.pow_le_pow_right (by decide : 0<5) (show 60 ≤ (e : ℕ) by omega)
    norm_num at hh low high
    omega

/-- Powers of 7 cannot have a budget in the newly certified interval. -/
theorem seven_ne_zero_of_small_budget {F : Type} [Field F] [Fintype F]
    (low : 635 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 671) : (7 : F) ≠ 0 := by
  intro hz
  let _ : CharP F 7 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr hz
  obtain ⟨e,_,hq⟩ := FiniteField.card F 7
  rw [hq] at low high
  by_cases he : (e : ℕ) ≤ 48
  · have hh := Nat.pow_le_pow_right (by decide : 0<7) he
    norm_num at hh low high
    omega
  · have hh := Nat.pow_le_pow_right (by decide : 0<7) (show 49 ≤ (e : ℕ) by omega)
    norm_num at hh low high
    omega

/-- The complete characteristic guard follows from the actual cardinality budget. -/
theorem large_char {F : Type} [Field F] [Fintype F] (p : ℕ) [CharP F p]
    (low : 635 ≤ Fintype.card F / 2^128) (high : Fintype.card F / 2^128 ≤ 671) :
    p=0 ∨ 7<p := by
  rcases CharP.char_is_prime_or_zero F p with hp | hz
  · right
    by_contra! small
    have hz : (p : F)=0 := (CharP.cast_eq_zero_iff F p p).mpr (dvd_refl p)
    have h2 := two_ne_zero_of_small_budget low high
    have h3 := three_ne_zero_of_small_budget low high
    have h5 := five_ne_zero_of_small_budget low high
    have h7 := seven_ne_zero_of_small_budget low high
    interval_cases p <;> norm_num at hp
    all_goals first | exact h2 hz | exact h3 hz | exact h5 hz | exact h7 hz
  · exact Or.inl hz

variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F]
    [DecidableEq F] (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 32)
include hn

/-- At budgets 635 through 1127 the scalar MCA first failure is exactly 28 errors. -/
theorem scalar_iff (low : 635 ≤ Fintype.card F / 2^128)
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
    by_cases old : 672 ≤ Fintype.card F / 2^128
    · exact (AffinePencil672Operational.scalar_iff D hn old high δ).mpr hδ
    have upper : Fintype.card F / 2^128 ≤ 671 := by omega
    apply le_trans ?_ (FourRateSmoothMca128.prize_band _ (Fintype.card_pos (α := F))).1
    apply epsMCA_le_of_badCount_le
    intro u
    have hit : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 5 ≤ S.card := by
      intro S hs
      by_contra! h
      exact hδ.not_ge (step.mp (hs.trans (by exact_mod_cast (show S.card ≤ 4 by omega))))
    exact (AffineStrongBound07i.mca_five_count D (u 0) (u 1) hn
      (ringChar F) (large_char (ringChar F) low upper)
      (two_ne_zero_of_small_budget low upper)
      (three_ne_zero_of_small_budget low upper) δ hit).trans low

/-- The literal nonjoint operational result at every positive width. -/
theorem positive_width_iff (low : 635 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := F) (A := Fin width → F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  classical
  rw [epsMCA_interleaved_eq]
  exact scalar_iff D hn low high δ

/-- The good radii have supremum 7/8, with equality excluded. -/
theorem threshold (low : 635 ≤ Fintype.card F / 2^128)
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
/-- The independently determined list endpoint on this same field interval. -/
theorem list_iff (low : 635 ≤ Fintype.card F / 2^128)
    (width : ℕ) (hw : 0 < width) (δ : ℝ) :
    (Lambda (ListInterpolationBoundary.words D 2 width) δ : ENNReal) ≤
      ((prizeThreshold : ℝ≥0) : ENNReal) * Fintype.card F ↔ δ < 31/32 :=
  ThirtyTwoAffineOperational.list_iff D hn (by omega) width hw δ

omit hn in
/-- A completely certified budget-635 instance, without field hypotheses. -/
theorem certified_endpoint (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := ZMod AffineMixed635Endpoint.P)
      ((ReedSolomon.code AffineMixed635Endpoint.grid 2 : Set
        (AffineMixed635Endpoint.H → ZMod AffineMixed635Endpoint.P)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  apply positive_width_iff AffineMixed635Endpoint.grid AffineMixed635Endpoint.card_H
  · rw [ZMod.card,AffineMixed635Endpoint.budget]
  · rw [ZMod.card,AffineMixed635Endpoint.budget]
    decide

#print axioms certified_endpoint
#print axioms scalar_iff
#print axioms positive_width_iff
#print axioms threshold
#print axioms list_iff
end ProximityGap.AffineStrongOperational07i
