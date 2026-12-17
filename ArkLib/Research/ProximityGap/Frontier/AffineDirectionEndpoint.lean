/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ThirtyTwoAffineOperational

/-! # A smooth field at budget 631

This file proves failure at four agreements and the exact list boundary.
The five-agreement upper estimate uses additional written geometry.
-/
set_option autoImplicit false
set_option maxRecDepth 12000

namespace ProximityGap.AffineDirectionEndpoint
open Finset GrandChallenges Code
open scoped NNReal ENNReal
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)

abbrev P : ℕ := 2527 * 2^126 + 1

theorem prime : Nat.Prime P := by
  apply lucas_primality P 3 (by rw [← binaryPow_eq_pow]; decide)
  intro v hv hd
  rw [show P-1 = 2^126 * (7 * 19^2) by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hodd with hfirst | hlast
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 7)).mp hfirst
      rw [← binaryPow_eq_pow]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 19)).mp
        (hv.dvd_of_dvd_pow hlast)
      rw [← binaryPow_eq_pow]
      decide

instance : Fact P.Prime := ⟨prime⟩
abbrev generator : ZMod P := 1954069670061537279778233137763515642411

theorem primitive : IsPrimitiveRoot generator 32 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 4)
  all_goals rw [← binaryPow_eq_pow]; decide

theorem budget : P / 2^128 = 631 := by decide

noncomputable def H : Subgroup (ZMod P)ˣ := rootsOfUnity 32 (ZMod P)
noncomputable instance : Fintype H := Fintype.ofFinite H

theorem card_H : Fintype.card H = 32 :=
  Nat.card_eq_fintype_card.symm.trans primitive.card_rootsOfUnity

noncomputable abbrev grid := FourRateList128.domain H
noncomputable instance : ReedSolomon.Smooth grid := FourRateList128.smooth_of_two_pow H (e := 5) card_H

theorem bad_at_28 (width : ℕ) [NeZero width] (δ : ℝ≥0) (h : 28/32 ≤ δ) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) <
      epsMCA (F := ZMod P) ((ReedSolomon.code grid 2 : Set (H → ZMod P)) ^⋈ (Fin width)) δ := by
  rw [epsMCA_interleaved_eq]
  apply ThirtyTwoAffineOperational.four_failure grid card_H
  · rw [ZMod.card, budget]; decide
  · rw [ZMod.card, budget]; decide
  · rw [card_H]
    norm_num [tsub_mul, tsub_le_iff_right]
    linarith

theorem list_iff (width : ℕ) (hw : 0 < width) (δ : ℝ) :
    (Lambda (ListInterpolationBoundary.words grid 2 width) δ : ENNReal) ≤
      ((prizeThreshold : ℝ≥0) : ENNReal) * Fintype.card (ZMod P) ↔ δ < 31/32 :=
  ThirtyTwoAffineOperational.list_iff grid card_H (by rw [ZMod.card, budget]; decide) width hw δ

#print axioms prime
#print axioms primitive
#print axioms budget
#print axioms bad_at_28
#print axioms list_iff
end ProximityGap.AffineDirectionEndpoint
