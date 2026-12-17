/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SharedCircuitThreshold

/-! # A certified 135-bit prime with budget 74 and a smooth 16-site subgroup -/
set_option autoImplicit false
set_option maxRecDepth 12000
namespace ProximityGap.SixteenAffineEndpointField
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)
abbrev P : ℕ := 19027 * 2^120 + 1

theorem prime : Nat.Prime P := by
  apply lucas_primality P 3 (by rw [← binaryPow_eq_pow]; decide)
  intro v hv hd
  rw [show P-1 = 2^120 * (53 * 359) by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hodd with hfirst | hsecond
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 53)).mp hfirst
      rw [← binaryPow_eq_pow]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 359)).mp hsecond
      rw [← binaryPow_eq_pow]
      decide

instance : Fact P.Prime := ⟨prime⟩
abbrev generator : ZMod P := 21406346321663644737141767503162483986978

theorem primitive : IsPrimitiveRoot generator 16 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 3)
  all_goals rw [← binaryPow_eq_pow]; decide

theorem budget : P / 2^128 = 74 := by decide
theorem field_size : P < 2^256 := by decide

noncomputable def H : Subgroup (ZMod P)ˣ := rootsOfUnity 16 (ZMod P)
noncomputable instance : Fintype H := Fintype.ofFinite H

theorem card_H : Fintype.card H = 16 :=
  Nat.card_eq_fintype_card.symm.trans primitive.card_rootsOfUnity

noncomputable abbrev grid := FourRateList128.domain H
noncomputable instance : ReedSolomon.Smooth grid := FourRateList128.smooth_of_two_pow H (e := 4) card_H

#print axioms prime
#print axioms primitive
#print axioms budget
end ProximityGap.SixteenAffineEndpointField
