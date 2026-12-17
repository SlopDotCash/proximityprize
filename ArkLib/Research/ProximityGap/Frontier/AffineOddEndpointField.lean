/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SharedCircuitThreshold

/-! # A certified 139-bit prime at the odd-characteristic budget-1413 endpoint -/
set_option autoImplicit false
set_option maxRecDepth 12000
namespace ProximityGap.AffineOddEndpointField
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)
abbrev P : ℕ := 1447227 * 2^118 + 1

theorem prime : Nat.Prime P := by
  apply lucas_primality P 13 (by rw [← binaryPow_eq_pow]; decide)
  intro v hv hd
  rw [show P-1 = 2^118 * (3^4 * (17 * 1051)) by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hodd with hfirst | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 3)).mp (hv.dvd_of_dvd_pow hfirst)
      rw [← binaryPow_eq_pow]
      decide
    · rcases hv.dvd_mul.mp hrest with hsecond | hthird
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 17)).mp hsecond
        rw [← binaryPow_eq_pow]
        decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 1051)).mp hthird
        rw [← binaryPow_eq_pow]
        decide

instance : Fact P.Prime := ⟨prime⟩
abbrev generator : ZMod P := 213025260915691205169672950937979167928145

theorem primitive : IsPrimitiveRoot generator 32 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 4)
  all_goals rw [← binaryPow_eq_pow]; decide

theorem budget : P / 2^128 = 1413 := by decide
theorem field_size : P < 2^256 := by decide
theorem two_ne_zero : (2 : ZMod P) ≠ 0 := by decide

noncomputable def H : Subgroup (ZMod P)ˣ := rootsOfUnity 32 (ZMod P)
noncomputable instance : Fintype H := Fintype.ofFinite H

theorem card_H : Fintype.card H = 32 :=
  Nat.card_eq_fintype_card.symm.trans primitive.card_rootsOfUnity

noncomputable abbrev grid := FourRateList128.domain H
noncomputable instance : ReedSolomon.Smooth grid := FourRateList128.smooth_of_two_pow H (e := 5) card_H

#print axioms prime
#print axioms primitive
#print axioms budget
end ProximityGap.AffineOddEndpointField
