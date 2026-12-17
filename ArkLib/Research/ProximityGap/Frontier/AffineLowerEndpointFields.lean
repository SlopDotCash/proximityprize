/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SharedCircuitThreshold

/-! # Certified 138-bit and 139-bit fields at the 705 and 1419 operational budget endpoints -/
set_option autoImplicit false
set_option maxRecDepth 12000
namespace ProximityGap.AffineLowerEndpointFields
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)

namespace Five
abbrev P : ℕ := 180717 * 2^120 + 1

theorem prime : Nat.Prime P := by
  apply lucas_primality P 7 (by rw [← binaryPow_eq_pow]; decide)
  intro v hv hd
  rw [show P-1 = 2^120 * (3 * (59 * 1021)) by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hodd with hfirst | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 3)).mp hfirst
      rw [← binaryPow_eq_pow]
      decide
    · rcases hv.dvd_mul.mp hrest with hsecond | hthird
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 59)).mp hsecond
        rw [← binaryPow_eq_pow]
        decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 1021)).mp hthird
        rw [← binaryPow_eq_pow]
        decide

instance : Fact P.Prime := ⟨prime⟩
abbrev generator : ZMod P := 187471492025773990808429302170828637642908

theorem primitive : IsPrimitiveRoot generator 32 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 4)
  all_goals rw [← binaryPow_eq_pow]; decide

theorem budget : P / 2^128 = 705 := by decide
theorem field_size : P < 2^256 := by decide

noncomputable def H : Subgroup (ZMod P)ˣ := rootsOfUnity 32 (ZMod P)
noncomputable instance : Fintype H := Fintype.ofFinite H

theorem card_H : Fintype.card H = 32 :=
  Nat.card_eq_fintype_card.symm.trans primitive.card_rootsOfUnity

noncomputable abbrev grid := FourRateList128.domain H
noncomputable instance : ReedSolomon.Smooth grid := FourRateList128.smooth_of_two_pow H (e := 5) card_H

#print axioms prime
#print axioms primitive
#print axioms budget
end Five

namespace Four
abbrev P : ℕ := 363295 * 2^120 + 1

theorem prime : Nat.Prime P := by
  apply lucas_primality P 3 (by rw [← binaryPow_eq_pow]; decide)
  intro v hv hd
  rw [show P-1 = 2^120 * (5 * (113 * 643)) by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hodd with hfirst | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 5)).mp hfirst
      rw [← binaryPow_eq_pow]
      decide
    · rcases hv.dvd_mul.mp hrest with hsecond | hthird
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 113)).mp hsecond
        rw [← binaryPow_eq_pow]
        decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 643)).mp hthird
        rw [← binaryPow_eq_pow]
        decide

instance : Fact P.Prime := ⟨prime⟩
abbrev generator : ZMod P := 18997276667314150618946865213812968349642

theorem primitive : IsPrimitiveRoot generator 32 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 4)
  all_goals rw [← binaryPow_eq_pow]; decide

theorem budget : P / 2^128 = 1419 := by decide
theorem field_size : P < 2^256 := by decide

noncomputable def H : Subgroup (ZMod P)ˣ := rootsOfUnity 32 (ZMod P)
noncomputable instance : Fintype H := Fintype.ofFinite H

theorem card_H : Fintype.card H = 32 :=
  Nat.card_eq_fintype_card.symm.trans primitive.card_rootsOfUnity

noncomputable abbrev grid := FourRateList128.domain H
noncomputable instance : ReedSolomon.Smooth grid := FourRateList128.smooth_of_two_pow H (e := 5) card_H

#print axioms prime
#print axioms primitive
#print axioms budget
end Four
end ProximityGap.AffineLowerEndpointFields
