/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Support.BinaryPower
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # A smooth prime strictly inside the new quarter-rate field interval

This supplies a nonvacuous production-size input to the written construction
in `quarter-block-anchor.md`. It certifies the prime and a primitive root of
order `2 ^ 30`; it does not formalize the external mask census or MCA ceiling.
The Lucas certificate uses the existing kernel-checked binary-power API.
-/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace ProximityGap.QuarterBlockAnchorPrime
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)

/-- A 256-bit prime in the newly covered interval. -/
abbrev P : ℕ := 19131 * 2 ^ 241 + 1

/-- Complete Lucas certificate: the odd part is `3 * 7 * 911`. -/
theorem prime : Nat.Prime P := by
  have hmain : (10 : ZMod P) ^ (P - 1) = 1 := by
    rw [← binaryPow_eq_pow]
    decide
  refine lucas_primality P 10 hmain ?_
  intro v hv hd
  rw [show P - 1 = 2 ^ 241 * (3 * (7 * 911)) by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hodd with h3 | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 3)).mp h3
      rw [← binaryPow_eq_pow]
      decide
    · rcases hv.dvd_mul.mp hrest with h7 | h911
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 7)).mp h7
        rw [← binaryPow_eq_pow]
        decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 911)).mp h911
        rw [← binaryPow_eq_pow]
        decide

instance : Fact (Nat.Prime P) := ⟨prime⟩

/-- A primitive root for an actual length-`2^30` evaluation subgroup. -/
theorem primitive : IsPrimitiveRoot
    (50501573366743570895094212487616697299313735170020736931222638109214104339997 : ZMod P)
    (2 ^ 30) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 29)
  all_goals rw [← binaryPow_eq_pow]; decide

/-- The old split-branch cutoff excludes this prime, and the new cutoff includes it. -/
theorem inside_extension :
    67080335775319950793255579884657789532758641070433297760349027955616528728064 < P ∧
    P < (198726423740475926582530676337655006074 - 18) * 2 ^ 128 ∧
    2 ^ 255 < P ∧ P < 2 ^ 256 ∧ 2 ^ 30 ∣ P - 1 := by
  decide

#print axioms prime
#print axioms primitive
#print axioms inside_extension

end ProximityGap.QuarterBlockAnchorPrime
