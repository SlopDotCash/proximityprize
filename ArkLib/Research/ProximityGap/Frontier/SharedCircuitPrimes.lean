/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SharedCircuitWindows

/-! # Explicit prime fields strictly below the previous two MCA packing prices -/

set_option autoImplicit false
-- Binary powering in the Lucas certificates unfolds 247-bit exponents.
set_option maxRecDepth 12000
namespace ProximityGap.SharedCircuitPrice
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)
open GrandChallenges

/-- A 242-bit prime in the first extension. -/
abbrev P : ℕ := 17237 * 2 ^ 227 + 1
/-- A 247-bit prime in the second extension. -/
abbrev Q : ℕ := 8943 * 2 ^ 233 + 1

theorem prime_P : Nat.Prime P := by
  have hmain : (3 : ZMod P) ^ (P - 1) = 1 := by rw [← binaryPow_eq_pow]; decide
  refine lucas_primality P 3 hmain ?_
  intro v hv hd
  rw [show P - 1 = 2 ^ 227 * (11 * 1567) by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hodd with h11 | h1567
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 11)).mp h11
      rw [← binaryPow_eq_pow]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by norm_num : Nat.Prime 1567)).mp h1567
      rw [← binaryPow_eq_pow]
      decide

theorem prime_Q : Nat.Prime Q := by
  have hmain : (7 : ZMod Q) ^ (Q - 1) = 1 := by rw [← binaryPow_eq_pow]; decide
  refine lucas_primality Q 7 hmain ?_
  intro v hv hd
  rw [show Q - 1 = 2 ^ 233 * (3 * (11 * 271)) by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hodd with h3 | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 3)).mp h3
      rw [← binaryPow_eq_pow]
      decide
    · rcases hv.dvd_mul.mp hrest with h11 | h271
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 11)).mp h11
        rw [← binaryPow_eq_pow]
        decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 271)).mp h271
        rw [← binaryPow_eq_pow]
        decide

instance : Fact (Nat.Prime P) := ⟨prime_P⟩
instance : Fact (Nat.Prime Q) := ⟨prime_Q⟩

theorem primitive_P :
    IsPrimitiveRoot
      (164513378917352591946417012792190657140158783211921674142478353602468636 : ZMod P)
      128 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 6)
  all_goals rw [← binaryPow_eq_pow]; decide

theorem primitive_Q :
    IsPrimitiveRoot
      (86717565654816881129941906585815126262331842258954516539842856103836826031 : ZMod Q)
      128 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 6)
  all_goals rw [← binaryPow_eq_pow]; decide

/-- The new windows apply and the detecting-only tests do not. -/
theorem prime_budgets :
    Window P false ∧ P / 2 ^ 128 < cap 128 64 67 ∧
    Window Q true ∧ Q / 2 ^ 128 < Nat.choose 128 65 / 65 := by
  simp only [Window, cap, Nat.choose_eq_descFactorial_div_factorial]
  decide

noncomputable def HP : Subgroup (ZMod P)ˣ := rootsOfUnity 128 (ZMod P)
noncomputable def HQ : Subgroup (ZMod Q)ˣ := rootsOfUnity 128 (ZMod Q)
noncomputable instance : Fintype HP := Fintype.ofFinite HP
noncomputable instance : Fintype HQ := Fintype.ofFinite HQ

theorem card_HP : Fintype.card HP = 128 :=
  Nat.card_eq_fintype_card.symm.trans primitive_P.card_rootsOfUnity
theorem card_HQ : Fintype.card HQ = 128 :=
  Nat.card_eq_fintype_card.symm.trans primitive_Q.card_rootsOfUnity

noncomputable abbrev gridP := FourRateList128.domain HP
noncomputable abbrev gridQ := FourRateList128.domain HQ
noncomputable instance : ReedSolomon.Smooth gridP := FourRateList128.smooth HP card_HP
noncomputable instance : ReedSolomon.Smooth gridQ := FourRateList128.smooth HQ card_HQ

/-- Both literal prize contracts on both certified grids, for any positive list width. -/
theorem concrete (m : ℕ) (hm : 0 < m) :
    (mcaPrize gridP ∧ listDecodingPrize gridP m) ∧
    (mcaPrize gridQ ∧ listDecodingPrize gridQ m) := by
  constructor
  · apply both_prizes gridP card_HP (late := false) _ m hm
    rw [ZMod.card]
    exact prime_budgets.1
  · apply both_prizes gridQ card_HQ (late := true) _ m hm
    rw [ZMod.card]
    exact prime_budgets.2.2.1

#print axioms prime_P
#print axioms prime_Q
#print axioms primitive_P
#print axioms primitive_Q
#print axioms prime_budgets
#print axioms concrete

end ProximityGap.SharedCircuitPrice
