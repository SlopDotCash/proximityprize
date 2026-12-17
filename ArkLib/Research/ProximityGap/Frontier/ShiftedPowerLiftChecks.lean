/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ShiftedPowerLift
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Concrete clients of the shifted power lift

These checks specialize the unconditional API, including empty index sets,
branch values, and surjectivity in inseparable characteristic.
-/
set_option autoImplicit false
open MvPolynomial

namespace ProximityGap.ShiftedPowerLiftChecks
open ShiftedPowerLift
variable {F : Type*} [Field F] [IsAlgClosed F]

theorem weights_one_one [CharZero F] (J : Finset (Fin 2 → F)) :
    ∃ (γ : Fin 2 → F) (U : Finset (Fin 2 → F)),
      U.card = J.card ∧ ∀ x, x ∈ U ↔ powerMap ![1,1] γ x ∈ J := by
  obtain ⟨γ, U, _, hc, hm, _⟩ := exists_finite_lift ![1,1]
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) J
  exact ⟨γ, U, by simpa [Fin.prod_univ_succ] using hc, hm⟩

theorem weights_two_three [CharZero F] (J : Finset (Fin 2 → F)) :
    ∃ (γ : Fin 2 → F) (U : Finset (Fin 2 → F)),
      U.card = J.card * 6 ∧ ∀ x, x ∈ U ↔ powerMap ![2,3] γ x ∈ J := by
  obtain ⟨γ, U, _, hc, hm, _⟩ := exists_finite_lift ![2,3]
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) J
  exact ⟨γ, U, by simpa [Fin.prod_univ_succ] using hc, hm⟩

theorem weights_one_two_four [CharZero F] (J : Finset (Fin 3 → F)) :
    ∃ (γ : Fin 3 → F) (U : Finset (Fin 3 → F)),
      U.card = J.card * 8 ∧ ∀ x, x ∈ U ↔ powerMap ![1,2,4] γ x ∈ J := by
  obtain ⟨γ, U, _, hc, hm, _⟩ := exists_finite_lift ![1,2,4]
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) J
  exact ⟨γ, U, by simpa [Fin.prod_univ_succ] using hc, hm⟩

theorem no_variables (J : Finset (Fin 0 → F)) :
    ∃ (γ : Fin 0 → F) (U : Finset (Fin 0 → F)),
      U.card = J.card ∧ ∀ x, x ∈ U ↔ powerMap (fun _ => 0) γ x ∈ J := by
  obtain ⟨γ, U, _, hc, hm, _⟩ := exists_finite_lift (fun _ : Fin 0 => 0)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) J
  exact ⟨γ, U, by simpa using hc, hm⟩

theorem one_branched_coordinate [CharZero F] (γ : Fin 2 → F) (b : F)
    (hb : b ≠ γ 1) : (fiber ![2,3] γ ![γ 0,b]).card = 3 := by
  rw [card_fiber_with_branch ![2,3]
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)]
  simp [Fin.prod_univ_succ, hb]

theorem all_coordinates_branched [CharZero F] (γ : Fin 3 → F) :
    (fiber ![1,2,4] γ γ).card = 1 := by
  rw [card_fiber_with_branch ![1,2,4]
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)]
  simp

theorem characteristic_three_surjective [CharP F 3] (γ : Fin 1 → F) :
    Function.Surjective (powerMap (fun _ : Fin 1 => 3) γ) :=
  powerMap_surjective _ (by intro i; norm_num) γ

theorem characteristic_three_injective [CharP F 3] (γ : Fin 1 → F) :
    Function.Injective (pullback (fun _ : Fin 1 => 3) γ) :=
  pullback_injective _ (by intro i; norm_num) γ

omit [IsAlgClosed F] in
theorem weighted_monomial_degree (γ : Fin 2 → F) (c : F) :
    (pullback ![2,3] γ
      (monomial (Finsupp.single 0 2 + Finsupp.single 1 3) c)).totalDegree ≤ 13 := by
  have h := totalDegree_pullback_monomial_le ![2,3] γ
    (Finsupp.single 0 2 + Finsupp.single 1 3) c
  simpa [map_add, Finsupp.weight_single] using h

#print axioms weights_one_one
#print axioms weights_two_three
#print axioms weights_one_two_four
#print axioms no_variables
#print axioms one_branched_coordinate
#print axioms all_coordinates_branched
#print axioms characteristic_three_surjective
#print axioms characteristic_three_injective
#print axioms weighted_monomial_degree

end ProximityGap.ShiftedPowerLiftChecks
