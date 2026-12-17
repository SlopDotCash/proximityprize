/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Card

/-! # Fibre collisions under a permutation

On each fibre compare two rows of the collision matrix, pairing
the row at x with the row at σ x. They have disjoint support unless
the two values agree. The permutation need not act freely.
-/
set_option autoImplicit false
open Finset

namespace ProximityGap.WeightedFibreJohnson

variable {Y M K L : Type*} [Fintype Y] [Fintype M] [DecidableEq K] [DecidableEq L]

/-- Multiplicity of a value on a given fibre. -/
def weight (V : Y → M → K) (y : Y) (v : K) : ℕ :=
  (univ.filter fun x => V y x = v).card

/-- Total number of agreements with a permuted copy of the array. -/
def «matches» (V : Y → M → K) (σ : Equiv.Perm M) : ℕ :=
  ∑ y, (univ.filter fun x => V y x = V y (σ x)).card

omit [Fintype Y] in
theorem fibreEnergy [Fintype K] (V : Y → M → K) (y : Y) :
    (∑ v, (weight V y v)^2) = ∑ x, weight V y (V y x) := by
  calc
    _ = ∑ v, ∑ x, if V y x = v then weight V y v else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,sq]
      rfl
    _ = _ := by
      rw [sum_comm]
      simp

omit [Fintype Y] in
private theorem paired (V : Y → M → K) (y : Y) (x u : M) :
    weight V y (V y x) + weight V y (V y u) ≤
      (1 + if V y x = V y u then 1 else 0) * Fintype.card M := by
  have h (z : M) :
      (if V y z = V y x then 1 else 0 : ℕ) + (if V y z = V y u then 1 else 0) ≤
        1 + if V y x = V y u then 1 else 0 := by
    by_cases he : V y z = V y x
    · rw [he]
      simp
    · rw [ite_eq_right he]
      split_ifs <;> decide
  unfold weight
  rw [card_filter,card_filter,← sum_add_distrib,Nat.mul_comm]
  simpa only [sum_const,card_univ,Nat.nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun z _ => h z)

omit [Fintype Y] in
private theorem fibreShift [Fintype K] (V : Y → M → K) (σ : Equiv.Perm M) (y : Y) :
    (∑ v, (weight V y v)^2) + (∑ v, (weight V y v)^2) ≤
      (Fintype.card M + (univ.filter fun x => V y x = V y (σ x)).card) * Fintype.card M := by
  have h := sum_le_sum (s := univ) (fun x _ => paired V y x (σ x))
  rw [sum_add_distrib,Equiv.sum_comp σ (fun x => weight V y (V y x)),
    ← sum_mul,sum_add_distrib,sum_const,card_univ,Nat.nsmul_eq_mul,Nat.mul_one] at h
  rw [fibreEnergy,card_filter]
  exact h

/-- Twice the sum of squared multiplicities is bounded by the fibre
size times the total number of entries plus the shift agreements. -/
theorem collisionShift [Fintype K] (V : Y → M → K) (σ : Equiv.Perm M) :
    (∑ y, ∑ v, (weight V y v)^2) + (∑ y, ∑ v, (weight V y v)^2) ≤
      (Fintype.card Y * Fintype.card M + «matches» V σ) * Fintype.card M := by
  have h := sum_le_sum (s := univ) (fun y _ => fibreShift V σ y)
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,sum_const,card_univ,Nat.nsmul_eq_mul] at h
  exact h

/-- Every entry contributes at most one shift agreement plus one
extra exactly when both arrays agree with their shifted copies. -/
theorem matchesPair (V : Y → M → K) (W : Y → M → L) (σ : Equiv.Perm M) :
    «matches» V σ + «matches» W σ ≤ Fintype.card Y * Fintype.card M +
      ∑ y, (univ.filter fun x => V y x = V y (σ x) ∧ W y x = W y (σ x)).card := by
  have h (y : Y) (x : M) :
      (if V y x = V y (σ x) then 1 else 0 : ℕ) +
        (if W y x = W y (σ x) then 1 else 0) ≤
        1 + if V y x = V y (σ x) ∧ W y x = W y (σ x) then 1 else 0 := by
    by_cases hv : V y x = V y (σ x) <;>
      by_cases hw : W y x = W y (σ x) <;> simp [hv,hw]
  have total := sum_le_sum (s := univ) (fun y _ =>
    sum_le_sum (s := univ) (fun x _ => h y x))
  simp only [sum_add_distrib,sum_const,card_univ,Nat.nsmul_eq_mul,Nat.mul_one] at total
  simp only [«matches»,card_filter]
  exact total

#print axioms collisionShift
#print axioms matchesPair
end ProximityGap.WeightedFibreJohnson
