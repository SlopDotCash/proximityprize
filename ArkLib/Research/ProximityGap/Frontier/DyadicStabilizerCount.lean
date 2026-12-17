/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Counting classes along dyadic stabilizer descent

This is the counting step of [the puncture bound](../../../../docs/research/proximity-gap/dyadic-stabilizer-punctures.md).
The geometric parameters and the existence of a covering by children are inputs.
The number of classes at each child may vary with the component and the scale.
-/

set_option autoImplicit false

namespace ProximityGap.DyadicStabilizerCount
open Finset

/-- A descent with at most A choices per scale and v scales. The indices
d and u are a dimension bound and the remaining stabilizer dimension.
In a group i the new subtorus has gained δ i dimensions. We choose among
at most z i ^ δ i classes, then lift each of the child classes at most
w i ^ δ i times. No uniformity across different groups is required. -/
inductive Cover (M A v : ℕ) : ℕ → ℕ → ℕ → Prop where
  | stop {d u n : ℕ} (endpoints : n ≤ A * M^u) : Cover M A v d u n
  | step {d u n g : ℕ} (δ z w ar : Fin g → ℕ) (cnt : (i : Fin g) → Fin (ar i) → ℕ)
      (groups : g ≤ v*A) (dim : ∀ i, δ i ≤ u)
      (split : ∀ i, z i * w i = M) (choices : ∀ i, ar i ≤ z i ^ δ i)
      (child : ∀ i c, Cover M A v d (u-δ i) (cnt i c))
      (total : n ≤ A*M^u + ∑ i : Fin g, w i ^ δ i * ∑ c : Fin (ar i), cnt i c) :
      Cover M A v (d+1) u n

/-- The cost of the new stabilizer dimensions is exactly one power of M
per dimension after combining the class count with the lifts. -/
theorem group_cost {M z w e u k R : ℕ} (cnt : Fin k → ℕ) (he : e ≤ u)
    (hs : z * w = M) (hk : k ≤ z^e) (ch : ∀ i, cnt i ≤ R * M^(u-e)) :
    w^e * ∑ i, cnt i ≤ R * M^u := by
  calc
    _ ≤ w^e * ∑ _i : Fin k, R * M^(u-e) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun i _ => ch i)
    _ = w^e * (k * (R * M^(u-e))) := by simp
    _ ≤ w^e * (z^e * (R * M^(u-e))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
    _ = R * ((z*w)^e * M^(u-e)) := by rw [mul_pow]; ring
    _ = _ := by rw [hs, ← pow_add, Nat.add_sub_of_le he]

/-- The power of M is paid only once even if positive-dimensional
stabilizers occur at many levels. -/
theorem bound {M A v d u n : ℕ} (ha : 1 ≤ A) (h : Cover M A v d u n) :
    n ≤ ((v+1)*A)^(d+1) * M^u := by
  let Q := (v+1)*A
  have hq : A ≤ Q := Nat.le_mul_of_pos_left _ (by omega)
  have hpow (j : ℕ) : 1 ≤ Q^j := Nat.one_le_pow j Q (ha.trans hq)
  induction h with
  | @stop d u n h =>
    change n ≤ Q^(d+1) * M^u
    rw [pow_succ]
    exact h.trans (Nat.mul_le_mul_right _ (hq.trans (Nat.le_mul_of_pos_left _ (hpow d))))
  | @step d u n g δ z w ar cnt groups dim split choices child total ih =>
    have each (i : Fin g) : w i ^ δ i * ∑ c : Fin (ar i), cnt i c ≤
        Q^(d+1) * M^u :=
      group_cost _ (dim i) (split i) (choices i) (ih i)
    have hs := sum_le_sum (s := (univ : Finset (Fin g))) fun i _ => each i
    rw [sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin] at hs
    have hx := hs.trans (Nat.mul_le_mul_right _ groups)
    refine total.trans ?_
    calc
      _ ≤ A * (Q^(d+1) * M^u) + v*A * (Q^(d+1) * M^u) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (hpow _))) hx
      _ = Q^((d+1)+1) * M^u := by rw [pow_succ Q (d+1)]; unfold Q; ring

#print axioms group_cost
#print axioms bound

end ProximityGap.DyadicStabilizerCount
