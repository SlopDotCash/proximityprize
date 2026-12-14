/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Upper bounds for fractional allocations of signed tags

Each occurrence of an incident tag adds its allocated number of hits to
the support. The weight on a support is in eighths. No symmetry of the
allocation is required. A bound on the weighted load at every tag thus
certifies a cap for arbitrary mixtures of hits.
-/

set_option autoImplicit false
open Finset
namespace ProximityGap.AdjacentAnchorBudget

/-- A simultaneous bound in which the allocation may be split across
different tags, and several tags can contribute to the same support. -/
theorem weighted_bound {A B : Type} (U F : Finset A) (V : Finset B)
    (incident : A → B → Prop)
    [∀ x y, Decidable (incident x y)] (weight : A → ℕ) (slots : B → ℕ)
    (gain price capacity credit : ℕ)
    (sub : F ⊆ U)
    (bound : ∀ x ∈ U, weight x ≤ 8)
    (mass : ∑ x ∈ U, weight x = 8 * credit)
    (load : ∀ v ∈ V, (∑ x ∈ U, if incident x v then weight x else 0) ≤ 8 * price)
    (space : ∑ v ∈ V, slots v ≤ capacity)
    (cover : ∀ x ∈ F, gain ≤ ∑ v ∈ V, if incident x v then slots v else 0) :
    gain * F.card + gain * credit ≤ gain * U.card + price * capacity := by
  classical
  have used : gain * (∑ x ∈ F, weight x) ≤ 8 * price * capacity := by
    calc
      _ = ∑ x ∈ F, gain * weight x := mul_sum _ _ _
      _ ≤ ∑ x ∈ F, (∑ v ∈ V, if incident x v then slots v else 0) * weight x :=
        sum_le_sum fun x hx => Nat.mul_le_mul_right _ (cover x hx)
      _ ≤ ∑ x ∈ U, (∑ v ∈ V, if incident x v then slots v else 0) * weight x :=
        sum_le_sum_of_subset sub
      _ = ∑ v ∈ V, (∑ x ∈ U, if incident x v then weight x else 0) * slots v := by
        simp only [sum_mul, ite_mul, zero_mul]
        rw [sum_comm]
        simp only [Nat.mul_comm]
      _ ≤ ∑ v ∈ V, (8 * price) * slots v :=
        sum_le_sum fun v hv => Nat.mul_le_mul_right _ (load v hv)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ space
  have balance : (∑ x ∈ U, weight x) ≤
      8 * (U.card - F.card) + (∑ x ∈ F, weight x) := by
    calc
      _ = (∑ x ∈ U \ F, weight x) + (∑ x ∈ F, weight x) :=
        (sum_sdiff sub).symm
      _ ≤ (∑ _x ∈ U \ F, 8) + (∑ x ∈ F, weight x) :=
        Nat.add_le_add_right (sum_le_sum fun x hx => bound x (mem_sdiff.mp hx).1) _
      _ = _ := by simp [card_sdiff_of_subset sub, Nat.mul_comm]
  rw [mass] at balance
  have inc := card_le_card sub
  have cleared : 8 * F.card + 8 * credit ≤ 8 * U.card + ∑ x ∈ F, weight x := by omega
  have h := Nat.mul_le_mul_left gain cleared
  simp only [Nat.mul_add, Nat.mul_left_comm gain 8] at h
  rw [Nat.mul_assoc] at used
  omega

/-- Apply both price certificates to an arbitrary feasible count. -/
theorem numeric_bounds (x y : ℕ)
    (hx : 15 * x + 15 * 2440032828 ≤ 15 * 2759171787 + 89 * (15 * 8388608 + 1))
    (hy : 6 * y + 6 * 2075666714 ≤ 6 * 2759171787 + 62 * (15 * 8388608 + 1)) :
    x ≤ 1065725076 ∧ x ≤ 2 ^ 30 ∧ y ≤ 1983739323 ∧ y ≤ 2 ^ 31 := by
  omega

#print axioms weighted_bound
#print axioms numeric_bounds
end ProximityGap.AdjacentAnchorBudget
