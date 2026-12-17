/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Small differences of path vectors in a decoding list

The sum of squared changes in occupancies is at most four times the
selection size. A dual witness for the path map makes this an upper bound
for the squared norm in the inverse Gram matrix. The argument works in
any dimensions and does not depend on the search for short relations.
-/

set_option autoImplicit false
namespace ProximityGap.ListPathMetric

open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Each inverse pair contains at most two chosen sites. A singleton
opposite site may be included as another coordinate with capacity one. -/
theorem change_bound (x y : I → ℚ) (t : ℚ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 2)
    (sx : ∑ i, x i ≤ t) (sy : ∑ i, y i ≤ t) :
    ∑ i, (x i - y i)^2 ≤ 4*t := by
  calc
    _ ≤ ∑ i, 2*(x i+y i) := by
      apply sum_le_sum
      intro i _
      obtain ⟨xl, xu⟩ := hx i
      obtain ⟨yl, yu⟩ := hy i
      nlinarith [mul_nonneg xl yl]
    _ ≤ _ := by rw [← mul_sum, sum_add_distrib]; linarith

/-- Any dual test gives a lower bound for the cost of producing a vector
v. For a full row rank matrix the inverse Gram solution attains equality
in the underlying least-squares problem. -/
theorem dual_bound (A : J → I → ℚ) (u : I → ℚ) (v z : J → ℚ)
    (ev : ∀ j, v j = ∑ i, A j i * u i) :
    2*(∑ j, z j * v j) - (∑ i, (∑ j, z j * A j i)^2) ≤ ∑ i, u i ^ 2 := by
  have e : ∑ j, z j * v j = ∑ i, (∑ j, z j * A j i)*u i := by
    simp only [ev, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  rw [e, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  nlinarith [sq_nonneg (u i - ∑ j, z j * A j i)]

/-- If v = A Aᵀ z then zᵀv is at most the direct selection cost. -/
theorem path_metric (A : J → I → ℚ) (x y : I → ℚ) (v z : J → ℚ) (t : ℚ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 2)
    (sx : ∑ i, x i ≤ t) (sy : ∑ i, y i ≤ t)
    (ev : ∀ j, v j = ∑ i, A j i * (x i - y i))
    (gram : ∀ j, v j = ∑ i, A j i * (∑ k, z k * A k i)) :
    ∑ j, z j * v j ≤ 4*t := by
  have eq : ∑ j, z j * v j = ∑ i, (∑ j, z j * A j i)^2 := by
    conv_lhs => simp only [gram, mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sq, sum_mul]
    simp only [mul_sum, mul_assoc]
  have bound := dual_bound A (fun i => x i-y i) v z ev
  linarith [change_bound x y t hx hy sx sy]

omit [Fintype I] [Fintype J] in
/-- Any message with more hits than its mask and selected fibres supply
has a nonzero hit. Count the union over possible witness sites. -/
theorem extra_hit_bound [DecidableEq I] (sites : Finset I)
    (messages : Finset J) (mask : Finset I) (selected hit : J → Finset I)
    (s c : ℕ)
    (size : ∀ j ∈ messages, (selected j).card ≤ s)
    (points : ∀ j ∈ messages, hit j ⊆ sites)
    (many : ∀ j ∈ messages, s + mask.card < (hit j).card)
    (localCap : ∀ i ∈ sites,
      (messages.filter fun j => i ∈ hit j ∧ i ∉ mask ∧ i ∉ selected j).card ≤ c) :
    messages.card ≤ sites.card * c := by
  classical
  let E (i : I) := messages.filter fun j => i ∈ hit j ∧ i ∉ mask ∧ i ∉ selected j
  have cover : messages ⊆ sites.biUnion E := by
    intro j hj
    have fail : ¬ hit j ⊆ selected j ∪ mask := by
      intro h
      exact (not_le_of_gt (many j hj)) <|
        (Finset.card_le_card h).trans <| (Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (size j hj) _)
    obtain ⟨i, hi, ho⟩ := Finset.not_subset.mp fail
    simp only [Finset.mem_union, not_or] at ho
    exact Finset.mem_biUnion.mpr
      ⟨i, points j hj hi, Finset.mem_filter.mpr ⟨hj, hi, ho.2, ho.1⟩⟩
  calc
    _ ≤ (sites.biUnion E).card := Finset.card_le_card cover
    _ ≤ ∑ i ∈ sites, (E i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ sites, c := Finset.sum_le_sum localCap
    _ = _ := by simp

/-- A one-site population below the displayed number remains safe even
after summing all sites, all products and all sizes through 33. -/
theorem bls_margin :
    (2:ℕ)^30 * (34 * 256 * 4096292960370091111390) <
    52435875175126190479447740508185965837690552500527637822603658699938581184513 /
    2^128 := by decide

#print axioms change_bound
#print axioms dual_bound
#print axioms path_metric
#print axioms extra_hit_bound
#print axioms bls_margin
end ProximityGap.ListPathMetric
