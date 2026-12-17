/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Triangles of selectors and the involutions they determine

The coefficient relation is obtained after cancelling a common
locator. The agreement lemma glues partial translations even when
no three inputs are assumed to have a common witness in advance.
-/

set_option autoImplicit false
namespace ProximityGap.ListSumTriangles
open Finset

variable {K : Type*} [Field K]

/-- Three directed sides of a triangle sum to zero. Write their
quadratic directions as (1, -uᵢ, vᵢ). Any nonzero third side
forces the third direction onto the line through the first two. -/
theorem triangle (a b c u v w r s t : K)
    (hc : c ≠ 0)
    (leading : a + b + c = 0) (middle : a * u + b * v + c * w = 0)
    (trailing : a * r + b * s + c * t = 0) :
    (v-u)*(t-r) = (s-r)*(w-u) := by
  apply mul_left_cancel₀ hc
  linear_combination (v-u)*trailing - (s-r)*middle + (u*s-r*v)*leading

/-- Two disjoint pairs give a nonsingular involution.
Here the equation of the line is A*xy + B*(x+y) + C = 0. -/
theorem nonsingular (A B C x y z w : K)
    (h : A ≠ 0 ∨ B ≠ 0)
    (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w)
    (first : A * x * y + B * (x + y) + C = 0)
    (second : A * z * w + B * (z + w) + C = 0) :
    B^2 - A*C ≠ 0 := by
  intro zero
  have ha : A ≠ 0 := by
    intro ha
    subst A
    simp only [zero_mul, sub_zero, sq_eq_zero_iff] at zero
    exact h.elim (fun f => f rfl) (fun f => f zero)
  have l : (A*x+B)*(A*y+B) = 0 := by linear_combination A*first + zero
  have m : (A*z+B)*(A*w+B) = 0 := by linear_combination A*second + zero
  have unique (i j : K) (hi : A*i+B = 0) (hj : A*j+B = 0) : i = j := by
    apply mul_left_cancel₀ ha
    linear_combination hi - hj
  rcases mul_eq_zero.mp l with hx | hy <;> rcases mul_eq_zero.mp m with hz | hw
  · exact xz (unique _ _ hx hz)
  · exact xw (unique _ _ hx hw)
  · exact yz (unique _ _ hy hz)
  · exact yw (unique _ _ hy hw)

/-- The partner in a disjoint pair is recovered by a fractional linear map. -/
theorem partner (A B C x y : K) (hn : B ^ 2 - A * C ≠ 0)
    (pair : A * x * y + B * (x + y) + C = 0) :
    A*x+B ≠ 0 ∧ y = (-B*x-C)/(A*x+B) := by
  have den : A*x+B ≠ 0 := by
    intro h
    apply hn
    linear_combination (A*y+B)*h - A*pair
  refine ⟨den, (eq_div_iff den).mpr ?_⟩
  linear_combination pair

/-- A finite system of partial maps with agreement on three inputs
implying equality. Every input has many witnesses. A single map
covers all inputs, even if no pairwise intersection bound on domains
of the maps is given. -/
theorem glue {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (d : Finset α) (f : ι → Finset α)
    (maps : ∀ i ∈ s, f i ⊆ d)
    (agree : ∀ i ∈ s, ∀ j ∈ s, 3 ≤ (f i ∩ f j).card → f i = f j)
    (plenty : ∀ x ∈ d, 244 ≤ (s.filter (fun i => x ∈ f i)).card)
    (many : 129 ≤ d.card) (few : s.card ≤ 379) :
    ∃ i ∈ s, f i = d := by
  classical
  have count (t : Finset α) (v : Finset ι) :
      ∑ x ∈ t, (v.filter (fun i => x ∈ f i)).card =
        ∑ i ∈ v, (t ∩ f i).card := by
    simp only [card_filter, ← filter_mem_eq_inter]
    rw [sum_comm]
  have big : ∃ i ∈ s, 20 ≤ (f i).card := by
    by_contra! h
    have lo := sum_le_sum (s := d) plenty
    rw [count d s] at lo
    have hi : ∑ i ∈ s, (d ∩ f i).card ≤ ∑ _i ∈ s, 20 :=
      sum_le_sum fun i hi => (card_le_card inter_subset_right).trans (h i hi).le
    have both := lo.trans hi
    simp only [sum_const, smul_eq_mul] at both
    omega
  obtain ⟨i, hi, large⟩ := big
  refine ⟨i, hi, Subset.antisymm (maps i hi) ?_⟩
  intro x hx
  by_contra bad
  let v := s.filter (fun j => x ∈ f j)
  have sub : v ⊆ s := filter_subset _ _
  have vsize : 244 ≤ v.card := plenty x hx
  have cap : ∑ j ∈ v, (f i ∩ f j).card ≤ ∑ _j ∈ v, 2 := by
    apply sum_le_sum
    intro j hj
    by_contra! h
    apply bad
    rw [agree i hi j (sub hj) h]
    exact (mem_filter.mp hj).2
  have low : ∑ _y ∈ f i, 109 ≤ ∑ y ∈ f i, (v.filter (fun j => y ∈ f j)).card := by
    apply sum_le_sum
    intro y hy
    have hy' := plenty y (maps i hi hy)
    let w := s.filter (fun j => y ∈ f j)
    have wsize : 244 ≤ w.card := hy'
    have uni := card_le_card (show v ∪ w ⊆ s from union_subset sub (filter_subset _ _))
    have sizes := card_union_add_card_inter v w
    have eqn : v.filter (fun j => y ∈ f j) = v ∩ w := by
      ext j
      simp only [v, w, mem_filter, mem_inter]
      tauto
    rw [eqn]
    omega
  rw [count (f i) v] at low
  have both := low.trans cap
  simp only [sum_const, smul_eq_mul] at both
  have bound := card_le_card sub
  omega

/-- Normalized errors agree under an exchange with equal products.
The monic quadratic of the deleted pair has coefficients (1,-u,xy). -/
theorem level (x y u z w : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : x + y - u ≠ 0)
    (exchange : (x ^ 2 - u * x + x * y) * z / x = (y ^ 2 - u * y + x * y) * w / y) :
    z = w := by
  field_simp at exchange
  apply mul_left_cancel₀ hu
  linear_combination exchange

#print axioms triangle
#print axioms nonsingular
#print axioms partner
#print axioms glue
#print axioms level

end ProximityGap.ListSumTriangles
