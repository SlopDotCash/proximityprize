/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # All-direction prices for sixteen-site cubic MCA

The projective fresh-site packing works over every field, including small
characteristic. The bounded population certificate is the new packing
estimate for a collinear triple of rich heads and a transverse fourth.
The final implications assemble the integer charges; extraction of the
head configurations and the complete threshold statement remain written
in `sixteen-cubic-all-directions.md`.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.SixteenCubicDirectionPrices
open Finset

section FieldPacking
variable {F I J : Type*} [Field F] [DecidableEq I]

/-- Two transverse projective challenges cannot use the same discrepant site. -/
theorem exclusive (r s a b c d : F) (hne : (r, s) ≠ (0, 0))
    (transverse : a * d - b * c ≠ 0) (h₁ : a * r + b * s = 0) (h₂ : c * r + d * s = 0) : False := by
  have hr : (a * d - b * c) * r = 0 := by linear_combination d * h₁ - b * h₂
  have hs : (a * d - b * c) * s = 0 := by linear_combination a * h₂ - c * h₁
  exact hne (Prod.ext ((mul_eq_zero.mp hr).resolve_left transverse)
    ((mul_eq_zero.mp hs).resolve_left transverse))

/-- Actual homogeneous residual equations force disjoint fresh supports.
This counts all directions concurrently, including the infinite challenge. -/
theorem head_capacity (domain core : Finset I) (subset : core ⊆ domain)
    (labels : Finset J) (S : J → Finset I) (r s : I → F) (α β : J → F)
    (distinct : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → α i * β j - β i * α j ≠ 0)
    (inside : ∀ i ∈ labels, S i ⊆ domain \ core)
    (nonzero : ∀ x ∈ domain \ core, (r x, s x) ≠ (0, 0))
    (fold : ∀ i ∈ labels, ∀ x ∈ S i, α i * r x + β i * s x = 0)
    (t : ℕ) (size : ∀ i ∈ labels, t ≤ (S i).card) :
    labels.card * t ≤ domain.card - core.card := by
  classical
  have dis : Set.PairwiseDisjoint (labels : Set J) S := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact exclusive _ _ _ _ _ _ (nonzero x (inside i hi hx))
      (distinct i hi j hj hij) (fold i hi x hx) (fold j hj x hy)
  have sub : labels.biUnion S ⊆ domain \ core := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact inside i hi hx
  have upper := card_le_card sub
  rw [card_biUnion dis, card_sdiff_of_subset subset] at upper
  have lower := sum_le_sum size
  simp only [sum_const, smul_eq_mul] at lower
  exact lower.trans upper
end FieldPacking

/-- Four-subset charges cannot be reused by supports meeting in at most
three sites. This is the weighted packing step behind the fifty-label cap. -/
theorem weighted_support_packing {I : Type*} [DecidableEq I]
    (domain : Finset I) (family : Finset (Finset I)) (w : Finset I → ℕ)
    (inside : ∀ S ∈ family, S ⊆ domain)
    (intersection : ∀ S ∈ family, ∀ T ∈ family, S ≠ T → (S ∩ T).card ≤ 3)
    (density : ∀ S ∈ family, 10 * (S.card - 4) ≤ ∑ K ∈ S.powersetCard 4, w K)
    (budget : ∑ K ∈ domain.powersetCard 4, w K ≤ 504) :
    ∑ S ∈ family, (S.card - 4) ≤ 50 := by
  classical
  have dis : Set.PairwiseDisjoint (family : Set (Finset I))
      (fun S => S.powersetCard 4) := by
    intro S hS T hT hST
    apply Finset.disjoint_left.mpr
    intro K hKS hKT
    obtain ⟨subS, cardK⟩ := mem_powersetCard.mp hKS
    obtain ⟨subT, _⟩ := mem_powersetCard.mp hKT
    have sub : K ⊆ S ∩ T := fun x hx => mem_inter.mpr ⟨subS hx, subT hx⟩
    have := card_le_card sub
    have := intersection S hS T hT hST
    omega
  have sub : family.biUnion (fun S => S.powersetCard 4) ⊆ domain.powersetCard 4 := by
    intro K hK
    obtain ⟨S,hS,hK⟩ := mem_biUnion.mp hK
    obtain ⟨hKS,hcard⟩ := mem_powersetCard.mp hK
    exact mem_powersetCard.mpr ⟨hKS.trans (inside S hS),hcard⟩
  have upper := Finset.sum_le_sum_of_subset sub (f := w)
  rw [sum_biUnion dis] at upper
  have lower := Finset.sum_le_sum density
  rw [← Finset.mul_sum] at lower
  have := lower.trans (upper.trans budget)
  omega

/-- The integer charge of four-subsets in a support with edge
populations a,b,c and private-site indicators p,q,r. -/
def stencil (a b c p q r : ℕ) : ℕ :=
  5 * (a + b + c) * p * q * r + 4 * (b * c * p * q + a * c * p * r + a * b * q * r) +
  2 * (a.choose 2 * (b + c) * r + b.choose 2 * (a + c) * q + c.choose 2 * (a + b) * p) +
  3 * a * b * c * (p + q + r)

/-- Every possible five- or six-hit outsider pays for its possible labels.
The finite proof uses the kernel, not an external computation oracle. -/
theorem stencil_lower (a b c p q r : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1)
    (hA : a + b + p ≤ 3) (hB : a + c + q ≤ 3) (hC : b + c + r ≤ 3)
    (size : a + b + c + p + q + r = 5 ∨ a + b + c + p + q + r = 6) :
    10 * (a + b + c + p + q + r - 4) ≤ stencil a b c p q r := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    interval_cases p <;> interval_cases q <;> interval_cases r <;>
    norm_num [stencil, Nat.choose] at *

/-- The four positive price orbits together have capacity 504. -/
theorem stencil_total : 5 * 9 + 4 * 27 + 2 * 54 + 3 * 81 = (504 : ℕ) := by norm_num

/-- Fifty outsider-label units, twelve old-head labels, nine fourth-head
labels and one common projective direction give the characteristic-free cap. -/
theorem collinear_triple_quartet {outside labels : ℕ}
    (charge : 10 * outside ≤ 504) (cover : labels ≤ outside + 12 + 9 + 1) : labels ≤ 72 := by
  omega

/-- All-triples-noncollinear saturated quartets put all outsiders on the
head interpolated at the four private sites. -/
theorem transverse_quartet {labels : ℕ} (cover : labels ≤ 4 * 9 + 9) : labels ≤ 45 := by
  omega

/-- Thirteen zero sites: affine-line incidences count five-hit sections,
while four-subset packing counts the six-hit scalar cubics. -/
theorem constant_triple_thirteen {five six labels : ℕ}
    (pairs : 6 * five ≤ 78) (foursets : 15 * six ≤ 610)
    (cover : labels ≤ five + six + 9 + 1) : labels ≤ 63 := by omega

/-- Fourteen zero sites leave only six-hit non-head cubics. -/
theorem constant_triple_fourteen {six labels : ℕ}
    (foursets : 15 * six ≤ 896) (cover : labels ≤ six + 6 + 1) : labels ≤ 66 := by omega

/-- The remaining constant-direction case: Cauchy bounds the number of
seven-cores on their union, hence the number of fresh projective labels. -/
theorem constant_direction {u h q : ℕ} (hu : 13 ≤ u) (hu' : u ≤ 16)
    (johnson : (49 - 3 * u) * h ≤ 4 * u) (fresh : q ≤ (16 - u) * h + 1) : q ≤ 17 := by
  interval_cases u <;> norm_num at * <;> omega

/-- Integral version of the four-anchor prices 64/3 and 140/9. -/
theorem all_direction_bound {m q : ℕ} (price : 192 * m ≤ 16380 + 52 * q)
    (exceptional : q ≤ 27) : m ≤ 92 := by omega

/-- The head-free and one-, two-, three-seven-head refinements. -/
theorem small_head_bounds {m q h : ℕ} (price : 192 * m ≤ 16380 + 52 * q)
    (exceptional : q ≤ 9 * h) :
    (h = 0 → m ≤ 85) ∧ (h = 1 → m ≤ 87) ∧ (h = 2 → m ≤ 90) ∧ (h = 3 → m ≤ 92) := by omega

/-- Nine-error assembly from the existing twenty-one-head list theorem.
The list theorem and geometric reduction are not hidden in this statement. -/
theorem nine_error_bound {m q h : ℕ} (price : 16 * m ≤ 3640 + 3 * q)
    (exceptional : q ≤ 10 * h) (heads : h ≤ 21) : m ≤ 266 := by omega

/-- The adjacent product-fiber witness is strictly over budget throughout
this interval; eight-error safety follows as well. -/
theorem threshold_window {b : ℕ} (lo : 266 ≤ b) (hi : b ≤ 503) :
    92 ≤ b ∧ 266 ≤ b ∧ b < 504 := by omega

#print axioms exclusive
#print axioms head_capacity
#print axioms weighted_support_packing
#print axioms stencil_lower
#print axioms stencil_total
#print axioms collinear_triple_quartet
#print axioms transverse_quartet
#print axioms constant_triple_thirteen
#print axioms constant_triple_fourteen
#print axioms constant_direction
#print axioms all_direction_bound
#print axioms small_head_bounds
#print axioms nine_error_bound
#print axioms threshold_window
end ProximityGap.SixteenCubicDirectionPrices
