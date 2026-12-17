/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-! # Nested squarefree layers in the Newton comparison

Layer i contains every group of multiplicity strictly greater than i,
starting at zero. This preserves additive weights and contact orders.
Each pair of roots contributes to as many discriminants as the smaller
multiplicity. The final grid bound takes the discriminant estimates as
inputs and uses a single coefficient per layer across all sites. -/

set_option autoImplicit false
namespace ProximityGap.McaNestedDiscriminants

open Finset
variable {ι Y : Type*} (s : Finset ι) (m : ι → ℕ) {h : ℕ}

/-- The factors retained in the (i+1)st squarefree layer. -/
def layer (i : ℕ) := s.filter fun a => i < m a

theorem layer_antitone : Antitone (layer s m) := by
  intro i j hij a ha
  obtain ⟨ha, hj⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, hij.trans_lt hj⟩

/-- Layers are separately squarefree, even though successive layers
can contain the same factors. -/
theorem squarefree_layer {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    [DecompositionMonoid R] (P : ι → R)
    (coprime : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → IsRelPrime (P a) (P b))
    (sq : ∀ a ∈ s, Squarefree (P a)) (i : ℕ) :
    Squarefree (∏ a ∈ layer s m i, P a) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb
    exact coprime a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  · intro a ha
    exact sq a (mem_filter.mp ha).1

private theorem transpose (hm : ∀ a ∈ s, m a ≤ h) (i : ℕ) (a : ι) :
    i ∈ range h ∧ a ∈ layer s m i ↔ i ∈ range (m a) ∧ a ∈ s := by
  simp only [layer, mem_filter, mem_range]
  exact ⟨fun z => ⟨z.2.2, z.2.1⟩, fun z => ⟨z.1.trans_le (hm a z.2), z.2, z.1⟩⟩

/-- The product of the layers reconstructs every original multiplicity. -/
theorem prod_layers {R : Type*} [CommMonoid R] (hm : ∀ a ∈ s, m a ≤ h) (P : ι → R) :
    (∏ i ∈ range h, ∏ a ∈ layer s m i, P a) = ∏ a ∈ s, P a ^ m a := by
  rw [prod_comm' (transpose s m hm)]
  simp

/-- Apply to degree, weighted degree, or contact at any particular site. -/
theorem sum_layers {R : Type*} [AddCommMonoid R] (hm : ∀ a ∈ s, m a ≤ h) (f : ι → R) :
    (∑ i ∈ range h, ∑ a ∈ layer s m i, f a) = ∑ a ∈ s, m a • f a := by
  rw [sum_comm' (transpose s m hm)]
  simp

/-- A cross term appears once per shared layer. For clipped valuations
take f to be their minimum off the diagonal and zero on the diagonal. -/
theorem sum_layer_pairs {R : Type*} [AddCommMonoid R]
    (hm : ∀ a ∈ s, m a ≤ h) (f : ι → ι → R) :
    (∑ i ∈ range h, ∑ a ∈ layer s m i, ∑ b ∈ layer s m i, f a b) =
      ∑ a ∈ s, ∑ b ∈ s, min (m a) (m b) • f a b := by
  let mult := fun p : ι × ι => min (m p.1) (m p.2)
  have bound : ∀ p ∈ s ×ˢ s, mult p ≤ h := fun p hp =>
    (min_le_left _ _).trans (hm p.1 (mem_product.mp hp).1)
  have pair (i : ℕ) : layer (s ×ˢ s) mult i = layer s m i ×ˢ layer s m i := by
    ext p
    simp only [layer, mult, mem_filter, mem_product, lt_min_iff]
    exact and_and_and_comm
  have eq := sum_layers _ _ bound (fun p => f p.1 p.2)
  simp only [pair, sum_product, mult] at eq
  exact eq

/-- Credit at one site for a layer of ordinate degree v. The correction
is rounded down even when it is negative. -/
def credit (D : ℚ) (v : ℕ) (α L : ℚ) : ℚ :=
  v * D + (⌊α * (L - v * ((v : ℚ) - 1) / 2)⌋ : ℤ)

/-- Discriminant degree pays for the whole-grid credit of a single layer.
The local lower terms L may include cross pairs between different groups. -/
theorem credit_sum (sites : Finset Y) (D Δ α : ℚ) (v : ℕ) (L : Y → ℚ)
    (hD : 2 * D ≤ (sites.card : ℚ)) (hΔ : v * D ≤ Δ)
    (hα : 0 ≤ α) (hcal : 2 * α * (v - 1 : ℚ) ≤ sites.card)
    (hdisc : ∑ y ∈ sites, L y ≤ (v - 1 : ℚ) * (2 * Δ - v * D)) :
    ∑ y ∈ sites, credit D v α (L y) ≤ sites.card * Δ := by
  have hv : 0 ≤ (v : ℚ) * (v - 1 : ℚ) := by
    cases v with
    | zero => simp
    | succ v =>
      rw [Nat.cast_succ, add_sub_cancel_right]
      exact mul_nonneg (Nat.cast_nonneg _ |>.trans (le_add_of_nonneg_right zero_le_one))
        (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum (s := sites) (fun y _ =>
    add_le_add_right (Int.floor_le (α * (L y - v * (v - 1 : ℚ) / 2))) (v * D))) ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_sub_distrib]
  linarith only [mul_le_mul_of_nonneg_left hdisc hα,
    mul_le_mul_of_nonneg_right hcal (sub_nonneg.mpr hΔ),
    mul_le_mul_of_nonneg_left hD (mul_nonneg hα hv)]

/-- At degree ten the coefficient D/9 is admissible, including at half rate. -/
theorem credit_ten (sites : Finset Y) (D Δ : ℚ) (L : Y → ℚ)
    (hd : 0 ≤ D) (hD : 2 * D ≤ (sites.card : ℚ)) (hΔ : 10 * D ≤ Δ)
    (hdisc : ∑ y ∈ sites, L y ≤ 9 * (2 * Δ - 10 * D)) :
    ∑ y ∈ sites, credit D 10 (D / 9) (L y) ≤ sites.card * Δ := by
  apply credit_sum sites D Δ _ _ L hD
  · norm_num
    exact hΔ
  · exact div_nonneg hd (by norm_num)
  · norm_num
    linarith
  · norm_num
    exact hdisc

/-- The degree used for the discriminant of a nested layer. -/
def layerDegree (v : ι → ℕ) (i : ℕ) : ℕ := ∑ a ∈ layer s m i, v a

section
variable (sites : Finset Y) (hm : ∀ a ∈ s, m a ≤ h)
    (D : ℚ) (v : ι → ℕ) (Δ : ι → ℚ) (α : ℕ → ℚ) (L : ℕ → Y → ℚ)
    (hD : 2 * D ≤ (sites.card : ℚ)) (hΔ : ∀ a ∈ s, (v a : ℚ) * D ≤ Δ a)
    (hα : ∀ i ∈ range h, 0 ≤ α i)
    (hcal : ∀ i ∈ range h, 2 * α i * ((layerDegree s m v i : ℚ) - 1) ≤ sites.card)
    (hdisc : ∀ i ∈ range h, ∑ y ∈ sites, L i y ≤ ((layerDegree s m v i : ℚ) - 1) *
      (2 * (∑ a ∈ layer s m i, Δ a) - layerDegree s m v i * D))

include hm hD hΔ hα hcal hdisc

/-- The combined credit uses the original multiplicity-weighted budget.
The choice of α depends on the layer, and is held fixed over the sites. -/
theorem nested_credit :
    (∑ y ∈ sites, ∑ i ∈ range h, credit D (layerDegree s m v i) (α i) (L i y)) ≤
      sites.card * ∑ a ∈ s, (m a : ℚ) * Δ a := by
  have hw := sum_layers s m hm Δ
  simp only [nsmul_eq_mul] at hw
  rw [sum_comm, ← hw, mul_sum]
  refine sum_le_sum fun i hi =>
    credit_sum sites D _ _ _ (L i) hD ?_ (hα i hi) (hcal i hi) (hdisc i hi)
  rw [layerDegree, Nat.cast_sum, sum_mul]
  exact sum_le_sum fun a ha => hΔ a (mem_filter.mp ha).1

/-- Add the j positive-jet letters and the X-content. The remaining
budget excludes the separately tracked locator Q. -/
theorem site_credit
    (j : ℕ) (c : Y → ℚ) (δ Q : ℚ)
    (hδ : j * D + (∑ y ∈ sites, c y) + (∑ a ∈ s, (m a : ℚ) * Δ a) + Q ≤ δ) :
    (∑ y ∈ sites, (j * D + (sites.card : ℚ) * c y +
      ∑ i ∈ range h, credit D (layerDegree s m v i) (α i) (L i y))) ≤
        sites.card * (δ - Q) := by
  have hn := nested_credit s m sites hm D v Δ α L hD hΔ hα hcal hdisc
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  linarith only [hn, mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℚ) sites.card)]

end

#print axioms squarefree_layer
#print axioms prod_layers
#print axioms sum_layers
#print axioms sum_layer_pairs
#print axioms credit_ten
#print axioms nested_credit
#print axioms site_credit

end ProximityGap.McaNestedDiscriminants
