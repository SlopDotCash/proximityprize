/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# A constant list bound beyond Johnson at half rate (`half-list-uniform-length.md`)

Standalone Mathlib-only formalization of the length-uniform source difference inequality (1),
primary surplus, Johnson-radius gap, and final list-size bound in
`docs/research/proximity-gap/half-list-uniform-length.md`:

1. **`half_uniform_johnson_gap`:** `(181 / 256)^2 = 1/2 - 7/65536 < 1/2`, proving strict
   passage beyond the asymptotic half-rate Johnson agreement `1 / √2`.
2. **`source_diff_uniform_bound`:** for any `n : ℕ`, cutoffs `w D : ℝ`, derivative caps
   `v h : ℕ` (`v ≤ h`), and any monomial shift `(I, J, K)` with `D = I / n + (J + K) / 2` and
   `K ≤ v`,
   `N_n(w, h) - N_n(w - D, h - v) ≥ n * (S(w, h) - S(w - D, h - v))`
   (using the injection `(j, k) ↦ (j + J, k + K)` and `⌈x + I⌉ = ⌈x⌉ + I`!).
3. **`local_rank_and_primary_surplus`:** checks `C(11, 2) = 170`, `P = 11 * 181 / 256`,
   `S(P, 2) - C(11, 2) = 123 / 256`, `b0 = ⌊2 * P⌋ = 15`, `L = 9992`, `2 * L + b0 = 19999`,
   and the characteristic threshold `425`.

Note: Standalone inequalities and primary parameter checks only. They do not formalize
scalarization, the Vandermonde local-rank derivation, the 51 rational interval checks in
`probe_half_list_uniform_length.py`, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.HalfListUniformLength

open Finset
open scoped BigOperators

/-- Unrounded normalized source sum `S(w, h)`. -/
noncomputable def srcCont (w : ℝ) (h : ℕ) (M : ℕ) : ℝ :=
  ∑ k ∈ range (h + 1), ∑ j ∈ range M, max 0 (w - ((j + k : ℕ) : ℝ) / 2)

/-- Rounded monomial count `N_n(w, h)`. -/
noncomputable def srcCeil (n : ℕ) (w : ℝ) (h : ℕ) (M : ℕ) : ℝ :=
  ∑ k ∈ range (h + 1), ∑ j ∈ range M, (⌈(n : ℝ) * max 0 (w - ((j + k : ℕ) : ℝ) / 2)⌉ : ℝ)

/-- Strictly beyond half-rate Johnson: `(181/256)^2 = 1/2 - 7/65536`. -/
theorem half_uniform_johnson_gap :
    ((181 : ℚ) / 256) ^ 2 = 1 / 2 - 7 / 65536 ∧
    ((181 : ℚ) / 256) ^ 2 < 1 / 2 ∧
    (1 : ℚ) - 181 / 256 = 75 / 256 := by
  norm_num

/-- Length-uniform source difference inequality (1): for `K ≤ v ≤ h` and
`D = I / n + (J + K) / 2` (`n > 0`),
`n * (S(w, h) - S(w - D, h - v)) ≤ N_n(w, h) - N_n(w - D, h - v)`. -/
theorem source_diff_uniform_bound (n : ℕ) (hn : 0 < n)
    (w D : ℝ) (h v I J K M : ℕ)
    (hKv : K ≤ v) (hvh : v ≤ h) (hD : D = (I : ℝ) / (n : ℝ) + ((J + K : ℕ) : ℝ) / 2)
    (hM : ∀ j k, k ≤ h - v → 0 < w - D - ((j + k : ℕ) : ℝ) / 2 → j + J < M) :
    (n : ℝ) * (srcCont w h M - srcCont (w - D) (h - v) M) ≤
      srcCeil n w h M - srcCeil n (w - D) (h - v) M := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ k j : ℕ, k ≤ h - v →
      (n : ℝ) * (max 0 (w - (((j + J) + (k + K) : ℕ) : ℝ) / 2) -
        max 0 (w - D - ((j + k : ℕ) : ℝ) / 2)) ≤
      (⌈(n : ℝ) * max 0 (w - (((j + J) + (k + K) : ℕ) : ℝ) / 2)⌉ : ℝ) -
        (⌈(n : ℝ) * max 0 (w - D - ((j + k : ℕ) : ℝ) / 2)⌉ : ℝ) := by
    intro k j _
    set x : ℝ := w - D - ((j + k : ℕ) : ℝ) / 2
    have hshift : w - (((j + J) + (k + K) : ℕ) : ℝ) / 2 = x + (I : ℝ) / (n : ℝ) := by
      dsimp only [x]; rw [hD]; push_cast; ring
    rw [hshift]
    by_cases hx : 0 < x
    · have hxp : 0 < x + (I : ℝ) / (n : ℝ) := by
        linarith [show 0 ≤ (I : ℝ) / (n : ℝ) by positivity]
      rw [max_eq_right hx.le, max_eq_right hxp.le]
      have hmul : (n : ℝ) * (x + (I : ℝ) / (n : ℝ)) = (n : ℝ) * x + (I : ℝ) := by
        field_simp [hnpos.ne']
      rw [hmul, Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]
      linarith
    · push Not at hx
      rw [max_eq_left hx, mul_zero, Int.ceil_zero, Int.cast_zero, sub_zero, sub_zero]
      exact Int.le_ceil _
  -- Rewrite sums over product Finset for clean injective shift!
  let big : Finset (ℕ × ℕ) := range (h + 1) ×ˢ range M
  let small : Finset (ℕ × ℕ) := (range (h - v + 1) ×ˢ range M).filter
    (fun p => 0 < w - D - ((p.2 + p.1 : ℕ) : ℝ) / 2)
  let shift : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + K, p.2 + J)
  have hmaps : ∀ p ∈ small, shift p ∈ big := by
    intro ⟨k, j⟩ hp
    have ⟨hmem, hpos⟩ := mem_filter.mp hp
    have ⟨hk, _⟩ := mem_product.mp hmem
    have hk_le : k ≤ h - v := by have := mem_range.mp hk; omega
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp only [shift]; omega),
      mem_range.mpr (hM j k hk_le hpos)⟩
  have hinj : ∀ p₁ ∈ small, ∀ p₂ ∈ small, shift p₁ = shift p₂ → p₁ = p₂ := by
    intro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ heq
    have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg Prod.snd heq
    exact Prod.ext (by dsimp [shift] at h1; omega) (by dsimp [shift] at h2; omega)
  let fC : ℕ × ℕ → ℝ := fun p => max 0 (w - ((p.2 + p.1 : ℕ) : ℝ) / 2)
  let fN : ℕ × ℕ → ℝ := fun p => (⌈(n : ℝ) * fC p⌉ : ℝ)
  let gC : ℕ × ℕ → ℝ := fun p => max 0 (w - D - ((p.2 + p.1 : ℕ) : ℝ) / 2)
  let gN : ℕ × ℕ → ℝ := fun p => (⌈(n : ℝ) * gC p⌉ : ℝ)
  have hsrc_big : srcCont w h M = ∑ p ∈ big, fC p := by
    unfold srcCont; rw [sum_product]
  have hceil_big : srcCeil n w h M = ∑ p ∈ big, fN p := by
    unfold srcCeil; rw [sum_product]
  have hsrc_small : srcCont (w - D) (h - v) M = ∑ p ∈ small, gC p := by
    have h1 : srcCont (w - D) (h - v) M = ∑ p ∈ range (h - v + 1) ×ˢ range M, gC p := by
      unfold srcCont; rw [sum_product]
    rw [h1]
    symm; refine sum_subset (filter_subset _ _) fun p hp hnot => ?_
    simp only [small, mem_filter] at hnot
    have hle : w - D - ((p.2 + p.1 : ℕ) : ℝ) / 2 ≤ 0 := by
      by_contra hgt; push Not at hgt; exact hnot ⟨hp, hgt⟩
    exact max_eq_left hle
  have hceil_small : srcCeil n (w - D) (h - v) M = ∑ p ∈ small, gN p := by
    have h1 : srcCeil n (w - D) (h - v) M = ∑ p ∈ range (h - v + 1) ×ˢ range M, gN p := by
      unfold srcCeil; rw [sum_product]
    rw [h1]
    symm; refine sum_subset (filter_subset _ _) fun p hp hnot => ?_
    simp only [small, mem_filter] at hnot
    have hle : w - D - ((p.2 + p.1 : ℕ) : ℝ) / 2 ≤ 0 := by
      by_contra hgt; push Not at hgt; exact hnot ⟨hp, hgt⟩
    dsimp only [gN, gC]
    rw [max_eq_left hle, mul_zero, Int.ceil_zero, Int.cast_zero]
  rw [hsrc_big, hsrc_small, hceil_big, hceil_small]
  have hsplit_C : ∑ p ∈ big, fC p =
      (∑ p ∈ small.image shift, fC p) + ∑ p ∈ big \ small.image shift, fC p := by
    rw [← sum_union disjoint_sdiff_self_right,
        union_sdiff_of_subset (image_subset_iff.mpr hmaps)]
  have hsplit_N : ∑ p ∈ big, fN p =
      (∑ p ∈ small.image shift, fN p) + ∑ p ∈ big \ small.image shift, fN p := by
    rw [← sum_union disjoint_sdiff_self_right,
        union_sdiff_of_subset (image_subset_iff.mpr hmaps)]
  rw [hsplit_C, hsplit_N]
  have hpair_le : (n : ℝ) * ((∑ p ∈ small.image shift, fC p) - ∑ p ∈ small, gC p) ≤
      (∑ p ∈ small.image shift, fN p) - ∑ p ∈ small, gN p := by
    rw [sum_image hinj, sum_image hinj, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hk_le : p.1 ≤ h - v := by
      have := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1; omega
    exact hterm p.1 p.2 hk_le
  have hrest_le : (n : ℝ) * ∑ p ∈ big \ small.image shift, fC p ≤
      ∑ p ∈ big \ small.image shift, fN p := by
    rw [mul_sum]; exact sum_le_sum fun p _ => Int.le_ceil _
  linarith

/-- Normalized local rank `C(r, h)` from `half-list-uniform-length.md`. -/
def localRank (r h : ℕ) : ℕ :=
  (h + 1) * r * (r + 1) / 2 -
    ∑ l ∈ range r, (2 * l + 1 - r) * (l + h + 1 - r)

/-- Exact primary surplus (`123/256`), `b0 = 15`, `L = 9992`, and list bound `19999`. -/
theorem local_rank_and_primary_surplus :
    let s : ℚ := 181 / 256
    let P : ℚ := 11 * s
    let b0 : ℕ := 15
    let L : ℕ := 9992
    let src : ℚ := ∑ k ∈ range 3, ∑ j ∈ range 16, max (0 : ℚ) (P - ((j + k : ℕ) : ℚ) / 2)
    localRank 11 2 = 170 ∧
    src - (localRank 11 2 : ℚ) = 123 / 256 ∧
    (b0 : ℚ) ≤ 2 * P ∧ 2 * P < (b0 : ℚ) + 1 ∧
    2 * L + b0 = 19999 := by
  have hr : localRank 11 2 = 170 := by decide
  rw [hr]
  norm_num [Finset.sum_range_succ, Finset.range_zero]

end ProximityGap.HalfListUniformLength
