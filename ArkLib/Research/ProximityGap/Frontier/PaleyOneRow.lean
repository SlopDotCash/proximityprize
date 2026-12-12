/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One internal row at one cardinality

A single exchange in a maximum-weight subset bounds all its exterior rows.
Remove entire maximizing subsets to bound the quadratic sum on any larger set.
-/

namespace ProximityGap.PaleyOneRow

open Finset

variable {α : Type*} (K : α → α → ℤ)

/-- Sum on a principal submatrix, including its diagonal. -/
def mass (S : Finset α) : ℤ := ∑ x ∈ S, ∑ y ∈ S, K x y

private theorem mass_le (hi : ∀ x y, K x y ≤ 1) (S : Finset α) :
    mass K S ≤ (S.card : ℤ) ^ 2 := by
  have h : mass K S ≤ ∑ _x ∈ S, ∑ _y ∈ S, (1 : ℤ) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => hi x y
  simpa [sq] using h

variable [DecidableEq α]

private theorem add_site (hs : ∀ x y, K x y = K y x) (S : Finset α) (x : α)
    (hx : x ∉ S) :
    mass K (insert x S) = mass K S + 2 * (∑ y ∈ S, K x y) + K x x := by
  have h : ∑ y ∈ S, K y x = ∑ y ∈ S, K x y := sum_congr rfl fun y _ => hs y x
  unfold mass
  simp only [sum_insert hx, sum_add_distrib, h]
  ring

/-- A low internal row of a maximizing block bounds every exterior row. -/
theorem exchange (hs : ∀ x y, K x y = K y x)
    (lo : ∀ x y, -1 ≤ K x y) (hi : ∀ x y, K x y ≤ 1)
    (T W : Finset α) (hw : W ⊆ T) (x : α) (hx : x ∈ W)
    (best : ∀ V ⊆ T, V.card = W.card → mass K V ≤ mass K W)
    (y : α) (hy : y ∈ T \ W) :
    (∑ z ∈ W, K y z) ≤ (∑ z ∈ W, K x z) + 2 := by
  obtain ⟨hyt, hyw⟩ := mem_sdiff.mp hy
  have hye : y ∉ W.erase x := fun h => hyw (mem_of_mem_erase h)
  have h := best (insert y (W.erase x)) (insert_subset hyt ((erase_subset x W).trans hw))
    (by rw [card_insert_of_notMem hye, card_erase_add_one hx])
  have h₁ := add_site K hs (W.erase x) x (notMem_erase _ _)
  rw [insert_erase hx] at h₁
  rw [add_site K hs _ _ hye] at h
  linarith only [h, h₁, add_sum_erase W (fun z => K y z) hx,
    add_sum_erase W (fun z => K x z) hx, lo x x, lo y y, hi y x]

private theorem blocks (hs : ∀ x y, K x y = K y x) (W V : Finset α)
    (hd : Disjoint W V) :
    mass K (W ∪ V) = mass K W + mass K V + 2 * (∑ y ∈ V, ∑ x ∈ W, K y x) := by
  have h : (∑ x ∈ W, ∑ y ∈ V, K x y) = ∑ y ∈ V, ∑ x ∈ W, K y x := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hs x y
  unfold mass
  simp only [sum_union hd, sum_add_distrib, h]
  ring

omit [DecidableEq α] in
/-- The hypothesis is a one-sided row bound for each n-subset of the domain.
Apply again to the negative kernel for an absolute bound. -/
theorem one_row (hs : ∀ x y, K x y = K y x)
    (lo : ∀ x y, -1 ≤ K x y) (hi : ∀ x y, K x y ≤ 1)
    (U : Finset α) (n : ℕ) (hn : 0 < n) (L : ℤ) (hL : 0 ≤ L)
    (test : ∀ W ⊆ U, W.card = n → ∃ x ∈ W, (∑ y ∈ W, K x y) ≤ L)
    (T : Finset α) (hT : T ⊆ U) :
    (n : ℤ) * mass K T ≤ (L + 2) * (T.card : ℤ) ^ 2 + (n : ℤ) ^ 2 * T.card := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have hn' : 0 ≤ (n : ℤ) := by omega
    have hp : 0 ≤ L + 2 := by omega
    by_cases ht : n ≤ T.card
    · obtain ⟨W, hw, best⟩ := (T.powersetCard n).exists_max_image (mass K)
        (powersetCard_nonempty.mpr ht)
      obtain ⟨hwt, hwn⟩ := mem_powersetCard.mp hw
      obtain ⟨x, hx, hrow⟩ := test W (hwt.trans hT) hwn
      have hout : (∑ y ∈ T \ W, ∑ z ∈ W, K y z) ≤ ((T \ W).card : ℤ) * (L + 2) := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_le_sum
        intro y hy
        have hb (V : Finset α) (hv : V ⊆ T) (hc : V.card = W.card) :
            mass K V ≤ mass K W := best V (mem_powersetCard.mpr ⟨hv, hc.trans hwn⟩)
        exact (exchange K hs lo hi T W hwt x hx hb y hy).trans (by omega)
      have hind := ih (T \ W) (sdiff_ssubset hwt ⟨x, hx⟩) (sdiff_subset.trans hT)
      have he := blocks K hs W (T \ W) disjoint_sdiff
      have hc := card_union_of_disjoint (show Disjoint W (T \ W) from disjoint_sdiff)
      rw [union_sdiff_of_subset hwt] at he hc
      rw [hwn] at hc
      have hc' : (T.card : ℤ) = n + ((T \ W).card : ℤ) := by omega
      have hb := mass_le K hi W
      rw [hwn] at hb
      rw [he, hc']
      linarith only [hind, mul_le_mul_of_nonneg_left hb hn',
        mul_le_mul_of_nonneg_left hout hn', mul_nonneg hp (sq_nonneg (n : ℤ))]
    · have he : 0 ≤ (n : ℤ) - T.card := by omega
      have hc : 0 ≤ (T.card : ℤ) := by omega
      linarith only [mul_le_mul_of_nonneg_left (mass_le K hi T) hn',
        mul_nonneg hp (sq_nonneg (T.card : ℤ)), mul_nonneg (mul_nonneg hn' hc) he]


section Charts

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Send x and y through opposite translations with a common dilation. -/
def chart (x y : F) (e : F × F) : F × F :=
  (e.1 * x + e.2, e.1 * y - e.2)

/-- Each nonzero input sum has one chart for each prescribed pair of images. -/
theorem chart_count (U : Finset F) (x y : F) (hxy : x + y ≠ 0) :
    (univ.filter (fun e => chart x y e ∈ U ×ˢ U)).card = U.card ^ 2 := by
  let inv (z : F × F) : F × F :=
    ((z.1 + z.2) / (x + y), z.1 - (z.1 + z.2) / (x + y) * x)
  have hl (e : F × F) : inv (chart x y e) = e := by
    apply Prod.ext <;> simp only [inv, chart] <;> field_simp <;> ring
  have hr (z : F × F) : chart x y (inv z) = z := by
    apply Prod.ext <;> simp only [inv, chart] <;> field_simp <;> ring
  rw [sq, ← card_product]
  apply card_nbij' (chart x y) inv
  · exact fun _ he => (mem_filter.mp he).2
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, by rw [hr]; exact hz⟩
  · exact fun e _ => hl e
  · exact fun z _ => hr z

/-- Averaging restricted chart sums with the dilation sign reproduces the
original entry, including when the two inputs are opposites. -/
theorem chart_entry (U : Finset F) (hu : ∀ u ∈ U, ∀ v ∈ U, u + v ≠ 0) (x y : F) :
    (∑ e : F × F, if chart x y e ∈ U ×ˢ U then
      quadraticChar F e.1 * quadraticChar F ((chart x y e).1 + (chart x y e).2)
      else 0) = (U.card : ℤ) ^ 2 * quadraticChar F (x + y) := by
  have hs (e : F × F) : (chart x y e).1 + (chart x y e).2 = e.1 * (x + y) := by
    simp only [chart]
    ring
  rw [← sum_filter]
  by_cases hxy : x + y = 0
  · simp [hs, hxy]
  calc
    _ = ∑ _e ∈ univ.filter (fun e => chart x y e ∈ U ×ˢ U),
        quadraticChar F (x + y) := by
          apply sum_congr rfl
          intro e he
          obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp he).2
          have hn := hu _ ha _ hb
          rw [hs] at hn
          have hne : e.1 ≠ 0 := left_ne_zero_of_mul hn
          rw [hs, map_mul, ← mul_assoc, ← sq, quadraticChar_sq_one hne, one_mul]
    _ = _ := by rw [sum_const, nsmul_eq_mul, chart_count U x y hxy, Nat.cast_pow]

#print axioms chart_entry

end Charts

#print axioms exchange
#print axioms one_row

end ProximityGap.PaleyOneRow
