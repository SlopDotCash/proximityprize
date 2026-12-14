/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Packing witnesses indexed by pairs of poles

For a dense family W of sets of edges, count the common edges of each
ordered pair of distinct indices. Label each such edge separately for
each pair. Small label images and a total collision budget bound the
size of the family. The intended application uses cross-ratio labels.
The estimates on the images and their collisions are separate inputs.
-/

set_option autoImplicit false

namespace ProximityGap.PaleyPolePacking
open Finset

variable {I E Λ : Type*} [DecidableEq I] [DecidableEq E] [DecidableEq Λ]

/-- Sum of the squared label multiplicities on a finite set. -/
def collisions (V : Finset E) (r : E → Λ) : ℝ :=
  ∑ y ∈ V.image r, ((V.filter fun e => r e = y).card : ℝ) ^ 2

omit [DecidableEq E] in
theorem image_cost (V : Finset E) (r : E → Λ) :
    (V.card : ℝ)^2 ≤ (V.image r).card * collisions V r := by
  have h : (V.card : ℝ) =
      ∑ y ∈ V.image r, ((V.filter fun e => r e = y).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise (f := r)
      (fun _ he => mem_image_of_mem r he))
  unfold collisions
  rw [h]
  exact sq_sum_le_card_mul_sum_sq

variable (T : Finset I) (S : Finset E) (W : I → Finset E)

/-- Common edges, with index order retained. -/
def common (p : I × I) : Finset E := W p.1 ∩ W p.2

private theorem overlap_sum (hs : ∀ i ∈ T, W i ⊆ S) :
    (∑ i ∈ T, ((W i).card : ℝ)) ^ 2 ≤
      S.card * (∑ i ∈ T, ((W i).card : ℝ) +
        ∑ p ∈ T.offDiag, ((common W p).card : ℝ)) := by
  let w (i : I) (e : E) : ℝ := if e ∈ W i then 1 else 0
  have mass (i : I) (hi : i ∈ T) : ∑ e ∈ S, w i e = ((W i).card : ℝ) := by
    have h : S.filter (· ∈ W i) = W i := by
      ext e
      rw [mem_filter, and_iff_right_of_imp]
      exact fun he => hs i hi he
    unfold w
    rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]
  have joint (p : I × I) (hp : p ∈ T ×ˢ T) :
      ∑ e ∈ S, w p.1 e * w p.2 e = ((common W p).card : ℝ) := by
    have h : S.filter (· ∈ common W p) = common W p := by
      ext e
      rw [mem_filter, and_iff_right_of_imp]
      exact fun he => hs p.1 (mem_product.mp hp).1 (mem_inter.mp he).1
    have step (e : E) : w p.1 e * w p.2 e = if e ∈ common W p then 1 else 0 := by
      by_cases he : e ∈ W p.1 <;> simp [w, common, he]
    simp_rw [step]
    rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]
  have line : ∑ e ∈ S, ∑ i ∈ T, w i e = ∑ i ∈ T, ((W i).card : ℝ) := by
    rw [sum_comm]
    exact sum_congr rfl mass
  have oval : ∑ e ∈ S, (∑ i ∈ T, w i e)^2 =
      (∑ i ∈ T, ((W i).card : ℝ)) + ∑ p ∈ T.offDiag, ((common W p).card : ℝ) := by
    calc
      _ = ∑ p ∈ T ×ˢ T, ∑ e ∈ S, w p.1 e * w p.2 e := by
        rw [sum_comm (s := T ×ˢ T)]
        simp_rw [sq, sum_mul_sum, sum_product]
      _ = ∑ p ∈ T ×ˢ T, ((common W p).card : ℝ) := sum_congr rfl joint
      _ = _ := by
        rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag T), sum_diag]
        simp [common]
  rw [← oval, ← line]
  exact sq_sum_le_card_mul_sum_sq

/-- Either the diagonal alone matters or the collision budget controls
the number of indices. In the pole application the edge set has size N²,
the image budget is L, and the total collision budget is |T| times H. -/
theorem packing (r : I × I → E → Λ) {ρ L H : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hS : S.Nonempty) (hs : ∀ i ∈ T, W i ⊆ S)
    (density : ∀ i ∈ T, ρ * S.card ≤ (W i).card)
    (images : ∀ p ∈ T.offDiag, (((common W p).image (r p)).card : ℝ) ≤ L)
    (budget : ∑ p ∈ T.offDiag, collisions (common W p) (r p) ≤ T.card * H) :
    ρ^2 * T.card ≤ 2 ∨ ρ^4 * T.card * (S.card : ℝ)^2 ≤ 4 * L * H := by
  let m := (T.card : ℝ)
  let n := (S.card : ℝ)
  let B := ∑ p ∈ T.offDiag, ((common W p).card : ℝ)
  let D := ∑ i ∈ T, ((W i).card : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have dlo : m * (ρ*n) ≤ D := by
    simpa [m, D, n] using sum_le_sum density
  have dhi : D ≤ m*n := by
    have hu : ∀ i ∈ T, ((W i).card : ℝ) ≤ n := fun i hi =>
      Nat.cast_le.mpr (card_le_card (hs i hi))
    simpa [D, m] using sum_le_sum hu
  have lower : ρ^2*m^2*n ≤ m*n + B := by
    apply le_of_mul_le_mul_left _ hn
    calc
      _ = (m*(ρ*n))^2 := by ring
      _ ≤ D^2 := by simpa [sq] using mul_self_le_mul_self (by positivity) dlo
      _ ≤ n * (D+B) := overlap_sum T S W hs
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add dhi le_rfl) hn.le
  have upper : B^2 ≤ m^2 * (L * (m * H)) := by
    have hcard : (T.offDiag.card : ℝ) ≤ m^2 := by
      have sub : T.offDiag ⊆ T ×ˢ T :=
        fun _ hp => mem_product.mpr ⟨(mem_offDiag.mp hp).1, (mem_offDiag.mp hp).2.1⟩
      simpa [card_product, m, sq] using
        (Nat.cast_le (α := ℝ)).mpr (card_le_card sub)
    calc
      _ ≤ T.offDiag.card * ∑ p ∈ T.offDiag, ((common W p).card : ℝ)^2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ m^2 * ∑ p ∈ T.offDiag, ((common W p).card : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ m^2 * (L * ∑ p ∈ T.offDiag, collisions (common W p) (r p)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [mul_sum]
        exact sum_le_sum fun p hp => (image_cost _ (r p)).trans
          (mul_le_mul_of_nonneg_right (images p hp) (sum_nonneg fun _ _ => sq_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left budget hL) (sq_nonneg _)
  by_cases h : ρ^2*m ≤ 2
  · exact Or.inl h
  right
  have hmp : 0 < m := hm.lt_of_ne (by intro he; rw [← he, mul_zero] at h; exact h (by norm_num))
  have bound : ρ^2*m^2*n ≤ 2*B := by
    linarith only [lower, mul_le_mul_of_nonneg_right (le_of_not_ge h) (mul_pos hmp hn).le]
  have sqb := mul_self_le_mul_self (show 0 ≤ ρ^2*m^2*n by positivity) bound
  change ρ^4 * m * n^2 ≤ 4 * L * H
  apply le_of_mul_le_mul_left _ (pow_pos hmp 3)
  linarith only [sqb, upper]

#print axioms image_cost
#print axioms packing

end ProximityGap.PaleyPolePacking
