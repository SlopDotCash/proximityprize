/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# A mixed estimate for ordinary differences

The two sets need not share a common multiplier set. All estimates below
hold with real weights. Incidence bounds on the two final sums are external.
-/

namespace ProximityGap.PaleyCommonPowers

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def diff (b : G → ℝ) (z : G) := ∑ x, b x * b (x + z)

noncomputable def triple (b c : G → ℝ) (u v : G) :=
  ∑ x, b x * c (x - u) * c (x - v)

noncomputable def move (b c f : G → ℝ) (x w : G) :=
  ∑ u, f u * c (x - u) * b (w + (x - u))

theorem translated (b : G → ℝ) (x y : G) :
    ∑ w, b (w + x) * b (w + y) = diff b (y - x) := by
  refine Fintype.sum_equiv (Equiv.addRight x) _ _ fun w => ?_
  simp only [Equiv.coe_addRight, show w + x + (y - x) = w + y by abel]

omit [AddCommGroup G] in
private theorem reorder (g : G → G → G → G → ℝ) :
      ∑ i, ∑ j, ∑ k, ∑ l, g i j k l = ∑ k, ∑ l, ∑ i, ∑ j, g i j k l := by
    simpa [Fintype.sum_prod_type] using
      sum_comm (s := (univ : Finset (G × G))) (t := (univ : Finset (G × G)))
        (f := fun x y => g x.1 x.2 y.1 y.2)

theorem pairs (b c : G → ℝ) :
    ∑ u, ∑ v, triple b c u v ^ 2 = ∑ z, diff b z * diff c z ^ 2 := by
  have aux (x y : G) : ∑ u, c (x - u) * c (y - u) = diff c (y - x) := by
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun u => ?_
    simp only [Equiv.subLeft_apply, show x - u + (y - x) = y - u by abel]
  simp only [triple, sq, sum_mul_sum]
  rw [reorder]
  have expand (z : G) : diff b z * (diff c z * diff c z) =
      ∑ x, b x * b (x + z) * (diff c z * diff c z) := by
    unfold diff
    rw [sum_mul]
  simp_rw [expand]
  rw [sum_comm (f := fun z x => b x * b (x + z) * (diff c z * diff c z))]
  refine sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
  simp only [Equiv.subRight_apply, show x + (y - x) = y by abel]
  rw [← aux, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem columns (b c f : G → ℝ) :
    ∑ x, ∑ w, b x * f w * move b c f x w =
      ∑ y, c y * (∑ x, b x * f (x - y)) ^ 2 := by
  have aux (x w : G) : b x * f w * move b c f x w =
      ∑ y, c y * (b x * f (x - y) * (b (w + y) * f w)) := by
    unfold move
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun u => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    ring
  simp_rw [aux]
  have aux₂ (x y : G) :
      ∑ w, c y * (b x * f (x - y) * (b (w + y) * f w)) =
        c y * (b x * f (x - y) * ∑ w, b w * f (w - y)) := by
    rw [mul_sum, mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun w => ?_
    simp
  have h (x : G) : ∑ w, ∑ y, c y * (b x * f (x - y) * (b (w + y) * f w)) =
      ∑ y, c y * (b x * f (x - y) * ∑ w, b w * f (w - y)) := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => aux₂ x y
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [sq, sum_mul, mul_sum]

theorem rows (b c f : G → ℝ) :
    ∑ x, ∑ w, b x * (move b c f x w) ^ 2 =
      ∑ u, ∑ v, f u * f v * triple b c u v * diff b (u - v) := by
  simp only [move, sq, sum_mul_sum]
  simp only [mul_sum]
  rw [reorder]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold triple
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have h := translated b (x-u) (x-v)
  rw [show x-v-(x-u) = u-v by abel] at h
  rw [← h, mul_sum]
  exact sum_congr rfl fun w _ => by ring

theorem cauchy {ι : Type*} [Fintype ι] (w x y : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i * y i) ^ 2 ≤ (∑ i, w i * (x i) ^ 2) * ∑ i, w i * (y i) ^ 2 := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) ?_
  intro i _
  exact le_of_eq (by ring)

theorem mixed_trace (b c f : G → ℝ)
    (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (hf : ∀ x, 0 ≤ f x) (hl : ∀ x, f x ≤ 1) :
    (∑ y, c y * ∑ x, b x * f (x - y)) ^ 8 ≤
      (∑ y, c y) ^ 4 * ((∑ x, b x) * ∑ w, f w) ^ 2 *
        ((∑ z, diff b z * diff c z ^ 2) *
          ∑ u, ∑ v, f u * f v * diff b (u - v) ^ 2) := by
  let H := ∑ y, c y * ∑ x, b x * f (x - y)
  let S := (∑ x, b x) * ∑ w, f w
  let C := ∑ y, c y
  let T := ∑ x, ∑ w, b x * f w * move b c f x w
  let U := ∑ x, ∑ w, b x * (move b c f x w) ^ 2
  have h₁ : H ^ 2 ≤ C * T := by
    unfold T
    rw [columns]
    simpa [H, C] using cauchy c (fun _ => 1) (fun y => ∑ x, b x * f (x-y)) hc
  have h₂ : T ^ 2 ≤ S * U := by
    have aux := cauchy (fun i : G × G => b i.1) (fun i => f i.2)
      (fun i => move b c f i.1 i.2) (fun i => hb i.1)
    simp only [Fintype.sum_prod_type] at aux
    refine aux.trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hb i) (sq_nonneg _)))
    unfold S
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (by nlinarith [hf w, hl w]) (hb x)
  have h₃ : U ^ 2 ≤ (∑ z, diff b z * diff c z ^ 2) *
      ∑ u, ∑ v, f u * f v * diff b (u - v) ^ 2 := by
    unfold U
    rw [rows, ← pairs]
    have aux := cauchy (fun i : G × G => f i.1 * f i.2)
      (fun i => triple b c i.1 i.2) (fun i => diff b (i.1 - i.2))
      (fun i => mul_nonneg (hf i.1) (hf i.2))
    simp only [Fintype.sum_prod_type] at aux
    refine aux.trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hf i) (hf j)) (sq_nonneg _)))
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left (hf j) (hl i)).trans (hl j))
  have h₄ : H ^ 4 ≤ C ^ 2 * (S * U) := by
    rw [show H ^ 4 = (H ^ 2) ^ 2 by ring]
    refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
  rw [show (∑ y, c y * ∑ x, b x * f (x - y)) ^ 8 = (H ^ 4) ^ 2 by unfold H; ring]
  refine (pow_le_pow_left₀ (by positivity) h₄ 2).trans ?_
  rw [mul_pow, mul_pow, ← pow_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₃ (sq_nonneg S)) (by rw [pow_mul]; exact sq_nonneg _)

#print axioms columns
#print axioms rows
#print axioms cauchy
#print axioms mixed_trace
#print axioms translated
#print axioms pairs

end ProximityGap.PaleyCommonPowers
