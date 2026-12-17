/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Gram expansion and translation for Paley mixed-ratio blocks

Take the sample type to be the ordered distinct quadruples. The evaluation
hypothesis says products with conjugates evaluate the quotient character.
All sums here are unnormalized. The final translation identity allows
the retention indicator of any prescribed weak family.
-/
set_option autoImplicit false
open Finset
open scoped ComplexConjugate
namespace ProximityGap.PaleyBlockGram

variable {G X : Type*} [Group G]

theorem gram (s : Finset G) (T : Finset X) (c : G → ℂ) (f : G → X → ℂ)
    (hf : ∀ i j x, f i x * conj (f j x) = f (i / j) x) :
    ((∑ x ∈ T, ‖∑ i ∈ s, c i * f i x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * ∑ x ∈ T, f (i / j) x := by
  rw [Complex.ofReal_sum]
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← hf i j x]
  ring

theorem block (s : Finset G) (T : Finset X) (c : G → ℂ) (f : G → X → ℂ)
    (hf : ∀ i j x, f i x * conj (f j x) = f (i / j) x)
    (K L : ℝ) (hK : 0 ≤ K) (hc : ∀ i ∈ s, ‖c i‖ ≤ K)
    (hL : ∀ u : Finset G, u.card ≤ s.card → (∑ i ∈ u, ‖∑ x ∈ T, f i x‖) ≤ L) :
    (∑ x ∈ T, ‖∑ i ∈ s, c i * f i x‖) ^ 2 ≤
      (T.card : ℝ) * ((s.card : ℝ) * (K ^ 2 * L)) := by
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ))
    (fun x => ‖∑ i ∈ s, c i * f i x‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have he := congrArg Complex.re (gram s T c f hf)
  simp only [Complex.ofReal_re, Complex.re_sum] at he
  rw [he, sum_comm]
  have row (j : G) (hj : j ∈ s) :
      (∑ i ∈ s, (c i * conj (c j) * ∑ x ∈ T, f (i / j) x).re) ≤ K ^ 2 * L := by
    let e : G ↪ G := ⟨fun i => i / j, fun a b h => by
      simpa using congrArg (fun u => u * j) h⟩
    have hr := hL (s.map e) (by rw [card_map])
    rw [sum_map] at hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (sq_nonneg K))
    rw [mul_sum]
    refine sum_le_sum fun i hi => (Complex.re_le_norm _).trans ?_
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hc i hi) (hc j hj) (norm_nonneg _) hK) (norm_nonneg _)
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum row

theorem translate [Fintype G] (s : Finset G) (w keep : G → ℝ) :
    (∑ g : G, ∑ i ∈ s, w i * keep (g * i)) =
      (∑ i ∈ s, w i) * ∑ g : G, keep g := by
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  let e : G ≃ G :=
    { toFun := fun g => g * i
      invFun := fun g => g / i
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp }
  exact congrArg (fun z => w i * z) (Fintype.sum_equiv e
    (fun g => keep (g * i)) keep fun _ => rfl)

#print axioms gram
#print axioms block
#print axioms translate
end ProximityGap.PaleyBlockGram
