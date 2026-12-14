/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted rectangular trace for shifted ratios

The rows and columns can have unrelated cardinalities. The label at entry
(a,c) is d a c, specialized to b-c in the application. This calculation
allows fractional weights on the labels without a popularity cutoff.
-/

namespace ProximityGap.PaleyRectangularTrace

open Finset

variable {A C W : Type*} [Fintype A] [Fintype C] [Fintype W] [DecidableEq W]
    (d : A → C → W) (f : W → ℝ)

/-- Sum an entry weight once for every row in its column with label w. -/
noncomputable def transfer (a : A) (w : W) : ℝ :=
  ∑ c, ∑ b, if d b c = w then f (d a c) else 0

/-- The mixed first moment is exactly the sum of squared column masses. -/
theorem column_identity :
    ∑ a, ∑ w, f w * transfer d f a w = ∑ c, (∑ a, f (d a c))^2 := by
  have h (a : A) : ∑ w, f w * transfer d f a w =
      ∑ c, ∑ b, f (d b c) * f (d a c) := by
    simp only [transfer, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => by simp [mul_ite]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => by rw [sq, sum_mul_sum, sum_comm]

/-- Fourth-power lower estimate for the unweighted square of the transfer. -/
theorem rectangular_trace (hn : ∀ w, 0 ≤ f w) (hb : ∀ w, f w ≤ 1) :
    (∑ c, ∑ a, f (d a c))^4 ≤
      (Fintype.card C : ℝ)^2 * ((Fintype.card A : ℝ) * ∑ w, f w) *
        ∑ a, ∑ w, (transfer d f a w)^2 := by
  have first : (∑ c, ∑ a, f (d a c))^2 ≤
      (Fintype.card C : ℝ) * ∑ c, (∑ a, f (d a c))^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : C => (1:ℝ))
      (fun c => ∑ a, f (d a c))
  have second : (∑ c, (∑ a, f (d a c))^2)^2 ≤
      ((Fintype.card A : ℝ) * ∑ w, f w) * ∑ a, ∑ w, (transfer d f a w)^2 := by
    rw [← column_identity]
    have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul (ι := A × W) univ
      (r := fun p => f p.2 * transfer d f p.1 p.2)
      (f := fun p => f p.2) (g := fun p => (transfer d f p.1 p.2)^2)
      (fun p _ => hn p.2) (fun p _ => sq_nonneg _) (fun p _ => by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [hn p.2, hb p.2])
    simpa [Fintype.sum_prod_type] using hc
  calc
    _ = ((∑ c, ∑ a, f (d a c))^2)^2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (sq_nonneg _) first 2).trans (by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left second (sq_nonneg _))

/-- Each term in the incidence bound gives at least 61/40 after combining
with the first energy estimate. Here b,n,d are logarithmic sizes. -/
theorem balance (b n d : ℤ) (hn : 0 ≤ n) (h : 10*n-d ≤ 6*b)
    (k : 11*n+5*d ≤ 10*b ∨ 3*n+2*d ≤ 3*b ∨ 9*n+4*d ≤ 8*b) :
    61*n ≤ 40*b := by
  rcases k with k | k | k <;> linarith

/-- Ordered distinct choices measure exactly the excess over one per fiber. -/
theorem distinct_count {ι : Type*} [DecidableEq ι] (T : Finset ι) :
    ((T ×ˢ T).filter fun v => v.1 ≠ v.2).card = T.card * (T.card - 1) := by
  have h : ((T ×ˢ T).filter fun v => v.1 = v.2) = T.image (fun x => (x,x)) := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, _⟩,rfl⟩
      exact ⟨x,hx,rfl,rfl⟩
    · rintro ⟨z,hz,rfl,rfl⟩
      exact ⟨⟨hz,hz⟩,rfl⟩
  have hc := card_filter_add_card_filter_not (s := T ×ˢ T) (fun v => v.1 = v.2)
  rw [h, card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e), card_product] at hc
  rw [Nat.mul_sub, Nat.mul_one]
  exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact hc)

/-- The two stronger branches meet the original estimate when d = 14n/17. -/
theorem averaged_balance (b n d : ℤ) (h : 10*n-d ≤ 6*b)
    (k : 14*n+9*d ≤ 14*b ∨ 6*n+2*d ≤ 5*b) :
    26*n ≤ 17*b := by
  rcases k with k | k <;> linarith

#print axioms distinct_count
#print axioms averaged_balance
#print axioms column_identity
#print axioms rectangular_trace
#print axioms balance

end ProximityGap.PaleyRectangularTrace
