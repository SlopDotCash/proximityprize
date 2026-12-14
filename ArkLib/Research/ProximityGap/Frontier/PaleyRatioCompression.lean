/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Compression of shifted ratios

High multiplicities of (a-t)/x force j(a-t) to lie in a small set.
The other lemmas give the change of variables for coincident affine
maps, and the exponent comparison after clearing denominators.
-/

namespace ProximityGap.PaleyRatioCompression

open Finset

variable {F : Type*} [Field F] [DecidableEq F]

def factors (P Q : Finset F) (y : F) : Finset (F × F) :=
  (P ×ˢ Q).filter fun uv => uv.1 * uv.2 = y

/-- A popular product has to be paid for with distinct pairs of factors. -/
theorem popular_bound (Y P Q : Finset F) (L : ℕ)
    (h : ∀ y ∈ Y, L ≤ (factors P Q y).card) :
    Y.card * L ≤ P.card * Q.card := by
  classical
  have h₁ : Y.card * L ≤ (Y.sigma (factors P Q)).card := by
    rw [card_sigma]
    simpa using sum_le_sum h
  rw [← card_product]
  refine h₁.trans (card_le_card_of_injOn (fun z : Sigma fun _ : F => F × F => z.2) ?_ ?_)
  · intro z hz
    exact (mem_filter.mp (mem_sigma.mp hz).2).1
  · rintro ⟨y,u⟩ hy ⟨z,v⟩ hz he
    change u = v at he
    subst v
    have hy' : u.1*u.2 = y := (mem_filter.mp (mem_sigma.mp hy).2).2
    have hz' : u.1*u.2 = z := (mem_filter.mp (mem_sigma.mp hz).2).2
    rw [← hy', ← hz']

/-- Multiplying the labels of the original ratio by jx exactly erases x.
The second factor recovers x, including when a equals t. -/
theorem transfer (P Q X : Finset F) (a t j : F) (hj : j ≠ 0)
    (hx : ∀ x ∈ X, x ≠ 0) (hQ : ∀ x ∈ X, j*x ∈ Q) :
    (X.filter fun x => (a-t)/x ∈ P).card ≤ (factors P Q (j*(a-t))).card := by
  refine card_le_card_of_injOn (fun x => ((a-t)/x, j*x)) ?_ ?_
  · intro x h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hne := hx x h₁
    refine mem_filter.mpr ⟨mem_product.mpr ⟨h₂, hQ x h₁⟩, ?_⟩
    change (a-t)/x * (j*x) = j*(a-t)
    field_simp
    <;> ring
  · intro x _ y _ e
    exact mul_left_cancel₀ hj (congrArg Prod.snd e)

/-- The shared intercept and slope constrain two ratios simultaneously. -/
theorem collision (r s j k u v : F) (hs : s ≠ 0) (hj : j ≠ 0)
    (hv : v ≠ 0) (hk : k ≠ 0) (h1 : 1-s ≠ 0)
    (h : j*(1-r) = u*(1-s)) (e : r*j/k = s*u/v) :
    (1-r)/(1-s) = u/j ∧ r/s = (u/j)*(k/v) := by
  constructor
  · rw [div_eq_div_iff h1 hj, mul_comm]
    exact h
  · rw [div_mul_div_comm, div_eq_div_iff hs (mul_ne_zero hj hv)]
    have he := (div_eq_div_iff hk hv).mp e
    calc
      _ = r*j*v := by ring
      _ = s*u*k := he
      _ = _ := by ring

/-- Intersect the bounds 6b ≥ 10n-d and 5b ≥ 3n+5d for the logarithmic
sizes b of the popular set, n of the original side, d of the common ratios. -/
theorem balance (b n d : ℤ) (h : 10*n-d ≤ 6*b) (k : 3*n+5*d ≤ 5*b) :
    53*n ≤ 35*b := by
  linarith

#print axioms popular_bound
#print axioms transfer
#print axioms collision
#print axioms balance

end ProximityGap.PaleyRatioCompression
