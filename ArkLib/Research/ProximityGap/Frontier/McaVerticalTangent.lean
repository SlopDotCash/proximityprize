/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Local Sylvester determinant weights

For orders m and n, each nonzero term of the Sylvester determinant
costs at least m*n. A common vertical tangent gives one extra unit.
The row hypotheses encode the orders of the selected coefficients.
The permutation hypothesis says that every column is used exactly once.
-/

set_option autoImplicit false
namespace ProximityGap.McaVerticalTangent
open Finset

/-- Weight of row j opposite an order t, or of column j for combined order t. -/
def weight (t j : ℕ) : ℕ := t - (j + 1)

theorem weight_sum (d t : ℕ) (ht : t ≤ d) :
    2 * (∑ j ∈ range d, weight t j) + t = t * t := by
  induction d generalizing t with
  | zero =>
    have : t = 0 := by omega
    simp [this]
  | succ d ih =>
    cases t with
    | zero => simp [weight]
    | succ t =>
      have h := ih t (by omega)
      have hs : ∀ j, weight (t + 1) (j + 1) = weight t j := by
        intro j
        unfold weight
        omega
      have hz : weight (t + 1) 0 = t := by unfold weight; omega
      rw [sum_range_succ']
      simp only [hs, hz]
      rw [show (t + 1) * (t + 1) = t * t + 2 * t + 1 by ring]
      omega

/-- A bonus b is charged exactly in column t-1. -/
def column (t b j : ℕ) : ℕ := weight t j + if j = t - 1 then b else 0

theorem block_bound {d m n b : ℕ} {col val : ℕ → ℕ} (ht : 0 < m + n)
    (hord : ∀ s < d, m + s ≤ col s + val s)
    (hbonus : ∀ s < d, col s ≤ m + s → b ≤ val s) (hb : b ≤ 1) :
    (∑ s ∈ range d, column (m+n) b (col s)) ≤
      (∑ s ∈ range d, val s) + ∑ s ∈ range d, weight n s := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  have hs' := mem_range.mp hs
  have h := hord s hs'
  have h' := hbonus s hs'
  unfold column weight
  split <;> omega

/-- For a nonzero permutation term, colA and colB record the columns assigned
to the shifts of the two polynomials, and valA and valB the orders of the
selected coefficients. Set b=1 if both initial forms have a vertical tangent.
The case n=0 includes the derivative of an order-one factor. -/
theorem sylvester_term {d e m n b : ℕ} (hm : m ≤ d) (hn : n ≤ e)
    (ht : 0 < m + n) (hb : b ≤ 1)
    (colA colB valA valB : ℕ → ℕ)
    (hperm : ∀ f : ℕ → ℕ, (∑ i ∈ range e, f (colA i)) +
      (∑ i ∈ range d, f (colB i)) = ∑ j ∈ range (d+e), f j)
    (ha : ∀ i < e, m + i ≤ colA i + valA i)
    (ha' : ∀ i < e, colA i ≤ m + i → b ≤ valA i)
    (hb₁ : ∀ i < d, n + i ≤ colB i + valB i)
    (hb₂ : ∀ i < d, colB i ≤ n + i → b ≤ valB i) :
    m * n + b ≤ (∑ i ∈ range e, valA i) + ∑ i ∈ range d, valB i := by
  have hA := block_bound ht ha ha' hb
  have hB := block_bound (show 0 < n + m by omega) hb₁ hb₂ hb
  rw [Nat.add_comm n m] at hB
  have h := Nat.add_le_add hA hB
  rw [hperm] at h
  have hj : m + n - 1 ∈ range (d + e) := mem_range.mpr (by omega)
  have hc : (∑ j ∈ range (d+e), column (m+n) b j) =
      (∑ j ∈ range (d+e), weight (m+n) j) + b := by
    unfold column
    rw [sum_add_distrib, sum_ite_eq' _ _ (fun _ => b), ite_eq_left hj]
  rw [hc] at h
  have hd := weight_sum d m hm
  have he := weight_sum e n hn
  have hde := weight_sum (d+e) (m+n) (by omega)
  rw [show (m+n)*(m+n) = m*m + n*n + 2*(m*n) by ring] at hde
  omega

#print axioms weight_sum
#print axioms block_bound
#print axioms sylvester_term

end ProximityGap.McaVerticalTangent
