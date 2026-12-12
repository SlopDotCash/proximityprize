/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyFoldedList
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Products of the shifted roots in a Paley row

Delete any collection of product labels. The square of the centered list size
is bounded above by the remaining signed sum and the number of deleted pairs.
-/

namespace ProximityGap.PaleyProductRemoval

open Finset Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The off-diagonal signed sum after deletion. -/
def kept (W : Finset ℕ) (v : ℕ → F) (E : Finset F) : ℤ :=
  ∑ y ∈ W, ∑ z ∈ W,
    if y = z ∨ v y * v z ∈ E then 0 else quadraticChar F (v y * v z)

/-- Charge the diagonal separately, so each pair is counted at most once. -/
def removed (W : Finset ℕ) (v : ℕ → F) (E : Finset F) : ℤ :=
  ∑ y ∈ W, ∑ z ∈ W, if y ≠ z ∧ v y * v z ∈ E then (1 : ℤ) else 0

theorem square_le (W : Finset ℕ) (v : ℕ → F) (E : Finset F) :
    (∑ y ∈ W, quadraticChar F (v y)) ^ 2 ≤
      kept W v E + W.card + removed W v E := by
  have diag : (W.card : ℤ) =
      ∑ y ∈ W, ∑ z ∈ W, if y = z then (1 : ℤ) else 0 := by
    simp
  rw [sq, sum_mul_sum, diag]
  unfold kept removed
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro z _
  rw [← map_mul]
  have h : quadraticChar F (v y * v z) ≤ 1 := by
    by_cases he : v y * v z = 0
    · simp [he]
    rcases quadraticChar_dichotomy he with h | h <;> omega
  by_cases he : y = z
  · simp [he] at h ⊢
    exact h
  by_cases hm : v y * v z ∈ E
  · simpa [he, hm] using h
  · simp [he, hm]

omit [Fintype F] [DecidableEq F] in
/-- The collision relation is exactly a point-plane incidence. -/
theorem collision (x y z a b c : F) :
    (x - y) * (x - z) = (a - b) * (a - c) ↔
      x ^ 2 - b * c = (y + z) * x - a * (b + c) + a ^ 2 - y * z := by
  constructor <;> intro h <;> linear_combination h

/-- A product balance estimate constrains the actual scalar list size. -/
theorem folded_bound {p : ℕ} [Fact p.Prime] {u x : ℕ} (R W : Finset ℕ)
    (hp : (13 * W.card + 12) * u < p) (hw : 1 ≤ W.card)
    (hx : 1 ≤ x) (hxu : x ≤ u) (hk : 0 < R.card)
    (hr : ∀ s ∈ R, 1 ≤ s ∧ s ≤ 6 * u) (hW : ∀ y ∈ W, 1 ≤ y ∧ y ≤ u)
    (hD : ∀ s : ℕ, 1 ≤ s → s ≤ 2 * u → (s ∈ R ↔ IsSquare (s : ZMod p))) :
    ∃ L : Finset ((ZMod p)[X]), (∀ f, f ∈ L ↔ PaleyFoldedList.Listed u x R W f) ∧
      ∀ E : Finset (ZMod p), (2 * (L.card : ℤ) - W.card) ^ 2 ≤
        kept W (fun y => (x : ZMod p) + y) E + W.card +
        removed W (fun y => (x : ZMod p) + y) E := by
  obtain ⟨L, hL, he⟩ := PaleyFoldedList.paley_row R W hp hw hx hxu hk hr hW hD
  refine ⟨L, hL, fun E => ?_⟩
  rw [he]
  exact square_le W (fun y => (x : ZMod p) + y) E

#print axioms folded_bound
#print axioms collision

end ProximityGap.PaleyProductRemoval
