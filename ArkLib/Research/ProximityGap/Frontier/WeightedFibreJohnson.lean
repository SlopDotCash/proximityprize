/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! # Weighted Johnson bound on finite fibres

Each candidate chooses one value on each fibre. A fibre can score a
candidate by the number of received symbols at that value. The proof
allows any natural weights and uses the total squared weight exactly.
-/

set_option autoImplicit false
open Finset

namespace ProximityGap.WeightedFibreJohnson

variable {Y V I : Type*} [Fintype Y] [Fintype V] [Fintype I] [DecidableEq V]

/-- Number of candidates choosing a given value on one fibre. -/
def votes (G : I → Y → V) (y : Y) (v : V) : ℕ :=
  ∑ i, if v = G i y then 1 else 0

/-- Count the total score first by fibre and value, then by candidate. -/
theorem pairing (w : Y → V → ℕ) (G : I → Y → V) :
    (∑ y, ∑ v, w y v * votes G y v) = ∑ i, ∑ y, w y (G i y) := by
  rw [sum_comm (f := fun i y => w y (G i y))]
  refine sum_congr rfl fun y _ => ?_
  simp only [votes, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp

/-- The squared vote count equals total pairwise agreement, including
each candidate paired with itself. -/
theorem voteEnergy (G : I → Y → V) :
    (∑ y, ∑ v, (votes G y v) ^ 2) =
      ∑ i, ∑ j, (univ.filter fun y => G i y = G j y).card := by
  simp only [sq]
  rw [pairing (votes G) G]
  refine sum_congr rfl fun i _ => ?_
  unfold votes
  rw [sum_comm]
  simp only [sum_boole, Nat.cast_id]

/-- An upper bound on the second moment of the vote counts. -/
theorem voteEnergy_le (G : I → Y → V) {h : ℕ}
    (hag : ∀ i j, i ≠ j → (univ.filter fun y => G i y = G j y).card ≤ h) :
    (∑ y, ∑ v, (votes G y v) ^ 2) ≤
      Fintype.card I * (Fintype.card Y + (Fintype.card I - 1) * h) := by
  classical
  rw [voteEnergy]
  have row (i : I) :
      (∑ j, (univ.filter fun y => G i y = G j y).card) ≤
        Fintype.card Y + (Fintype.card I - 1) * h := by
    rw [← add_sum_erase univ _ (mem_univ i)]
    refine Nat.add_le_add ?_ ?_
    · exact card_le_univ _
    · calc
        _ ≤ ∑ _j ∈ univ.erase i, h :=
          sum_le_sum fun j hj => hag i j (ne_of_mem_erase hj).symm
        _ = _ := by
          rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Nat.nsmul_eq_mul]
  simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => row i)

/-- Total scores need not be uniform. The exact second moment of the
weights and an upper bound on pairwise agreements suffice. -/
theorem totalScore_sq_le (w : Y → V → ℕ) (G : I → Y → V) {h : ℕ}
    (hag : ∀ i j, i ≠ j → (univ.filter fun y => G i y = G j y).card ≤ h) :
    (∑ i, ∑ y, w y (G i y)) ^ 2 ≤
      (∑ y, ∑ v, (w y v) ^ 2) *
        (Fintype.card I * (Fintype.card Y + (Fintype.card I - 1) * h)) := by
  have cs := sum_mul_sq_le_sq_mul_sq ((univ : Finset Y) ×ˢ (univ : Finset V))
    (fun p => w p.1 p.2) (fun p => votes G p.1 p.2)
  simp only [sum_product] at cs
  rw [pairing] at cs
  exact cs.trans (Nat.mul_le_mul_left _ (voteEnergy_le G hag))

/-- Weighted Johnson inequality for a nonempty list with minimum score a. -/
theorem weightedJohnson (w : Y → V → ℕ) (G : I → Y → V) {a h : ℕ}
    (hL : 0 < Fintype.card I)
    (ha : ∀ i, a ≤ ∑ y, w y (G i y))
    (hag : ∀ i j, i ≠ j → (univ.filter fun y => G i y = G j y).card ≤ h) :
    Fintype.card I * a ^ 2 ≤ (∑ y, ∑ v, (w y v) ^ 2) *
      (Fintype.card Y + (Fintype.card I - 1) * h) := by
  have hs : Fintype.card I * a ≤ ∑ i, ∑ y, w y (G i y) := by
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => ha i)
  refine Nat.le_of_mul_le_mul_left ?_ hL
  calc
    _ = (Fintype.card I * a) ^ 2 := by ring
    _ ≤ _ := (Nat.pow_le_pow_left hs 2).trans (totalScore_sq_le w G hag)
    _ = _ := by ring

#print axioms weightedJohnson
end ProximityGap.WeightedFibreJohnson
