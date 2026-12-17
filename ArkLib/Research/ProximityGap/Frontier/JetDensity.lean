/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One word realizing many prescribed jets

The finite second-moment argument of `entropy-jets.md`. For a fixed jet
the count of realizing messages varies over received words. The moment
hypotheses below are multiplied through by the number of words. A
pointwise square implements Cauchy–Schwarz at the required threshold.
-/

namespace ProximityGap.JetDensity

open Finset

variable {W Z R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A single prescribed jet occurs on more than one word in eighteen.
The argument also works for signed scores, counting only positive values. -/
theorem dense_words (words : Finset W) (X : W → R) {μ : R} (hμ : 1 ≤ μ)
    (first : words.card * μ < 3 * ∑ w ∈ words, X w)
    (second : (∑ w ∈ words, X w ^ 2) ≤ words.card * (μ + μ ^ 2)) :
    words.card < 18 * (words.filter fun w => 0 < X w).card := by
  have pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have point (w : W) (_ : w ∈ words) :
      12 * μ * X w ≤ X w ^ 2 + if 0 < X w then 36 * μ ^ 2 else 0 := by
    split
    · linarith only [sq_nonneg (X w - 6 * μ)]
    · rename_i h
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h))
        (by simpa using sq_nonneg (X w))
  have total := sum_le_sum point
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at total
  have upper : μ ≤ μ ^ 2 := by simpa [sq] using mul_le_mul_of_nonneg_right hμ pos.le
  have bound : (words.card : R) < 18 * ↑(words.filter fun w => 0 < X w).card := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg μ)
    linarith only [total, second, mul_lt_mul_of_pos_left first (show 0 < 4 * μ by positivity),
      mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α := R) words.card)]
  exact_mod_cast bound

/-- Exchange words and jets in the incidence count. Each column must be
dense, while a single row suffices for the interpolation obstruction. -/
theorem transpose_density (words : Finset W) (jets : Finset Z) (hj : jets.Nonempty)
    (hits : W → Z → Prop) [∀ w z, Decidable (hits w z)]
    (dense : ∀ z ∈ jets, words.card < 18 * (words.filter fun w => hits w z).card) :
    ∃ w ∈ words, jets.card < 18 * (jets.filter fun z => hits w z).card := by
  by_contra! bad
  have lower := sum_lt_sum_of_nonempty hj dense
  have upper := sum_le_sum bad
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum] at lower upper
  simp only [card_filter] at lower upper
  rw [sum_comm, mul_comm jets.card] at lower
  exact (not_lt_of_ge upper) lower

/-- With the prescribed moment bounds for each jet there is one received
word realizing strictly more than one eighteenth of the jets. -/
theorem exists_dense_word (words : Finset W) (jets : Finset Z) (hj : jets.Nonempty)
    (X : W → Z → R) {μ : R} (hμ : 1 ≤ μ)
    (first : ∀ z ∈ jets, words.card * μ < 3 * ∑ w ∈ words, X w z)
    (second : ∀ z ∈ jets, (∑ w ∈ words, X w z ^ 2) ≤ words.card * (μ + μ ^ 2)) :
    ∃ w ∈ words, jets.card < 18 * (jets.filter fun z => 0 < X w z).card :=
  transpose_density words jets hj (fun w z => 0 < X w z) fun z hz =>
    dense_words words (fun w => X w z) hμ (first z hz) (second z hz)

#print axioms dense_words
#print axioms transpose_density
#print axioms exists_dense_word

end ProximityGap.JetDensity
