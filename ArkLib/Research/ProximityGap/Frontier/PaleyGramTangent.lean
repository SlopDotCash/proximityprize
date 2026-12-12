/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From an off-diagonal Gram moment to the original responses

Apply the tangent bound at the product of the two column means. On the diagonal
the unit second moment bound recovers the cost of adjoining one constant column.
-/

namespace ProximityGap.PaleyGramTangent

open Finset

private theorem power (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((n : ℝ) + 1) * y ^ n * x ≤ x ^ (n + 1) + n * y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hx
    have hn : 0 ≤ (n : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    have hh := mul_nonneg (mul_nonneg hn (pow_nonneg hy n)) (sq_nonneg (x - y))
    simp only [Nat.cast_succ, pow_succ] at h ⊢
    linarith only [h, hh]

theorem tangent (n : ℕ) (x y : ℝ) :
    (2 * (n : ℝ) + 2) * y ^ (2 * n + 1) * x ≤
      x ^ (2 * n + 2) + (2 * n + 1) * y ^ (2 * n + 2) := by
  have h := power n (x ^ 2) (y ^ 2) (sq_nonneg _) (sq_nonneg _)
  have hn : 0 ≤ (n : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hh := mul_nonneg (mul_nonneg hn (pow_nonneg (sq_nonneg y) n)) (sq_nonneg (x - y))
  simp only [pow_succ, pow_add, pow_mul] at h hh ⊢
  linarith only [h, hh]

private theorem diagonal (n : ℕ) (b K : ℝ) (hK : K ≤ 1) :
    (2 * (n : ℝ) + 2) * ((b ^ (2 * n + 1) * b ^ (2 * n + 1)) * K) -
      (2 * n + 1) * (b ^ (2 * n + 2) * b ^ (2 * n + 2)) +
      (b ^ (2 * n + 2)) ^ 2 ≤ 2 * b ^ (2 * n + 2) := by
  have h := power n 1 (b ^ 2) zero_le_one (sq_nonneg _)
  have hn : 0 ≤ 2 * (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hh := mul_le_mul_of_nonneg_left hK (mul_nonneg hn (sq_nonneg (b ^ (2 * n + 1))))
  have ht := mul_le_mul_of_nonneg_left h (pow_nonneg (sq_nonneg b) (n + 1))
  simp only [pow_succ, pow_add, pow_mul, one_pow] at hh ht ⊢
  linarith only [hh, ht]

variable {ι α : Type*}

/-- Convert column means to a moment of the Gram entries with the diagonal omitted.
The two orders of each pair with the additional constant column cost twice the moment. -/
theorem transfer [DecidableEq ι] (s : Finset ι) (n : ℕ) (b : ι → ℝ) (K : ι → ι → ℝ)
    (hd : ∀ i ∈ s, K i i ≤ 1)
    (hc : (∑ i ∈ s, b i ^ (2 * n + 2)) ^ 2 ≤
      ∑ i ∈ s, ∑ j ∈ s, (b i ^ (2 * n + 1) * b j ^ (2 * n + 1)) * K i j) :
    (∑ i ∈ s, b i ^ (2 * n + 2)) ^ 2 + (∑ i ∈ s, (b i ^ (2 * n + 2)) ^ 2) ≤
      ∑ i ∈ s, ∑ j ∈ s, if i = j then 2 * b i ^ (2 * n + 2) else K i j ^ (2 * n + 2) := by
  let w := fun i => b i ^ (2 * n + 1)
  let m := fun i => b i ^ (2 * n + 2)
  have hp (i : ι) (hi : i ∈ s) (j : ι) (_ : j ∈ s) :
      (2 * (n : ℝ) + 2) * (w i * w j * K i j) - (2 * n + 1) * (m i * m j) +
        (if i = j then m i ^ 2 else 0) ≤
        if i = j then 2 * m i else K i j ^ (2 * n + 2) := by
    by_cases he : i = j
    · subst j
      simpa using diagonal n (b i) (K i i) (hd i hi)
    · have h := tangent n (K i j) (b i * b j)
      rw [mul_pow, mul_pow] at h
      simp only [he, if_false, add_zero, w, m]
      linarith only [h]
  have h := sum_le_sum (s := s) fun i hi => sum_le_sum (s := s) (hp i hi)
  have he : (∑ i ∈ s, ∑ j ∈ s, if i = j then m i ^ 2 else 0) =
      ∑ i ∈ s, m i ^ 2 := by simp
  have hs : (∑ i ∈ s, ∑ j ∈ s, m i * m j) = (∑ i ∈ s, m i) ^ 2 := by
    rw [sq, sum_mul_sum]
  simp only [sum_add_distrib, sum_sub_distrib] at h
  rw [he] at h
  simp only [← mul_sum] at h hs
  rw [hs] at h
  have hn : 0 ≤ 2 * (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  unfold m w at h
  linarith only [h, mul_le_mul_of_nonneg_left hc hn]

/-- For empirical means and Gram entries the quadratic hypothesis follows from
Cauchy–Schwarz, with no restriction on the number of columns or their signs. -/
theorem empirical [DecidableEq ι] (s : Finset ι) (A : Finset α) (hA : A.Nonempty)
    (n : ℕ) (c : α → ι → ℝ) (b : ι → ℝ) (K : ι → ι → ℝ)
    (hb : ∀ i ∈ s, ∑ x ∈ A, c x i = A.card * b i)
    (hk : ∀ i ∈ s, ∀ j ∈ s, ∑ x ∈ A, c x i * c x j = A.card * K i j)
    (hd : ∀ i ∈ s, K i i ≤ 1) :
    (∑ i ∈ s, b i ^ (2 * n + 2)) ^ 2 + (∑ i ∈ s, (b i ^ (2 * n + 2)) ^ 2) ≤
      ∑ i ∈ s, ∑ j ∈ s, if i = j then 2 * b i ^ (2 * n + 2) else K i j ^ (2 * n + 2) := by
  apply transfer s n b K hd
  let w := fun i => b i ^ (2 * n + 1)
  let f := fun x => ∑ i ∈ s, w i * c x i
  have hf : ∑ x ∈ A, f x = A.card * ∑ i ∈ s, b i ^ (2 * n + 2) := by
    unfold f
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, hb i hi, pow_succ (b i) (2 * n + 1)]
    unfold w
    ring
  have hf₂ : ∑ x ∈ A, f x ^ 2 =
      A.card * ∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j := by
    simp only [f, sq, sum_mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    calc
      _ = w i * w j * (∑ x ∈ A, c x i * c x j) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hk i hi j hj]; ring
  have hcs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hf, hf₂] at hcs
  have h : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hA)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  rw [mul_pow, ← mul_assoc, ← sq] at hcs
  exact hcs

#print axioms empirical
#print axioms tangent
#print axioms transfer

end ProximityGap.PaleyGramTangent
