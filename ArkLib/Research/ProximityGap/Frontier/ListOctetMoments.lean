/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.DyadicFoldedNorm
import Mathlib.Tactic

/-!
# Short vectors from halving a set of 512 roots of unity

A first and a third moment on a half, or a single fourth moment on the
whole grid, force Euclidean separation. The centroid bound turns this into
a restriction on the number of completions. A separate weighted count pays
for the exceptional fourth moments.
-/

set_option autoImplicit false
namespace ProximityGap.ListOctetMoments
open Finset

/-- Distinct folded coefficient vectors with the same moments must be far apart.
The vanishing and cardinality hypotheses describe the odd frequencies used. -/
theorem separated {d p : ℕ} [Fact p.Prime] (hp : 2 ^ 254 < p)
    (a b : Fin (2 ^ d) → ℤ) (ne : a ≠ b)
    (t : Fin (2 ^ d) → ZMod p) (inj : Function.Injective t)
    (s : Finset (Fin (2 ^ d))) (odd : ∀ j ∈ s, t j ^ (2 ^ d) = -1)
    (same : ∀ j ∈ s, ∑ i, (a i : ZMod p) * t j ^ i.val =
      ∑ i, (b i : ZMod p) * t j ^ i.val)
    (size : 2 ^ d ≤ 64 * s.card) :
    244 < ∑ i, (a i - b i) ^ 2 := by
  by_contra! small
  have base : (244 : ℕ) ^ 64 < p ^ 2 := by
    exact (show (244 : ℕ) ^ 64 < (2 ^ 254) ^ 2 by decide +kernel).trans
      (Nat.pow_lt_pow_left hp (by decide))
  have pos : s.card ≠ 0 := by
    have h : 0 < 2 ^ d := by positivity
    omega
  have large : (244 : ℕ) ^ (2 ^ d) < p ^ (2 * s.card) := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 244) size).trans_lt ?_
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left base pos
  have zero := DyadicFoldedNorm.zero_of_moments (a - b) t inj s odd (by
    intro j hj
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib, same j hj, sub_self])
    (by simpa using small) large
  exact ne (sub_eq_zero.mp zero)

variable {ι α : Type*}

/-- Compare the total squared distance to twice the total energy. -/
theorem centroid (s : Finset α) (v : α → ℤ) :
    ∑ x ∈ s, ∑ y ∈ s, (v x - v y) ^ 2 ≤ 2 * s.card * ∑ x ∈ s, v x ^ 2 := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  rw [← mul_sum]
  nlinarith [sq_nonneg (∑ x ∈ s, v x)]

/-- An energy cap on a family of separated vectors bounds its size. -/
theorem population (s : Finset α) (t : Finset ι) (a : α → ι → ℤ) (R : ℤ)
    (bound : ∀ x ∈ s, ∑ i ∈ t, a x i ^ 2 ≤ R)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 244 < ∑ i ∈ t, (a x i - a y i) ^ 2) :
    (244 - 2 * R) * s.card ≤ 244 := by
  classical
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  have pos : 0 < (s.card : ℤ) := by exact_mod_cast card_pos.mpr h
  have comp : (s.card : ℤ) * ((s.card : ℤ) * 244 - 244) ≤
      2 * s.card * ((s.card : ℤ) * R) := by
    calc
      _ = ∑ _x ∈ s, ((s.card : ℤ) * 244 - 244) := by simp [mul_sub]
      _ ≤ ∑ x ∈ s, ∑ y ∈ s, ∑ i ∈ t, (a x i - a y i) ^ 2 := by
        apply sum_le_sum
        intro x hx
        calc
          _ = ∑ y ∈ s, (244 - if y = x then (244 : ℤ) else 0) := by
            simp [sum_sub_distrib, hx]
          _ ≤ _ := by
            apply sum_le_sum
            intro y hy
            by_cases e : y = x
            · simp [e]
            · simpa [e] using (sep x hx y hy (Ne.symm e)).le
      _ = ∑ i ∈ t, ∑ x ∈ s, ∑ y ∈ s, (a x i - a y i) ^ 2 := by
        rw [sum_comm (s := t)]
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
      _ ≤ ∑ i ∈ t, 2 * (s.card : ℤ) * ∑ x ∈ s, a x i ^ 2 :=
        sum_le_sum fun i _ => centroid s (fun x => a x i)
      _ ≤ _ := by
        rw [← mul_sum, sum_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using sum_le_sum bound
  apply le_of_mul_le_mul_left _ pos
  nlinarith

/-- The same difference of counts and the same differences inside the two
pairs of a quartet determine the counts up to a common shift. -/
theorem quartet (a b c d u v w x : ℤ)
    (h₁ : a - b = u - v) (h₂ : c - d = w - x)
    (h₃ : a + b - (c + d) = u + v - (w + x)) :
    a - u = b - v ∧ a - u = c - w ∧ a - u = d - x := by omega

/-- Ten deletions of the largest coordinates suffice. Here b is the largest
absolute value remaining and s is the remaining sum of absolute values. -/
theorem ten_deletions (b s energy : ℤ) (hb : 0 ≤ b)
    (mass : s + 10 * b ≤ 68) (bound : energy ≤ b * s) : energy ≤ 120 := by
  nlinarith [sq_nonneg (5 * b - 17)]

/-- Before the fifth or any later deletion the largest remaining magnitude
has to be at least three. Every earlier deletion cost at least two. -/
theorem late_deletion (b s energy : ℤ) (hs : 0 ≤ s)
    (mass : s + 4 * 2 ≤ 68) (bound : energy ≤ b * s)
    (high : 120 < energy) : 3 ≤ b := by
  by_contra! bad
  have : b ≤ 2 := by omega
  nlinarith

/-- A family recovered in at most two ways in either direction admits a
square-root count, even if the two halves have different sizes. -/
theorem two_sided {n a b : ℝ} (hn : 0 ≤ n)
    (left : n ≤ 2 * a) (right : n ≤ 2 * b) : n ^ 2 ≤ 4 * (a * b) := by
  have ha : 0 ≤ 2 * a := hn.trans left
  nlinarith [mul_le_mul left right hn ha]

/-- Summing over the possible sizes of a half before coefficient extraction. -/
theorem split_sum (s : Finset ι) (m a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (cost : ∀ i ∈ s, m i ^ 2 ≤ 4 * (a i * b i)) :
    (∑ i ∈ s, m i) ^ 2 ≤ 4 * ((∑ i ∈ s, a i) * (∑ i ∈ s, b i)) := by
  have cross (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      m i * m j ≤ 2 * (a i * b j + b i * a j) := by
    have ps := mul_le_mul (cost i hi) (cost j hj) (sq_nonneg _)
      ((sq_nonneg _).trans (cost i hi))
    have eq : (m i * m j) ^ 2 ≤ (2 * (a i * b j + b i * a j)) ^ 2 := by
      nlinarith [sq_nonneg (a i * b j - b i * a j)]
    exact le_of_sq_le_sq eq (by
      have := ha i hi
      have := hb i hi
      have := ha j hj
      have := hb j hj
      positivity)
  have tot := sum_le_sum (s := s) fun i hi => sum_le_sum (s := s) (cross i hi)
  simp_rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul] at tot
  nlinarith

/-- The four ratios are checked after clearing the common denominator 5^8. -/
theorem local_prices :
    (663526 : ℚ) / 390625 ≤ 17 / 10 ∧
    (78104 : ℚ) / 78125 ≤ 17 / 10 * (81 / 100) ^ 2 ∧
    (4156 : ℚ) / 15625 ≤ 17 / 10 * (81 / 100) ^ 8 ∧
    (104 : ℚ) / 3125 ≤ 17 / 10 * (81 / 100) ^ 18 ∧
    (1 : ℚ) / 625 ≤ 17 / 10 * (81 / 100) ^ 32 := by
  norm_num

set_option maxHeartbeats 1600000 in
-- Normalizing both weighted sums and all ten binomial coefficients exceeds the default.
/-- The first four record lengths allow a deleted magnitude of two.
For the later six the cheapest possible deletion has magnitude three. -/
theorem record_prices :
    2 * (((81 : ℚ) / 100) ^ 4 + (81 / 100) ^ 9 + (81 / 100) ^ 16) < 5 / 4 ∧
    2 * (((81 : ℚ) / 100) ^ 9 + (81 / 100) ^ 16) < 37 / 100 ∧
    (∑ i ∈ range 4, ((64 : ℕ).choose (i + 1) : ℚ) * 6 * (5 / 4) ^ i) +
    (∑ i ∈ range 6, ((64 : ℕ).choose (i + 5) : ℚ) * 4 * (37 / 100) ^ (i + 4)) <
      160000000 := by
  have c1 : Nat.choose 64 1 = 64 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have c2 : Nat.choose 64 2 = 2016 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have c3 : Nat.choose 64 3 = 41664 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have c4 : Nat.choose 64 4 = 635376 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have c5 : Nat.choose 64 5 = 7624512 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have c6 : Nat.choose 64 6 = 74974368 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have c7 : Nat.choose 64 7 = 621216192 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have c8 : Nat.choose 64 8 = 4426165368 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have c9 : Nat.choose 64 9 = 27540584512 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have c10 : Nat.choose 64 10 = 151473214816 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, c1, c2, c3, c4, c5, c6, c7,
    c8, c9, c10]
  norm_num

/-- The separated low-energy region and the deletion records together. -/
theorem weight_cut :
    1 + 61 * (((81 : ℚ) / 100) ^ 61 + 160000000 * (81 / 100) ^ 121) < 11 / 10 := by
  norm_num

/-- Even 2^22 different target tuples fit into the smallest sponsor budget. -/
theorem palette_cut :
    2 ^ 22 * 2 * (11 / 10 : ℚ) * 5 ^ 34 * (17 / 10) ^ 32 * (626 / 625) ^ 64 <
      154095187621958656428822154526901524485 := by
  norm_num

#print axioms two_sided
#print axioms split_sum
#print axioms local_prices
#print axioms record_prices
#print axioms weight_cut
#print axioms palette_cut
#print axioms separated
#print axioms centroid
#print axioms population
#print axioms quartet
#print axioms ten_deletions
#print axioms late_deletion

open Polynomial
variable {K : Type*} [Field K]

/-- Two descriptions of a correction with small numerator and denominator
must agree. In the application the second is obtained by rotating X while
keeping both fibre locators unchanged. -/
theorem rotation (L M u v a b : K[X]) (r m : ℕ)
    (hr : 0 < r) (hm : m ≤ 2 * r) (size : L.natDegree = 68 * r)
    (hv : v.natDegree ≤ m) (hb : b.natDegree ≤ m)
    (small : (u * L - v * M).natDegree < 64 * r + m)
    (rot : (a * L - b * M).natDegree < 64 * r + m) : u * b = a * v := by
  by_contra ne
  have nz : L ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at size
    omega
  have left := natDegree_mul_le (p := u * L - v * M) (q := b)
  have right := natDegree_mul_le (p := a * L - b * M) (q := v)
  have cut : ((u * b - a * v) * L).natDegree < 68 * r := by
    rw [show (u * b - a * v) * L = (u * L - v * M) * b - (a * L - b * M) * v by ring]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    omega
  rw [natDegree_mul (sub_ne_zero.mpr ne) nz, size] at cut
  omega

/-- After the common part has been cancelled, two different locators
have to agree in their leading four coefficients below the monic one. -/
theorem top_four (r d c i : ℕ)
    (cut : (68 - d) * r + c + i * r < 64 * r + c) : i + 4 < d := by
  have lt : (68 - d + i) * r < 64 * r := by rw [add_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right lt
  omega

/-- Equal residuals would force at least 67 common selected labels. -/
theorem overlap (r a c s labels : ℕ) (hs : s ≤ a) (small : c + a < r)
    (fits : (136 - labels) * r ≤ 68 * r + c + 2 * a) :
    67 ≤ labels ∧ 64 * r < labels * r - 2 * s := by
  have lt : (136 - labels) * r < 70 * r := by omega
  have := Nat.lt_of_mul_lt_mul_right lt
  have many : 67 * r ≤ labels * r := Nat.mul_le_mul_right r (by omega)
  omega

/-- A split for which the half needs to use the second possible orientation
has at most six members on the other side and no deleted octets. -/
theorem extreme_half (u v j : ℕ) (bound : u + v + 8 * j ≤ 68) (big : 61 < u) :
    v ≤ 6 ∧ j = 0 := by omega

/-- Sum of the costs of the exceptional splits. The rough power bound
suffices here and avoids evaluation of large binomial coefficients. -/
theorem small_half_cost : 4 * (∑ i ∈ range 7, Nat.choose 256 i) ≤ 4 * 7 * 256 ^ 6 := by
  have term (i : ℕ) (hi : i ∈ range 7) : Nat.choose 256 i ≤ 256 ^ 6 := by
    have := mem_range.mp hi
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have tot : (∑ i ∈ range 7, Nat.choose 256 i) ≤ 7 * 256 ^ 6 := by
    simpa using sum_le_sum term
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 tot

/-- Without the factor of two on the remaining splits, twice as many
tuples fit, with more than eight percent of the budget left. -/
theorem improved_cut :
    2 ^ 23 * ((11 / 10 : ℚ) * 5 ^ 34 * (17 / 10) ^ 32 * (626 / 625) ^ 64 +
        4 * 7 * 256 ^ 6) < 915 / 1000 * 154095187621958656428822154526901524485 := by
  norm_num

#print axioms extreme_half
#print axioms small_half_cost
#print axioms improved_cut
#print axioms rotation
#print axioms top_four
#print axioms overlap
end ProximityGap.ListOctetMoments
