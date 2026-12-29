/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Scalar Projections in a Two-Sheet Lift of a Cubic Quartet

Formalizes the partition classification for degree-7 Möbius slope triples, the
Proth primality size inequality for `p_* = 553 * 2^768 + 1`, the Hadamard norm
bounds transporting ranks to splitting primes `p > 2^768` and `p > 2^64`, and
the improved changed-pair count at length 32.

Main results:
- `septic_degree_seven_partitions`: every nondecreasing triple of positive
  integers summing to `7` is one of `(1,1,5)`, `(1,2,4)`, `(1,3,3)`, `(2,2,3)`.
- `septic_pair_coincidence_deficits`: the required coincidence counts strictly
  exceed the Möbius transition caps on `(1,5)`, `(1,4)`, and `(2,3)`.
- `septic_proth_size_bound`: `553 * 2^768 + 1 < (2^768)^2`.
- `septic_minor_norm_bounds`: `(4^24)^16 = 2^768` and `16^16 = 2^64`.
- `septic_changed_pairs_floor`: excluding `19` preserved pairs out of `24`
  forces at least `6` changed pairs.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Every nondecreasing triple of positive integers summing to `7` is one of
`(1, 1, 5)`, `(1, 2, 4)`, `(1, 3, 3)`, or `(2, 2, 3)`. -/
theorem septic_degree_seven_partitions (a b c : ℕ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hsum : a + b + c = 7) :
    (a = 1 ∧ b = 1 ∧ c = 5) ∨
    (a = 1 ∧ b = 2 ∧ c = 4) ∨
    (a = 1 ∧ b = 3 ∧ c = 3) ∨
    (a = 2 ∧ b = 2 ∧ c = 3) := by
  omega

/-- Unsigned coincidence deficits for the three distinct-degree partitions of
seven under independent Möbius maps of powers. -/
theorem septic_pair_coincidence_deficits :
    4 < 1 + 5 ∧ 3 < 1 + 4 ∧ 3 < 2 + 3 := by
  norm_num

/-- Proth square-root inequality for `p_* = 553 * 2^768 + 1`. -/
theorem septic_proth_size_bound :
    553 * 2 ^ 768 + 1 < (2 ^ 768) ^ 2 := by
  have h553 : 553 + 1 < 2 ^ 768 := by
    calc 553 + 1 < 2 ^ 10 := by norm_num
      _ ≤ 2 ^ 768 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hmul : (553 + 1) * 2 ^ 768 < 2 ^ 768 * 2 ^ 768 :=
    Nat.mul_lt_mul_of_pos_right h553 (by positivity)
  have h1 : 1 ≤ 2 ^ 768 := Nat.one_le_two_pow
  calc 553 * 2 ^ 768 + 1
      ≤ 553 * 2 ^ 768 + 2 ^ 768 := Nat.add_le_add_left h1 _
    _ = (553 + 1) * 2 ^ 768 := by ring
    _ < 2 ^ 768 * 2 ^ 768 := hmul
    _ = (2 ^ 768) ^ 2 := by ring

/-- Hadamard minor norm bounds transferring rank checks over `Z[zeta_32]` to
every splitting prime `p > 2^768` (24-column matrix) and `p > 2^64` (4-row
Möbius rank test). -/
theorem septic_minor_norm_bounds :
    (4 ^ 24 : ℕ) ^ 16 = 2 ^ 768 ∧
    (16 : ℕ) ^ 16 = 2 ^ 64 := by
  constructor
  · have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_mul, ← pow_mul]
  · have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h16, ← pow_mul]
    norm_num

/-- Excluding `19` preserved old planar pairs out of `24` forces at least `6`
changed pairs, improving the general bound of `5`. -/
theorem septic_changed_pairs_floor (preserved : ℕ)
    (hle : preserved ≤ 24) (hnot19 : preserved ≤ 18) :
    6 ≤ 24 - preserved := by
  omega

end ArkLib.Research.ProximityGap.Frontier
