/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Shortening a pencil along a rational map and counting split fibers

These lemmas verify the fixed-point incidence estimate, the ramification
comparison for tuples, the numerical inequalities and the transfer of
one extra site. The construction of the covers and the interpolation
and Wronskian estimates are external.
-/

set_option autoImplicit false
namespace ProximityGap.McaThreeSheets
open Finset

/-- Count incidences between ordered fixed pairs and possible images of
a moved pair. A conjugate gives the same lower bound for each image. -/
theorem fixedPairs {X Y : Type*} (P : Finset X) (Q : Finset Y)
    (R : X → Y → Prop) [∀ x y, Decidable (R x y)] {f d : ℕ}
    (small : ∀ x ∈ P, (Q.filter (R x)).card ≤ 7 * d)
    (many : ∀ y ∈ Q, f * (f - 1) ≤ (P.filter fun x => R x y).card) :
    Q.card * (f * (f - 1)) ≤ P.card * (7 * d) := by
  calc
    _ = ∑ _y ∈ Q, f * (f - 1) := by simp
    _ ≤ ∑ y ∈ Q, (P.filter fun x => R x y).card := sum_le_sum many
    _ = ∑ x ∈ P, (Q.filter (R x)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ P, 7 * d := sum_le_sum small
    _ = _ := by simp

/-- Remove the common sheet degree from the incidence estimate. -/
theorem cancelDegree {a d f : ℕ} (pos : 0 < d)
    (count : (d * a) * (f * (f - 1)) ≤ d * (d - 1) * (7 * d)) :
    a * (f * (f - 1)) ≤ d * (d - 1) * 7 := by
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith only [count]

/-- A moved tuple has at least one moved coordinate. Each coordinate
projection has equally sized fibers. -/
theorem tripleIndex {d a b c z : ℕ}
    (ca : a ≤ d * z) (cb : b ≤ d * z) (cc : c ≤ d * z) :
    a + b + c ≤ 3 * (d * z) := by omega

/-- For each nonidentity power, even moving every pair costs at
most ten ninths of the normalized one-coordinate cost. -/
theorem pairIndex {a d f b : ℕ} (frac : 10 * f ≤ d)
    (moved : b ≤ d * a) : 9 * b ≤ 10 * ((d - f) * a) := by
  have h : 9 * d ≤ 10 * (d - f) := by omega
  nlinarith only [Nat.mul_le_mul_left 9 moved, Nat.mul_le_mul_right a h]

/-- Every nonidentity permutation fixes few sheets when no two-point
stabilizer has a large orbit and all nontrivial suborbits are large. -/
theorem smallFixed {a d f : ℕ} (big : 9000 ≤ d) (orb : d ≤ 4 * a)
    (count : a * (f * (f - 1)) ≤ d * (d - 1) * 7) : 10 * f ≤ d := by
  have h : f * (f - 1) ≤ (d - 1) * 28 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
    nlinarith only [count, Nat.mul_le_mul_right (d - 1) orb]
  by_contra! hn
  have hm := Nat.mul_le_mul (show d ≤ 10 * f by omega) (show 281 ≤ f - 1 by omega)
  nlinarith only [hm, h, big, show d - 1 ≤ d by omega]

private abbrev n : ℕ := 1073741824

/-- Pair rectangle with subdegree at most one quarter, or small degree. -/
theorem pairRoom {d a N : ℕ} (small : d ≤ 36717)
    (sub : a ≤ d) (cases' : d ≤ 9000 ∨ 4 * a ≤ d)
    (bound : 50 * (N * d) ≤ 2 * n + 50 * 2399 * a) :
    1000 * (N * d) ≤ 61 * n := by unfold n at *; omega

/-- Riemann–Hurwitz after the fixed-point estimate, including the boundary. -/
theorem pairEuler {d a I E : ℕ} (big : 9000 ≤ d)
    (index : 9 * I ≤ 10 * ((2 * d - 2) * a)) (logCost : E + 2 * d * a ≤ I + 4 * a) :
    4 * E ≤ d * a := by
  have t := Nat.mul_le_mul_right a big
  have u := Nat.mul_le_mul_right a (show 2 * d - 2 ≤ 2 * d by omega)
  nlinarith only [t, u, index, logCost]

/-- Pair box with a small logarithmic Euler characteristic. -/
theorem eulerRoom {d N : ℕ} (small : d ≤ 36717)
    (bound : 400 * (N * d) ≤ 16 * n + 50 * 2399 * d) :
    1000 * (N * d) ≤ 61 * n := by unfold n at *; omega

/-- Eight choices per coordinate, including zero. The logarithmic genus
cost is twice the dimension minus two. -/
theorem tripleRoom {d N : ℕ} (small : d ≤ 12239)
    (bound : 511 * (N * d) ≤ 21 * n + 511 * 1020 * d) :
    1000 * (N * d) ≤ 61 * n := by unfold n at *; omega

/-- The last divisor requires the derivative interpolation estimate. -/
theorem largeTriple {N : ℕ}
    (bound : 511 * (N * 36717) ≤ 21 * n + 511 * 1020 * 36717) :
    N ≤ 2221 := by unfold n at *; omega

/-- The derivative count has a positive constant term for every degree. -/
theorem jetSurplus {N D : ℕ} (size : N ≤ 2221) :
    N * 43843507086 < D * 104039312 + 96 * 457 * 2234768003 := by omega

/-- Bounds for the finite Taylor tests at up to four cuts. -/
theorem jetCapacity {N : ℕ} (size : N ≤ 2221) :
    1536 + 162 * 1536 * (10 * N * 1536) ^ 4 < 2 ^ 119 := by
  have cap := Nat.pow_le_pow_left (show 10 * N * 1536 ≤ 10 * 2221 * 1536 by omega) 4
  omega

/-- The gap after quotienting is strictly larger than a quarter. -/
theorem shortGap {N j d : ℕ}
    (size : 1000 * (N * d) ≤ 61 * n) (gap : n < 64 * ((j + 1) * d)) :
    125 * N < 488 * (j + 1) := by
  by_contra! h
  have bad := Nat.mul_le_mul_right d h
  nlinarith only [size, gap, bad]

/-- Multiplicity 64 and 129 successive ordinate exponents suffice
uniformly in the shortened dimension. -/
theorem surplus {j N : ℕ} (gap : 125 * N < 488 * (j + 1)) :
    65537 * 2080 * N < 65409 * 129 * 64 * (j + 1) := by omega

/-- Capacity of the collection of factor sections at all grid sizes. -/
theorem capacity {N : ℕ} (size : N ≤ 1073741824) :
    65536 + 128 * N + 65536 * 128 * (2 + 2 * (2 * N + 1) * N) < 2 ^ 90 := by
  have a := Nat.mul_le_mul (show 2 * N + 1 ≤ 2 * 1073741824 + 1 by omega) size
  rw [mul_assoc 2 (2 * N + 1) N]
  omega

/-- The extra common site fits below the message degree bound exactly
when the last packet has spare exponents. -/
theorem enlarge {z d j k δ : ℕ} (room : δ + 1 < d)
    (size : k + δ = z + (j + 1) * d) : z + 1 + j * d < k := by
  rw [add_mul, one_mul] at size
  omega

#print axioms fixedPairs
#print axioms cancelDegree
#print axioms tripleIndex
#print axioms pairIndex
#print axioms smallFixed
#print axioms pairRoom
#print axioms pairEuler
#print axioms eulerRoom
#print axioms tripleRoom
#print axioms largeTriple
#print axioms jetSurplus
#print axioms jetCapacity
#print axioms shortGap
#print axioms surplus
#print axioms capacity
#print axioms enlarge

end ProximityGap.McaThreeSheets
