/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Iterating a rotation with bounded change of coordinates

The matrix height is subadditive. A packing argument for three
translates controls sums of two moderately large heights.
-/

set_option autoImplicit false
namespace ProximityGap.ListMovingRotations

/-- If two heights just above the cutoff always combine to give
a small height, subadditivity and the unit step give a uniform bound. -/
theorem bounded_iterates (H : ℕ → ℕ) (b : ℕ)
    (zero : H 0 = 0) (one : H 1 ≤ b)
    (add : ∀ i j, H (i + j) ≤ H i + H j)
    (prev : ∀ i, H i ≤ H (i + 1) + H 1)
    (pair : ∀ i j, b < H i → H i ≤ 2 * b → b < H j → H j ≤ 2 * b →
      H (i + j) ≤ b) (n : ℕ) : H n ≤ 2*b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 1
    · interval_cases n <;> omega
    let i := n/2
    let j := n-i
    have hi := ih i (by unfold i; omega)
    have hj := ih j (by unfold j i; omega)
    have decomp : n = i+j := by unfold j i; omega
    have near : j = i ∨ j = i+1 := by unfold j i; omega
    by_cases a : H i ≤ b
    · by_cases c : H j ≤ b
      · have := add i j
        rw [decomp]
        omega
      · have h := pair j j (by omega) hj (by omega) hj
        have h' : n+1 = j+j := by
          have hne : j ≠ i := by
            intro he
            rw [he] at c
            contradiction
          omega
        have := prev n
        rw [← h'] at h
        omega
    · by_cases c : H j ≤ b
      · have h := pair i i (by omega) hi (by omega) hi
        have h' : n = i+i+1 := by
          have hne : j ≠ i := by
            intro he
            rw [he] at c
            contradiction
          omega
        rw [h']
        have := add (i+i) 1
        omega
      · have := pair i j (by omega) hi (by omega) hj
        rw [decomp]
        omega

/-- Three families of 118 blocks, with at most two exceptional
intersections per pair of translates, cannot fit in the grid when
all other intersections have the indicated height bounds. -/
theorem three_translate_cap (u v w : ℕ)
    (hu : u ≤ 2 * (2 ^ 22 + 1 - 253) + 14 * 253 * 118 ^ 2)
    (hv : v ≤ 2 * (2 ^ 22 + 1 - 253) + 14 * 253 * 118 ^ 2)
    (hw : w ≤ 2 * (2 ^ 22 + 1 - 253) + 26 * 253 * 118 ^ 2)
    (fits : 3 * 118 * (2 ^ 22 + 1 - 253) ≤ 2 ^ 30 + u + v + w) : False := by
  omega

/-- Pairwise intersections of the supports of distinct transported
targets bound their total number via the incidence second moment. -/
theorem orbit_cap (k : ℕ) (hk : 0 < k)
    (second : (k * (2 ^ 22 + 1 - 253)) ^ 2 ≤
      2 ^ 30 * (k * (2 ^ 22 + 1 - 253) + k * (k - 1) * (14 * 253))) : k ≤ 326 := by
  have h : (k:ℤ) * (2^22+1-253)^2 ≤
      2^30*((2^22+1-253) + ((k:ℤ)-1)*(14*253)) := by
    have h' : ((k:ℤ)*(2^22+1-253))^2 ≤
        2^30*((k:ℤ)*(2^22+1-253) + k*((k:ℤ)-1)*(14*253)) := by
      zify [hk] at second
      norm_num at second ⊢
      exact second
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℤ) by omega)
    nlinarith only [h']
  norm_num at h
  omega

/-- The incidence bound is below 512. Every cycle of a permutation
of dyadic order on this many objects has length dividing 256. -/
theorem dyadic_period (d : ℕ) (h : d ∣ 2 ^ 30) (hd : d ≤ 326) : d ∣ 256 := by
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp h
  have hj : j ≤ 8 := by
    by_contra! hj
    have h' := Nat.pow_le_pow_right (n := 2) (by decide) (show 9 ≤ j by omega)
    omega
  exact pow_dvd_pow 2 hj

#print axioms bounded_iterates
#print axioms three_translate_cap
#print axioms orbit_cap
#print axioms dyadic_period
end ProximityGap.ListMovingRotations
