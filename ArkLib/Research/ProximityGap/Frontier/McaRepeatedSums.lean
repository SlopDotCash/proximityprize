/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.Polynomial.FiniteDomainQuotient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Eliminating the shared label in two repeated sums of agreement sets

Use the shared label as parameter origin. Write q for its residue and w for
the direction. Two products of error locators agree for each repetition.
The congruences are the two resulting quadratics after substitution of the
residues. See `docs/research/proximity-gap/mca-repeated-sums.md`.
-/

namespace ProximityGap.McaRepeatedSums

open Polynomial

variable {F : Type*} [Field F]

/-- If two errors give the same product as two others, their four residue
congruences give a quadratic congruence. The signs of the four residues
can all be reversed. -/
theorem product_congruence {R : Type*} [CommRing R]
    (D A B E G p q r s a b c d : R) (hab : A * B = E * G)
    (ha : D ∣ A * p - a) (hb : D ∣ B * q - b)
    (hc : D ∣ E * r - c) (hd : D ∣ G * s - d) :
    D ∣ c * d * (p * q) - a * b * (r * s) := by
  have h₁ : D ∣ A * B * (p * q) - a * b := by
    convert dvd_add (dvd_mul_of_dvd_left ha (B * q)) (dvd_mul_of_dvd_right hb a) using 1
    ring
  have h₂ : D ∣ E * G * (r * s) - c * d := by
    convert dvd_add (dvd_mul_of_dvd_left hc (G * s)) (dvd_mul_of_dvd_right hd c) using 1
    ring
  rw [hab] at h₁
  convert dvd_sub (dvd_mul_of_dvd_left h₁ (r * s)) (dvd_mul_of_dvd_left h₂ (p * q)) using 1
  ring

/-- Degree bound for either coefficient after eliminating the square of w. -/
private theorem coefficient_degree {g : ℕ} {U V x y : F[X]} (c f : F)
    (hu : U.natDegree ≤ 2 * g) (hv : V.natDegree ≤ 2 * g)
    (hx : x.natDegree ≤ g) (hy : y.natDegree ≤ g) :
    (C f * y * U - C c * x * V).natDegree ≤ 3 * g := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have := (natDegree_C_mul_le f y).trans hy
    omega
  · refine natDegree_mul_le.trans ?_
    have := (natDegree_C_mul_le c x).trans hx
    omega

/-- The two repetitions give a nonzero relation of degree at most 3g or
a constant quadratic times a product of two cofactors. The quadratic is
nonzero since the coefficient of the final square is -c. -/
theorem eliminate {g : ℕ} (D q w s x y U V : F[X]) (j l a b c f : F)
    (hj : j ≠ l) (hc : c ≠ 0) (hf : f ≠ 0)
    (cop : IsCoprime D q) (ys : y ≠ 0)
    (hs : s.natDegree ≤ g) (hx : x.natDegree ≤ g) (hy : y.natDegree ≤ g)
    (hu : U.natDegree ≤ 2 * g) (hv : V.natDegree ≤ 2 * g)
    (first : D ∣ U * (q * (q + C j * w)) -
      s * x * (q ^ 2 + C a * q * w + C c * w ^ 2))
    (second : D ∣ V * (q * (q + C l * w)) -
      s * y * (q ^ 2 + C b * q * w + C f * w ^ 2)) :
    (∃ A B : F[X], A.natDegree ≤ 3 * g ∧ B.natDegree ≤ 3 * g ∧
      (A ≠ 0 ∨ B ≠ 0) ∧ D ∣ A * q + B * w) ∨
    (∃ t : F, U = C t * (s * x) ∧ c ≠ 0 ∧
      D ∣ s * x * (C (t - 1) * q ^ 2 + C (j * t - a) * q * w - C c * w ^ 2)) := by
  let A := C f * y * (U - s * x) - C c * x * (V - s * y)
  let B := C f * y * (C j * U - C a * (s * x)) -
    C c * x * (C l * V - C b * (s * y))
  have dv : D ∣ A * q + B * w := by
    apply cop.dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_right first (C f * y))
      (dvd_mul_of_dvd_right second (C c * x)) using 1
    unfold A B
    ring
  by_cases nz : A ≠ 0 ∨ B ≠ 0
  · left
    have dsx : (s * x).natDegree ≤ 2 * g := natDegree_mul_le.trans (by omega)
    have dsy : (s * y).natDegree ≤ 2 * g := natDegree_mul_le.trans (by omega)
    refine ⟨A, B, coefficient_degree c f ?_ ?_ hx hy,
      coefficient_degree c f ?_ ?_ hx hy, nz, dv⟩
    · exact (natDegree_sub_le _ _).trans (max_le hu dsx)
    · exact (natDegree_sub_le _ _).trans (max_le hv dsy)
    · exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hu)
        ((natDegree_C_mul_le _ _).trans dsx))
    · exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hv)
        ((natDegree_C_mul_le _ _).trans dsy))
  right
  push Not at nz
  let t := (f * (a - l) - c * (b - l)) / (f * (j - l))
  have te : f * (j - l) * t = f * (a - l) - c * (b - l) :=
    mul_div_cancel₀ _ (mul_ne_zero hf (sub_ne_zero.mpr hj))
  have eq : U = C t * (s * x) := by
    apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr
      (mul_ne_zero hf (sub_ne_zero.mpr hj))) ys)
    obtain ⟨hA, hB⟩ := nz
    unfold A at hA
    unfold B at hB
    have ht := congrArg (C : F →+* F[X]) te
    simp only [map_mul, map_sub] at ht ⊢
    linear_combination hB - C l * hA - y * s * x * ht
  refine ⟨t, eq, hc, ?_⟩
  rw [eq] at first
  convert first using 1
  simp only [map_sub, map_one, map_mul]
  ring

#print axioms product_congruence
#print axioms eliminate

end ProximityGap.McaRepeatedSums
