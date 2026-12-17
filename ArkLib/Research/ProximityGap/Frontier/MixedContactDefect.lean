/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import ArkLib.ToMathlib.Polynomial.RootMultiplicity

/-!
# Integer contact losses for mixed jet partials

In the backward chart, changing one of the differentiated coordinates
to the last free coordinate consumes one of at most h / 5 copies there.
Track how much the last partial can lose, including the observed
remainder mod five. The polynomial argument here starts at the termwise
chart expansion and ends at an inequality summed over the marked roots.
-/

namespace ProximityGap.MixedContactDefect

open Finset Polynomial

/-- Rounding loss on the last-slot derivative of order q. -/
def defect (q g : ℕ) : ℕ := g - 5 * min q (g / 5)

/-- If a mixed derivative uses slots 1 through 4, each replacement by
a derivative in the last free coordinate has cost 4, 3, 2 or 1. -/
theorem mixed {g h b₁ b₂ b₃ b₄ : ℕ} (le : g ≤ h)
    (room : 5 * (b₁ + b₂ + b₃ + b₄) ≤ h) :
    let r := h - (4*b₁ + 3*b₂ + 2*b₃ + b₄)
    g / 5 + min 1 (g % 5) ≤ r ∧
    2*(g / 5) + min 2 (g % 5) ≤ r + b₁ ∧
    3*(g / 5) + min 3 (g % 5) ≤ r + 2*b₁ + b₂ ∧
    4*(g / 5) + min 4 (g % 5) ≤ r + 3*b₁ + 2*b₂ + b₃ := by
  dsimp
  omega

/-- The exact worst local loss at the highest slot. -/
theorem last {g q h b : ℕ} (le : g ≤ h) (room : 5 * b ≤ h) (degree : b ≤ q) :
    g - min q (g / 5) ≤ h - b := by
  omega

/-- A sum of the surviving terms after specialization to a hit is
divisible by the same power as the least term. -/
theorem expansion {R ι : Type*} [CommRing R] (I : Finset ι) (T : R) (g q : ℕ)
    (h b : ι → ℕ) (c : ι → R) (le : ∀ i ∈ I, g ≤ h i)
    (room : ∀ i ∈ I, 5 * b i ≤ h i) (degree : ∀ i ∈ I, b i ≤ q) :
    T ^ (g - min q (g / 5)) ∣ ∑ i ∈ I, T ^ (h i - b i) * c i := by
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_left (pow_dvd_pow T (last (le i hi) (room i hi) (degree i hi))) _

/-- Turning local root orders into a simultaneous remainder budget. -/
theorem budget {ι : Type*} (I : Finset ι) (g ord : ι → ℕ) (q D Δ E : ℕ)
    (hit : ∑ i ∈ I, g i = Δ + E)
    (localBound : ∀ i ∈ I, g i - min q (g i / 5) ≤ ord i)
    (degree : (∑ i ∈ I, ord i) + q * D ≤ Δ) :
    (∑ i ∈ I, defect q (g i)) + 5 * (q * D) + 4 * E ≤ Δ := by
  have point (i : ι) (hi : i ∈ I) :
      defect q (g i) + 4 * g i ≤ 5 * ord i := by
    have h := localBound i hi
    unfold defect
    omega
  have h := sum_le_sum point
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hit] at h
  omega

/-- The polynomial degree version for a nonzero leading partial. -/
theorem polynomial {F : Type*} [Field F] (I : Finset F) (g : F → ℕ)
    (q D Δ E : ℕ) (P : F[X]) (nz : P ≠ 0)
    (hit : ∑ a ∈ I, g a = Δ + E)
    (localBound : ∀ a ∈ I, (X - C a) ^ (g a - min q (g a / 5)) ∣ P)
    (degree : P.natDegree + q * D ≤ Δ) :
    (∑ a ∈ I, defect q (g a)) + 5 * (q * D) + 4 * E ≤ Δ := by
  classical
  apply budget I g (fun a => P.rootMultiplicity a) q D Δ E hit
  · exact fun a ha => (le_rootMultiplicity_iff nz).mpr (localBound a ha)
  · exact le_trans (Nat.add_le_add_right (sum_rootMultiplicity_le_natDegree (W := P) I) _) degree

/-- At least this many hits have contact exactly 5q, for q positive. -/
theorem exact_hits {ι : Type*} (I : Finset ι) (g : ι → ℕ) {q : ℕ}
    (hq : 1 ≤ q) (D Δ E : ℕ) (hit : ∑ i ∈ I, g i = Δ + E)
    (bound : (∑ i ∈ I, defect q (g i)) + 5 * (q * D) + 4 * E ≤ Δ) :
    6 * (q * D) + 5 * E ≤ Δ + (q - 1) * I.card + (I.filter fun i => g i = 5*q).card := by
  have point (i : ι) (_ : i ∈ I) :
      g i ≤ 5 * (q - 1) + 6 * defect q (g i) + 5 * (if g i = 5*q then 1 else 0) := by
    unfold defect
    split <;> omega
  have h := sum_le_sum point
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_boole, Nat.cast_id, hit] at h
  rw [Nat.mul_comm I.card, Nat.mul_assoc] at h
  omega

/-- Count roots at missed sites as well. Here D denotes the discounted
cost of the last slot and m is the charge from misses. -/
theorem marked {ι : Type*} (I : Finset ι) (g ord : ι → ℕ)
    (q D Δ E m : ℕ) (hq : 1 ≤ q)
    (hit : ∑ i ∈ I, g i = Δ + E)
    (localBound : ∀ i ∈ I, g i - min q (g i / 5) ≤ ord i)
    (degree : (∑ i ∈ I, ord i) + q * D + m ≤ Δ) :
    q * D + E + m ≤ (q - 1) * I.card + (I.filter fun i => 5*q ≤ g i).card ∧
    5 * (q * D) + 4 * E + 5 * m ≤ Δ := by
  have step (i : ι) (hi : i ∈ I) :
      g i ≤ ord i + (q - 1) + (if 5*q ≤ g i then 1 else 0) := by
    have h := localBound i hi
    split <;> omega
  have ht := sum_le_sum step
  simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id, hit] at ht
  rw [Nat.mul_comm I.card] at ht
  have coeff (i : ι) (hi : i ∈ I) : 4 * g i ≤ 5 * ord i := by
    have h := localBound i hi
    omega
  have h := sum_le_sum coeff
  rw [← mul_sum, ← mul_sum, hit] at h
  omega

/-- The nonpositive dimension comparison for one assignment of two
local orders, with r marked high sites and x high sites outside them. -/
def NoGain (r x : ℕ) : Prop :=
  37575647504466863 * r ≤ 5451681212297025045956808 + 71624202609528913 * x

/-- The linear and quadratic cases cannot survive one missed root
per high miss. The cubic case cannot survive two. -/
theorem obstruction {r x : ℕ} (no : NoGain r x) (hits : r ≤ 722000000) :
    r < 444752331 + x ∧ r < 306137792 + 2 * x := by
  unfold NoGain at no
  omega

/-- Convert the two improvements of the layer spacing into a cubic
height restriction. Each improvement is supplied as a threshold test. -/
theorem cubic {r x E Δ : ℕ} (no : NoGain r x)
    (excess : 139525071 ≤ E)
    (hits : 3 * 536870907 + E + x ≤ 2 * 722000000 + r)
    (height : 5 * (3 * 536870907) + 4 * E + 5 * x ≤ Δ)
    (one : 9499842504 ≤ Δ → 142288573 ≤ E)
    (two : 9526145382 ≤ Δ → 142420858 ≤ E) :
    180931485 ≤ x ∧ 670896549 ≤ r + x ∧ 9527404462 ≤ Δ := by
  unfold NoGain at no
  have hj : 9499842504 ≤ Δ := by omega
  have hk := one hj
  have hl : 9526145382 ≤ Δ := by omega
  have hm := two hl
  omega

#print axioms marked
#print axioms obstruction
#print axioms cubic
#print axioms mixed
#print axioms last
#print axioms expansion
#print axioms budget
#print axioms polynomial
#print axioms exact_hits

end ProximityGap.MixedContactDefect
