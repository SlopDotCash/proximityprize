/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/

import ArkLib.Data.Polynomial.ResultantDegree
import Mathlib.Tactic.Ring

/-!
# Mixed slope equations at the second prime

A pair of slope equations of total value degrees 14 and 24 has
a slope resultant of value degree at most 108. On the common-factor
branch an upper bound on the resultant of the discarded coefficient
pays for the weighted site orders in the graph intersection.
-/

namespace ProximityGap.MixedSlopeBudget

open Finset Polynomial

/-- Keep the total value degree constraint when eliminating the slope. -/
theorem slope_degree {R : Type*} [CommRing R] (P Q : R[X][X]) {u v : ℕ}
    (hu : u ≤ 2) (hv : v ≤ 5)
    (hp : ∀ i ≤ u, i + (P.coeff i).natDegree ≤ 14)
    (hq : ∀ i ≤ v, i + (Q.coeff i).natDegree ≤ 24) :
    (resultant P Q u v).natDegree ≤ 108 := by
  apply (natDegree_resultant_le_of_coeff_add_le P Q u v 14 24 hp hq).trans
  have h : v * u + (5 - v) * u = 5 * u := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hv]
  have h' := Nat.mul_le_mul_left (5 - v) hu
  rw [Nat.mul_two] at h'
  rw [Nat.mul_comm u v]
  omega

/-- A factor of larger value degree forces the slope resultant to vanish. -/
theorem common_slope {R : Type*} [CommRing R] [IsDomain R] (P Q : R[X][X])
    (G : R[X]) {u v : ℕ} (hu : u ≤ 2) (hv : v ≤ 5)
    (hp : ∀ i ≤ u, i + (P.coeff i).natDegree ≤ 14)
    (hq : ∀ i ≤ v, i + (Q.coeff i).natDegree ≤ 24)
    (hG : 108 < G.natDegree) (hd : G ∣ resultant P Q u v) :
    resultant P Q u v = 0 := by
  by_contra h
  exact hG.not_ge ((natDegree_le_of_dvd hd h).trans (slope_degree P Q hu hv hp hq))

/-- Bound the loss from removing a slope cofactor. The input S is W - b*d
and L is an upper bound for that difference. The two sides separate
the negative and positive terms of the intersection to avoid truncation. -/
theorem graph_cost {I : Type*} (s : Finset I) (i u lam : I → ℕ)
    (m b beta w S L t : ℕ) (hbeta : beta ≤ 14) (hw : w ≤ 10*t + 1) (hS : S ≤ L)
    (hl : ∀ x ∈ s, lam x ≤ i x)
    (hres : ∑ x ∈ s, i x * u x ≤ b*w + beta*S) :
    2*b*beta*S + b^2*w + m*w + m * ∑ x ∈ s, u x * (i x + lam x) ≤
      2*m*(beta*S + b*w) + (∑ x ∈ s, u x * i x * (lam x + 1)) +
      ((m+b^2)*(10*t+1) + 28*b*L) := by
  have hsite : (∑ x ∈ s, u x * (i x + lam x)) ≤ 2 * ∑ x ∈ s, i x * u x := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    calc
      _ ≤ u x * (i x + i x) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (hl x hx) _)
      _ = _ := by ring
  have h₁ : m * (∑ x ∈ s, u x * (i x + lam x)) ≤ 2*m*(beta*S + b*w) := by
    apply (Nat.mul_le_mul_left m (hsite.trans (Nat.mul_le_mul_left 2 hres))).trans
    exact le_of_eq (by ring)
  have h₂ : 2*b*beta*S ≤ 28*b*L := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left (2*b) hbeta) hS).trans
    exact le_of_eq (by ring)
  have h₃ : b^2*w + m*w ≤ (m+b^2)*(10*t+1) := by
    rw [← add_mul, add_comm (b ^ 2)]
    exact Nat.mul_le_mul_left _ hw
  omega

#print axioms slope_degree
#print axioms common_slope
#print axioms graph_cost

end ProximityGap.MixedSlopeBudget
