/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Missed sites outside all rich heads

A stronger interpolation order on a common set of uncovered sites catches
sections with few misses there. Only a fraction of the resultant bound for
those sections is needed in the transverse price. The geometric estimates
and the creation of the auxiliary equation are separate inputs.
-/

set_option autoImplicit false

namespace ProximityGap.McaUncovered
open Finset

/-- A section with too few misses clears the weighted degree cutoff.
The variables t and L count the hits and the distinguished sites. -/
theorem catches {t L D r u misses hits deg : ℕ}
    (h : misses < D) (available : L ≤ hits + misses)
    (degree : deg < r * t + u * (L - D)) :
    deg < r * t + u * hits := by
  have hm := Nat.mul_le_mul_left u (show L - D ≤ hits by omega)
  omega

/-- Integrate finitely many lower bounds on the number of misses.
The terms of the sum may come from different auxiliary polynomials. -/
theorem weighted {ι κ : Type*} (S : Finset ι) (levels : Finset κ)
    (cost miss : ι → ℕ) (weight cutoff cap : κ → ℕ) (g E : ℕ)
    (base : ∀ x ∈ S, g + miss x ≤ cost x)
    (steps : ∀ x ∈ S,
      (∑ i ∈ levels, if cutoff i ≤ miss x then weight i else 0) ≤ miss x)
    (rare : ∀ i ∈ levels, (S.filter fun x => miss x < cutoff i).card ≤ cap i)
    (budget : ∑ x ∈ S, cost x ≤ E) :
    (g + ∑ i ∈ levels, weight i) * S.card ≤ E + ∑ i ∈ levels, weight i * cap i := by
  have hpoint : ∀ x ∈ S, g + ∑ i ∈ levels, weight i ≤
      cost x + ∑ i ∈ levels, if miss x < cutoff i then weight i else 0 := by
    intro x hx
    have eq : (∑ i ∈ levels, weight i) =
        (∑ i ∈ levels, if cutoff i ≤ miss x then weight i else 0) +
        ∑ i ∈ levels, if miss x < cutoff i then weight i else 0 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split_ifs <;> omega
    have := base x hx
    have := steps x hx
    omega
  have hsum := sum_le_sum hpoint
  rw [sum_const, smul_eq_mul, Nat.mul_comm S.card, sum_add_distrib, sum_comm] at hsum
  refine hsum.trans (Nat.add_le_add budget (sum_le_sum ?_))
  intro i hi
  rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (rare i hi)

/-- For a single auxiliary polynomial the cost of its resultant is
multiplied by D, while the population is multiplied by g + D. -/
theorem single {ι : Type*} (S : Finset ι) (cost miss : ι → ℕ) (g D E B : ℕ)
    (base : ∀ x ∈ S, g + miss x ≤ cost x)
    (rare : (S.filter fun x => miss x < D).card ≤ B)
    (budget : ∑ x ∈ S, cost x ≤ E) :
    (g + D) * S.card ≤ E + D * B := by
  have hw := weighted S ({()} : Finset Unit) cost miss (fun _ => D)
    (fun _ => D) (fun _ => B) g E base (by
      intro x _
      simp only [sum_singleton]
      split <;> omega) (fun _ _ => rare) budget
  simpa using hw

/-- Bilinear cancellation after extracting the active common factors. -/
theorem charge {s S v B M L a b : ℕ} (hs : S ≤ s) (hv : v ≤ B)
    (hm : M ≤ S) (hl : L ≤ v) (ha : B + v ≤ a) (hb : s - S ≤ b) :
    (s - M) * (B - L) + (v - L) * (S - M) + a * M + b * L ≤
      (s - S) * (B - v) + a * S + b * v := by
  have h₁ := Nat.mul_le_mul_right (S - M)
    (show B - L + (v - L) ≤ a by omega)
  have h₂ := Nat.mul_le_mul_right (v - L) hb
  have h₃ : s - M = (s - S) + (S - M) := by omega
  have h₄ : B - L = (B - v) + (v - L) := by omega
  have h₅ : a * S = a * M + a * (S - M) := by
    rw [← Nat.left_distrib, Nat.add_sub_of_le hm]
  have h₆ : b * v = b * L + b * (v - L) := by
    rw [← Nat.left_distrib, Nat.add_sub_of_le hl]
  rw [h₃, Nat.add_mul, Nat.mul_comm (S - M), h₅, h₆]
  rw [Nat.add_mul] at h₁
  have h₇ := congrArg (fun z => (s - S) * z) h₄
  rw [Nat.mul_add] at h₇
  omega

#print axioms catches
#print axioms weighted
#print axioms single
#print axioms charge

end ProximityGap.McaUncovered
