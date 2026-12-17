/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Linear obstructions to lifting marked agreements

The two-column test, dimension lower bound, slot pairing and characteristic
test of mca-forced-lift.md. Geometric realizations of the input data are
separate written arguments.
-/

set_option autoImplicit false

namespace ProximityGap.McaForcedLift

variable {K : Type*} [Field K]

/-- Two extra sites in a third fold kill both patch differences if the
locator determinant survives. The two coefficients include the nonzero
coordinates of that fold. -/
theorem kill_columns {a b c d u v : K} (h : a*d-b*c ≠ 0)
    (h₁ : a*u+b*v = 0) (h₂ : c*u+d*v = 0) : u = 0 ∧ v = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*d-b*c)*u = 0 by
      linear_combination d*h₁ - b*h₂)).resolve_left h
  · apply (mul_eq_zero.mp (show (a*d-b*c)*v = 0 by
      linear_combination a*h₂ - c*h₁)).resolve_left h

/-- A global forcing test on two rows modulo a code of codimension N.
Each of h marks retains g check coordinates. -/
theorem dimension {N h g : ℕ}
    (f : (Fin (2*N) → K) →ₗ[K] (Fin h × Fin g → K))
    (hf : Function.Injective f) : 2*N ≤ h*g := by
  simpa only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hf

/-- Two slots at distance M cannot lie in one group of length at most M. -/
theorem different_groups {M i : ℕ} (group : ℕ → ℕ)
    (len : ∀ a b, a ≤ b → group a = group b → b-a < M) :
    group i ≠ group (i+M) := by
  intro he
  have := len i (i+M) (by omega) he
  omega

/-- A local incidence equation after rescaling the A and B labels.
The index of the last C label can be reduced at the endpoint. -/
def Edge (A B C : ℕ → K) (i j l : ℕ) : Prop :=
  C l = A i + B j

theorem add_edge {A B C : ℕ → K} {i j l : ℕ}
    (h₀ : Edge A B C 0 0 0) (h₁ : Edge A B C i 0 i)
    (h₂ : Edge A B C 0 j j) (h₃ : Edge A B C i j l) :
    C l - C 0 = (C i - C 0) + (C j - C 0) := by
  unfold Edge at *
  linear_combination h₀ - h₁ - h₂ + h₃

/-- Only the binary prefixes need equations. The set need not contain
all natural numbers below its maximum. -/
theorem prefix_value {A B C : ℕ → K} {S : Set ℕ}
    (hz : Edge A B C 0 0 0) (ho : Edge A B C 0 1 1)
    (steps : ∀ i, i ∈ S → 2 ≤ i →
      i/2 ∈ S ∧ Edge A B C (i/2) 0 (i/2) ∧ Edge A B C 0 (i/2) (i/2) ∧
      Edge A B C (i/2) (i/2) (2*(i/2)) ∧
      (i % 2 = 1 → Edge A B C (2*(i/2)) 0 (2*(i/2)) ∧ Edge A B C (2*(i/2)) 1 i))
    (n : ℕ) (hn : n ∈ S) : C n - C 0 = (n : K) * (C 1 - C 0) := by
  induction n using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : 2 ≤ i
    · obtain ⟨hs, hu, hv, hd, hw⟩ := steps i hn hi
      have half := ih (i/2) (by omega) hs
      have dbl := add_edge hz hu hv hd
      by_cases odd : i % 2 = 1
      · obtain ⟨hl, hr⟩ := hw odd
        have he := add_edge hz hl ho hr
        have hc : (i : K) = 2 * ((i/2 : ℕ) : K) + 1 := by
          simpa using congrArg (fun j : ℕ => (j : K)) (show i = 2 * (i/2) + 1 by omega)
        rw [hc]
        linear_combination he + dbl + 2 * half
      · have eq : 2 * (i/2) = i := by omega
        have hc : (i : K) = 2 * ((i/2 : ℕ) : K) := by
          simpa using congrArg (fun j : ℕ => (j : K)) eq.symm
        rw [eq] at dbl
        rw [hc]
        linear_combination dbl + 2 * half
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp

/-- A closed addition chain with two distinct initial labels
forces the represented integer to vanish in the field. -/
theorem characteristic {C : ℕ → K} {p : ℕ} (h : C 1 ≠ C 0)
    (he : C p = C 0) (hv : C p - C 0 = (p : K) * (C 1 - C 0)) :
    (p : K) = 0 := by
  rw [he, sub_self] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_right (sub_ne_zero.mpr h)

#print axioms kill_columns
#print axioms dimension
#print axioms different_groups
#print axioms add_edge
#print axioms prefix_value
#print axioms characteristic

end ProximityGap.McaForcedLift
