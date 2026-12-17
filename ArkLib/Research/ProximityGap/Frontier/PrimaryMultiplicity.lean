/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-!
# One second equation at smooth and singular points

When a primary equation contains a factor to exponent r below the
required multiplicity l, use the square of the cofactor times the
separant to exponent min r (l-r). The elementary order estimate
is uniform in the local order of the factor.
-/

namespace ProximityGap.PrimaryMultiplicity

/-- A simple factor gets the whole charge from the cofactor. At a multiple
point the separant supplies the possible shortfall. -/
theorem local_charge (l r e a : ℕ) (he : 1 ≤ e) (ht : l ≤ r * e + a) :
    2 * (l - r) ≤ e * (a * 2 + (e - 1) * min r (l - r)) := by
  by_cases h : e = 1
  · subst e
    simp only [Nat.mul_one, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at *
    omega
  have he' : 2 ≤ e := by omega
  have b : l - r ≤ a * 2 + (e - 1) * min r (l - r) := by
    rcases le_total r (l - r) with hr | hr
    · rw [min_eq_left hr, Nat.sub_mul, one_mul, Nat.mul_comm e r]
      omega
    · rw [min_eq_right hr]
      have := Nat.mul_le_mul_right (l - r) (show 1 ≤ e - 1 by omega)
      rw [one_mul] at this
      omega
  exact Nat.mul_le_mul he' b

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- Differentiation can lose at most one ideal power. -/
theorem lower (D : Derivation K R R) (I : Ideal R) (e : ℕ)
    {x : R} (hx : x ∈ I ^ e) : D x ∈ I ^ (e - 1) := by
  induction e generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_sub_cancel]
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ hu) ?_
      cases n with
      | zero => simp
      | succ n =>
        have h := ih hu
        rw [Nat.add_sub_cancel] at h
        rw [pow_succ']
        exact Ideal.mul_mem_mul hv h
    · intro u v hu hv
      rw [map_add]
      exact add_mem hu hv

/-- The same polynomial works for every local ideal and every attained
order. The passage from local order to intersection multiplicity is external. -/
theorem second_equation (D : Derivation K R R) (I : Ideal R)
    (l r e a : ℕ) {H Q : R} (he : 1 ≤ e) (ht : l ≤ r * e + a)
    (hH : H ∈ I ^ e) (hQ : Q ∈ I ^ a) :
    ∃ b : ℕ, Q ^ 2 * (D H) ^ min r (l - r) ∈ I ^ b ∧ 2 * (l - r) ≤ e * b := by
  refine ⟨_, ?_, local_charge l r e a he ht⟩
  rw [pow_add, pow_mul, pow_mul]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hQ _) (Ideal.pow_mem_pow (lower D I e hH) _)

#print axioms local_charge
#print axioms lower
#print axioms second_equation
end ProximityGap.PrimaryMultiplicity
