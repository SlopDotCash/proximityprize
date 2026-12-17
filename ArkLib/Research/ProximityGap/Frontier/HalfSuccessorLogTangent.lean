/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-! # Interpolation and residues for a logarithmic tangent

These are parts of the argument in half-successor-log-tangent.md.
The geometric input on contacts, degree estimates and the lifting of
the differential identity are proved in the written argument.
-/

set_option autoImplicit false
namespace ProximityGap.HalfSuccessorLogTangent
open Module

/-- A linear identity survives both the jet equations and the evaluation
on the graph. The bound on the latter is only needed on the jet kernel. -/
theorem two_stage {K V W E : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [AddCommGroup E] [Module K E]
    (jet : V →ₗ[K] W) (eval : LinearMap.ker jet →ₗ[K] E)
    {cols rows image : ℕ} (hc : cols ≤ finrank K V)
    (hr : finrank K (LinearMap.range jet) ≤ rows)
    (hi : finrank K (LinearMap.range eval) ≤ image)
    (h : rows + image < cols) :
    ∃ v : LinearMap.ker jet, v ≠ 0 ∧ eval v = 0 := by
  have h₁ := jet.finrank_range_add_finrank_ker
  have h₂ := eval.finrank_range_add_finrank_ker
  have hpos : 0 < finrank K (LinearMap.ker eval) := by omega
  let _ : Nontrivial (LinearMap.ker eval) := finrank_pos_iff.mp hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : LinearMap.ker eval)
  exact ⟨v.val, fun hzero => hv (Subtype.ext hzero), v.property⟩

/-- For odd outer degree at least seven even the fixed fibers overspend. -/
theorem fixed_only {s m : ℕ} (hs : 7 ≤ s) (hm : 3 ≤ m) :
    4*s*m + 4 + 3*m < (9*s+1)/2*m + 2 := by
  have h : 4*s + 4 ≤ (9*s+1)/2 := by omega
  have := Nat.mul_le_mul_right m h
  rw [Nat.add_mul] at this
  omega

/-- The coefficients of A and C are the unknowns. The highest coefficient
and two jets at each mark are the rows. The last term bounds the dimension
of the space of sections after removing their common zeros. -/
theorem surplus {s m ρ : ℕ} (h : s = 3 ∧ m = 89478485 ∨ s = 5 ∧ m = 53687091)
    (hr : ρ ≤ 2) :
    15*(1+2*(3*s)) + (14 + 5*s*m + (2^30 + 3*m - 2) + 1 - (10*s*m-1))
      < 15*(5*s+1) + (15-ρ)*(s+2) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The partial determinant lower bound and resultant upper bound exclude
the quintic and force the full z-degree in the cubic case. -/
theorem remaining_degree {s m d c : ℕ}
    (h : s = 3 ∧ m = 89478485 ∨ s = 5 ∧ m = 53687091)
    (cap : d ≤ 5*s) (critical : c ≤ 2*m-2)
    (partialDet : 2*m + 9*s*m ≤ 28 + 2*d*m)
    (height : d*m ≤ 2^30 + m + c + 28*d) :
    s = 3 ∧ m = 89478485 ∧ d = 15 ∧ 2*m ≤ c + 424 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The cancellation in W²/C leaves a rational coefficient of low height. -/
theorem quartic_height {m c common : ℕ}
    (hc : 2*m ≤ c + 424) (hg : 2*c ≤ common + 3) :
    4*m+14-common ≤ 865 := by omega

/-- On two unramified sheets the leading terms of the differential
equation at a moving zero force the velocity of that zero to vanish. -/
theorem opposite_sheets {K : Type*} [Field K] {a w r : K}
    (hfour : (4 : K) ≠ 0)
    (h₁ : a*w = 2*(w-r)) (h₂ : a*(-w) = 2*(-w-r)) : r = 0 := by
  apply (mul_eq_zero.mp (show 4*r = 0 by linear_combination h₁ + h₂)).resolve_left hfour

/-- No two different monomials of the branch-value polynomial can have
the same Euler weight in the given characteristic. -/
theorem distinct_weights {p i j u v : ℕ} (hp : 472000 + 58*2^30 < p)
    (hi : i ≤ 472000) (hu : u ≤ 472000) (hj : j ≤ 58) (hv : v ≤ 58)
    (he : (i + 2^30*j) % p = (u + 2^30*v) % p) :
    i = u ∧ j = v := by
  rw [Nat.mod_eq_of_lt (show i + 2^30*j < p by omega),
    Nat.mod_eq_of_lt (show u + 2^30*v < p by omega)] at he
  omega

/-- The two centers in the quarter-rate comparison cost their distinct
critical sites in addition to their ramification weights. -/
theorem outside_centers {m n c c₀ r b : ℕ}
    (hc : c₀ ≤ c) (hn : n = 4*m + 8)
    (budget : 9*m + r + b + c₀ ≤ 4*m + (n+m+c)) :
    r + b ≤ c - c₀ + 8 := by omega

#print axioms two_stage
#print axioms fixed_only
#print axioms surplus
#print axioms remaining_degree
#print axioms quartic_height
#print axioms opposite_sheets
#print axioms distinct_weights
#print axioms outside_centers

end ProximityGap.HalfSuccessorLogTangent
