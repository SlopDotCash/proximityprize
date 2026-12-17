/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Direction capacity of a polynomial residual pair

This file proves the projective direction count used after the written exact
Reed–Solomon description of cubic-quartet edge errors. It does not formalize
that description, the projection census, or an MCA first-failure threshold.
-/

namespace ProximityGap.PrizePuncture
open Polynomial Finset

variable {K : Type*} [Field K] [DecidableEq K]

/-- A nonzero polynomial combination of two residual coordinates has at most
its degree many zeros on a finite set. The homogeneous coefficients include
the direction at infinity. -/
theorem direction_fiber_bound (P Q : K[X]) (S : Finset K) (a b : K) (h : ℕ)
    (hP : P.natDegree ≤ h) (hQ : Q.natDegree ≤ h)
    (hne : C a * P + C b * Q ≠ 0) :
    (S.filter fun x => a * P.eval x + b * Q.eval x = 0).card ≤ h := by
  classical
  let T := S.filter fun x => a * P.eval x + b * Q.eval x = 0
  have hd : (C a * P + C b * Q).natDegree ≤ h := by
    apply (natDegree_add_le ..).trans
    apply max_le
    · exact (natDegree_mul_le ..).trans (by simpa using hP)
    · exact (natDegree_mul_le ..).trans (by simpa using hQ)
  by_contra hn
  have hcard : (C a * P + C b * Q).natDegree < T.card :=
    lt_of_le_of_lt hd (Nat.lt_of_not_ge hn)
  apply hne
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T _ hcard
  intro x hx
  have he := (Finset.mem_filter.mp hx).2
  simpa using he

/-- Covering by r projective directions costs at most r times the residual
polynomial degree, provided no direction annihilates both rows identically. -/
theorem polynomial_direction_capacity (P Q : K[X]) (S : Finset K)
    (T : Finset (K × K)) (h : ℕ)
    (hP : P.natDegree ≤ h) (hQ : Q.natDegree ≤ h)
    (hne : ∀ z ∈ T, C z.1 * P + C z.2 * Q ≠ 0)
    (hcover : ∀ x ∈ S, ∃ z ∈ T, z.1 * P.eval x + z.2 * Q.eval x = 0) :
    S.card ≤ T.card * h := by
  classical
  let F := fun z : K × K => S.filter fun x => z.1 * P.eval x + z.2 * Q.eval x = 0
  have hs : S ⊆ T.biUnion F := by
    intro x hx
    obtain ⟨z,hz,he⟩ := hcover x hx
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hx,he⟩⟩
  calc
    S.card ≤ (T.biUnion F).card := card_le_card hs
    _ ≤ ∑ z ∈ T, (F z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ T, h := sum_le_sum fun z hz =>
      direction_fiber_bound P Q S z.1 z.2 h hP hQ (hne z hz)
    _ = T.card * h := by simp

/-- For the quarter-rate puncture degree ell - 2s - 1, two transverse
projective directions require at least 4s + 2 changed pair constraints. -/
theorem two_directions_require_four_s_plus_two (ell s : ℕ)
    (hmin : 2*s+1 ≤ ell) (hcap : ell ≤ 2*(ell-2*s-1)) :
    4*s+2 ≤ ell := by omega

/-- The analogous three-direction threshold is 3s + 2. -/
theorem three_directions_require_three_s_plus_two (ell s : ℕ)
    (hmin : 2*s+1 ≤ ell) (hcap : ell ≤ 3*(ell-2*s-1)) :
    3*s+2 ≤ ell := by omega

/-- Production arithmetic for the two-direction specialization. -/
theorem production_two_direction_distance (ell : ℕ)
    (hmin : 134217729 ≤ ell) (hcap : ell ≤ 2*(ell-134217728-1)) :
    268435458 ≤ ell := by omega

#print axioms direction_fiber_bound
#print axioms polynomial_direction_capacity
#print axioms two_directions_require_four_s_plus_two
#print axioms three_directions_require_three_s_plus_two
#print axioms production_two_direction_distance
end ProximityGap.PrizePuncture
