/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Shortening a relation by restricting to misses

An obstruction at a high total degree propagates to smaller supports.
The reduction stops on affine families. We combine the two population
estimates and check the polynomial degree argument used to rule out
low-degree linear tests on projected checks.
-/

set_option autoImplicit false
namespace ProximityGap.McaJointMoments
open Finset Polynomial

/-- Count the incidences of the nonempty miss classes. -/
theorem sparse {I G : Type*} (s : Finset I) (g : Finset G)
    (m : G → Finset I) (e l : ℕ) (hg : g.Nonempty) (size : l ≤ g.card)
    (count : (∑ x ∈ g, (m x).card) ≤ e * s.card) :
    ∃ x ∈ g, l * (m x).card ≤ e * s.card := by
  obtain ⟨x, hx, hmin⟩ := exists_min_image g (fun y => (m y).card) hg
  refine ⟨x, hx, le_trans (Nat.mul_le_mul_right _ size) (le_trans ?_ count)⟩
  simpa using sum_le_sum (s := g) (fun y hy => hmin y hy)

/-- Repeated selection of a nonempty smaller support must reach a
terminal configuration if the count drops below one. -/
theorem compress {I : Type*} (R : ℕ → Finset I → Prop) (m l e : ℕ)
    (nz : ∀ i s, R i s → s.Nonempty)
    (step : ∀ i s, R (i + 1) s → ∃ t, R i t ∧ l * t.card ≤ e * s.card)
    (s : Finset I) (start : R m s) :
    l ^ m ≤ e ^ m * s.card := by
  induction m generalizing s with
  | zero =>
    simpa using (show 1 ≤ s.card from card_pos.mpr (nz 0 s start))
  | succ i ih =>
    obtain ⟨t, ht, hle⟩ := step i s start
    calc
      l ^ (i + 1) = l * l ^ i := pow_succ' _ _
      _ ≤ l * (e ^ i * t.card) := Nat.mul_le_mul_left _ (ih t ht)
      _ = e ^ i * (l * t.card) := by ring
      _ ≤ e ^ i * (e * s.card) := Nat.mul_le_mul_left _ hle
      _ = _ := by rw [pow_succ, mul_assoc]

/-- Apply the separate dimension bounds to the labels left over and
to a bounded sample of removed affine lines. -/
theorem combine {M a b u v w n c L : ℕ} (hv : 0 < v) (hu : 0 < u)
    (split : M ≤ a + c * b) (residual : u * a ≤ w)
    (lines : v * min b L ≤ n) (sample : n < v * L)
    (budget : v * w + u * c * n < u * v * M) : False := by
  have hb : b < L := by
    by_contra! hh
    rw [min_eq_right hh] at lines
    omega
  rw [min_eq_left hb.le] at lines
  have h₁ := Nat.mul_le_mul_left (u * v) split
  have h₂ := Nat.mul_le_mul_left v residual
  have h₃ := Nat.mul_le_mul_left (u * c) lines
  have hp : 0 < u * v := Nat.mul_pos hu hv
  nlinarith only [h₁, h₂, h₃, budget, hp]

/-- After the substitution V = U + tW, invariance along V makes the
pairing divisible by the b-th power of the parameter t. -/
theorem invariant {K : Type*} [Field K] (p q : K[X]) (b : ℕ)
    (small : p.natDegree < b) (line : p = (-X) ^ b * q) : p = 0 := by
  by_contra hn
  have div : X ^ b ∣ p := by
    rw [line, neg_pow, mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have := natDegree_le_of_dvd div hn
  rw [natDegree_X_pow] at this
  omega

end ProximityGap.McaJointMoments

#print axioms ProximityGap.McaJointMoments.sparse
#print axioms ProximityGap.McaJointMoments.compress
#print axioms ProximityGap.McaJointMoments.combine
#print axioms ProximityGap.McaJointMoments.invariant
