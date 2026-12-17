/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# Intersecting lines and four-rich planes on 32 sites

The finite incidence step in `docs/research/proximity-gap/affine-plane-defect.md`.
Given the per-line collapse and per-plane surplus estimates, two supporting
lines for the convex degree cost suffice. Neither an extremal degree-sequence
classification nor a search over the line count is needed.
-/

set_option autoImplicit false

namespace ProximityGap.AffinePlaneDefect

open Finset

/-- Two consecutive supporting lines for the count of pairs through a point. -/
lemma pair_cost (d : ℕ) :
    3 * d ≤ d.choose 2 + 6 ∧ 4 * d ≤ d.choose 2 + 10 := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : 4 ≤ d
    · rw [Nat.choose_succ_succ, Nat.choose_one_right, show (1 : ℕ).succ = 2 from rfl]
      omega
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide

variable {X K P : Type*}

/-- The two tangent bounds agree at total degree 128. -/
lemma pair_sum (sites : Finset X) (d : X → ℕ) (h : sites.card = 32) :
    3 * (∑ x ∈ sites, d x) ≤ (∑ x ∈ sites, (d x).choose 2) + 192 ∧
    4 * (∑ x ∈ sites, d x) ≤ (∑ x ∈ sites, (d x).choose 2) + 320 := by
  have h₃ := sum_le_sum (s := sites) fun x _ => (pair_cost (d x)).1
  have h₄ := sum_le_sum (s := sites) fun x _ => (pair_cost (d x)).2
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, h] at h₃ h₄
  exact ⟨h₃,h₄⟩

/-- Point degrees, exceptional planes and neighbors per three-site line,
and noncollinear triples and intersecting pairs per plane. The last two
hypotheses are the local geometric prices. -/
structure Charges (sites : Finset X) (lines : Finset K) (planes : Finset P)
    (d : X → ℕ) (r neighbors : K → ℕ) (triples edges exceptional : P → ℕ)
    (a b : ℕ) : Prop where
  size : sites.card = 32
  flags : (∑ x ∈ sites, d x) = 3 * lines.card
  pairs : (∑ p ∈ planes, edges p) = ∑ x ∈ sites, (d x).choose 2
  graph : (∑ k ∈ lines, neighbors k) = 2 * ∑ p ∈ planes, edges p
  four : (∑ k ∈ lines, r k) = ∑ p ∈ planes, exceptional p
  budget : (∑ p ∈ planes, triples p) + lines.card ≤ 4960
  collapse : ∀ k ∈ lines, 3 * r k + 2 * neighbors k ≤ 87
  surplus : ∀ p ∈ planes, b * 4 + a * edges p ≤ b * (triples p + exceptional p)

variable {sites : Finset X} {lines : Finset K} {planes : Finset P}
    {d : X → ℕ} {r neighbors : K → ℕ} {triples edges exceptional : P → ℕ}

/-- Both geometric prices with the same global incidence constraints. -/
theorem plane_count {a b : ℕ}
    (h : Charges sites lines planes d r neighbors triples edges exceptional a b) :
    (a = 34 → b = 27 → planes.card ≤ 1413) ∧
    (a = 8 → b = 7 → planes.card ≤ 1419) := by
  obtain ⟨h₃,h₄⟩ := pair_sum sites d h.size
  rw [h.flags, ← h.pairs] at h₃ h₄
  have hc := sum_le_sum h.collapse
  have hs := sum_le_sum h.surplus
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, h.graph, h.four] at hc hs
  have ht := h.budget
  by_cases h₀ : lines.card ≤ 42 <;> constructor <;> rintro rfl rfl <;> omega

#print axioms pair_sum
#print axioms plane_count

end ProximityGap.AffinePlaneDefect
