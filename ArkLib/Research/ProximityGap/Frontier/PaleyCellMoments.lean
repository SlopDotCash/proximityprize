/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Sampling moments from joint inclusion probabilities

The sampling space may record extra data, for instance several poles.
The argument uses only the selected sets in each outcome. Products may
repeat edges, rows and columns. The reference law may be on a different
space. No arithmetic existence assertion about either law is made here.
-/

namespace ProximityGap.PaleyCellMoments

open Finset

variable {X Y Ω Ψ : Type*} [DecidableEq X] [DecidableEq Y]

/-- The two sets of labels carried by an outcome. -/
abbrev Sample (X Y : Type*) := Finset X × Finset Y

/-- The entry on the original grid, extended by zero outside the selection. -/
noncomputable def entry (A : Sample X Y) (f : X × Y → ℝ) (z : X × Y) : ℝ :=
  if z.1 ∈ A.1 ∧ z.2 ∈ A.2 then f z else 0

/-- The joint mass of a row set and column set, with no condition on other labels. -/
noncomputable def mass [Fintype Ω] (p : Ω → ℝ) (U : Ω → Sample X Y)
    (D : Finset X) (E : Finset Y) : ℝ :=
  ∑ ω, if D ⊆ (U ω).1 ∧ E ⊆ (U ω).2 then p ω else 0

/-- A tuple survives precisely when its two projections survive. -/
theorem support {r : ℕ} (t : Fin r → X × Y) (A : Sample X Y) :
    (univ.image (fun i => (t i).1) ⊆ A.1 ∧
      univ.image (fun i => (t i).2) ⊆ A.2) ↔
      ∀ i, (t i).1 ∈ A.1 ∧ (t i).2 ∈ A.2 := by
  simp only [image_subset_iff, mem_univ, forall_true_left, forall_and]

/-- Evaluate a product of entries using one joint inclusion event. -/
theorem product {r : ℕ} (t : Fin r → X × Y) (A : Sample X Y)
    (f : X × Y → ℝ) :
    (∏ i, entry A f (t i)) =
      if univ.image (fun i => (t i).1) ⊆ A.1 ∧ univ.image (fun i => (t i).2) ⊆ A.2
      then ∏ i, f (t i) else 0 := by
  split
  · rename_i ha
    exact prod_congr rfl fun i _ => ite_eq_left ((support t A).mp ha i)
  · rename_i ha
    rw [support t A] at ha
    obtain ⟨i, hi⟩ := not_forall.mp ha
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable [Fintype Ω] [Fintype Ψ]

/-- The expected product depends only on the mass of the two support sets. -/
theorem expectation {r : ℕ} (t : Fin r → X × Y) (f : X × Y → ℝ)
    (p : Ω → ℝ) (U : Ω → Sample X Y) :
    (∑ ω, p ω * ∏ i, entry (U ω) f (t i)) =
      mass p U (univ.image (fun i => (t i).1)) (univ.image (fun i => (t i).2)) *
        ∏ i, f (t i) := by
  unfold mass
  rw [sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  rw [product]
  split <;> simp

/-- Matching the joint probabilities through size d matches every permitted pattern,
including a long walk that repeatedly visits the same labels. -/
theorem pattern (p : Ω → ℝ) (U : Ω → Sample X Y) (q : Ψ → ℝ) (V : Ψ → Sample X Y)
    {d r : ℕ} (hm : ∀ D E, D.card ≤ d → E.card ≤ d → mass p U D E = mass q V D E)
    (t : Fin r → X × Y) (f : X × Y → ℝ)
    (hx : (univ.image (fun i => (t i).1)).card ≤ d)
    (hy : (univ.image (fun i => (t i).2)).card ≤ d) :
    (∑ ω, p ω * ∏ i, entry (U ω) f (t i)) = ∑ ψ, q ψ * ∏ i, entry (V ψ) f (t i) := by
  rw [expectation, expectation, hm _ _ hx hy]

/-- Transfer the raw moments of every real weighted edge sum. A fixed normalization
can be included in the weights. The zeroth moment is allowed. -/
theorem moment [Fintype X] [Fintype Y] (p : Ω → ℝ) (U : Ω → Sample X Y)
    (q : Ψ → ℝ) (V : Ψ → Sample X Y) {d r : ℕ}
    (hm : ∀ D E, D.card ≤ d → E.card ≤ d → mass p U D E = mass q V D E)
    (f : X × Y → ℝ) (hr : r ≤ d) :
    (∑ ω, p ω * (∑ z, entry (U ω) f z) ^ r) =
      ∑ ψ, q ψ * (∑ z, entry (V ψ) f z) ^ r := by
  classical
  simp_rw [Fintype.sum_pow, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset Ψ))]
  refine sum_congr rfl fun t _ => pattern p U q V hm t f ?_ ?_
  · exact card_image_le.trans (by simpa using hr)
  · exact card_image_le.trans (by simpa using hr)

#print axioms support
#print axioms product
#print axioms expectation
#print axioms pattern
#print axioms moment

end ProximityGap.PaleyCellMoments
