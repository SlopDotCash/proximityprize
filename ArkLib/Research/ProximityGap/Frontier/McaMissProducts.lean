/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! # Separating labelled masks with products of discrepancies

Each discrepancy costs one degree in the challenge coordinate.
Taking the product over the misses of one label isolates that label
if the full masks are incomparable. There are no genericity or
characteristic hypotheses here.
-/

set_option autoImplicit false
namespace ProximityGap.McaMissProducts
open Finset

variable {K V I X : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

/-- Closure for a single discrepancy propagates to an arbitrary product,
at a cost of one challenge degree per factor. -/
theorem propagate (v : I → V) (t : I → K) (r : X → I → K)
    (step : ∀ (x : X) (a : I → K), (∑ i, a i • v i) = 0 →
      (∑ i, (t i * a i) • v i) = 0 → (∑ i, (r x i * a i) • v i) = 0)
    (s : Finset X) (q : ℕ) (c : I → K)
    (rel : ∀ j ≤ q + s.card, (∑ i, (t i ^ j * c i) • v i) = 0) :
    (∑ i, ((∏ x ∈ s, r x i) * (t i ^ q * c i)) • v i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing q with
  | empty => simpa using rel q (by simp)
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at rel
    let a := fun i => (∏ z ∈ s, r z i) * (t i ^ q * c i)
    have h₁ : (∑ i, a i • v i) = 0 := ih q (fun j hj => rel j (by omega))
    have h₂ : (∑ i, (t i * a i) • v i) = 0 := by
      refine Eq.trans ?_ (ih (q + 1) (fun j hj => rel j (by omega)))
      apply sum_congr rfl
      intro i _
      dsimp [a]
      rw [pow_succ]
      congr 1
      ring
    refine Eq.trans ?_ (step x a h₁ h₂)
    apply sum_congr rfl
    intro i _
    rw [prod_insert hx, mul_assoc]

/-- If each selected label can be separated from every other label
by at most e discrepancies, then the vectors tensored with their
degree-e challenge evaluations are independent. -/
theorem separate (v : I → V) (t : I → K) (r : X → I → K) (e : ℕ)
    (nonzero : ∀ i, v i ≠ 0)
    (step : ∀ (x : X) (a : I → K), (∑ i, a i • v i) = 0 →
      (∑ i, (t i * a i) • v i) = 0 → (∑ i, (r x i * a i) • v i) = 0)
    (distinguish : ∀ i, ∃ s : Finset X, s.card ≤ e ∧
      (∀ x ∈ s, r x i ≠ 0) ∧ (∀ j, j ≠ i → ∃ x ∈ s, r x j = 0))
    (c : I → K) (rel : ∀ j ≤ e, (∑ i, (t i ^ j * c i) • v i) = 0) :
    ∀ i, c i = 0 := by
  classical
  intro i
  obtain ⟨s, hs, hi, hj⟩ := distinguish i
  have h := propagate v t r step s 0 c (fun j h => rel j (by omega))
  rw [sum_eq_single i, pow_zero, one_mul] at h
  · have hp : (∏ x ∈ s, r x i) ≠ 0 := prod_ne_zero_iff.mpr hi
    by_contra hci
    exact smul_ne_zero (mul_ne_zero hp hci) (nonzero i) h
  · intro j _ hji
    obtain ⟨x, hx, hz⟩ := hj j hji
    rw [prod_eq_zero hx hz, zero_mul, zero_smul]
  · simp

end ProximityGap.McaMissProducts

#print axioms ProximityGap.McaMissProducts.propagate
#print axioms ProximityGap.McaMissProducts.separate
