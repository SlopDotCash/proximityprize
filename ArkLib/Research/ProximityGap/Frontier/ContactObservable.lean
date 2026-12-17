/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree windows for the contact observable

We retain a strict numerator cap even when the denominator drops in
degree. This is the input needed for the unshifted Hankel recurrence.
The masked cost estimate applies to an arbitrary marked set.
-/

set_option autoImplicit false

namespace ProximityGap.ContactObservable

open Polynomial Finset

section Window

variable {K L : Type*} [Field K] [Field L]

/-- A rational presentation whose numerator vanishes from index h on.
No divisibility or exact degree is required of its denominator. -/
def Window (φ : K[X] →+* L) (f : L) (h : ℕ) : Prop :=
  ∃ P Q : K[X], φ Q ≠ 0 ∧ f * φ Q = φ P ∧
    P.degree < (h : WithBot ℕ) ∧ Q.degree ≤ (h : WithBot ℕ)

/-- Windows compose without cancellation hypotheses. -/
theorem add_window {φ : K[X] →+* L} {f g : L} {m n : ℕ}
    (hf : Window φ f m) (hg : Window φ g n) :
    Window φ (f + g) (m + n) := by
  obtain ⟨P, Q, hQ, hP, dp, dq⟩ := hf
  obtain ⟨R, S, hS, hR, dr, ds⟩ := hg
  refine ⟨P * S + Q * R, Q * S, ?_, ?_, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hQ hS
  · rw [map_mul, map_add, map_mul, map_mul, ← hP, ← hR]
    ring
  · rw [Nat.cast_add]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt (degree_mul_le_of_le le_rfl ds)
        (WithBot.add_lt_add_right (by simp) dp)
    · exact lt_of_le_of_lt (degree_mul_le_of_le dq le_rfl)
        (WithBot.add_lt_add_left (by simp) dr)
  · rw [Nat.cast_add]
    exact degree_mul_le_of_le dq ds

/-- Appending any list of simple fractions costs one unit per term. -/
theorem append_poles {ι : Type*} {φ : K[X] →+* L} {f : L} {h : ℕ}
    (hf : Window φ f h) (s : Finset ι) (w x : ι → K)
    (hn : ∀ i ∈ s, φ (X - C (x i)) ≠ 0) :
    Window φ (f + ∑ i ∈ s, φ (C (w i)) / φ (X - C (x i))) (h + s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, ← add_assoc, sum_insert hi, add_left_comm,
      ← add_assoc]
    have hi' := hn i (mem_insert_self _ _)
    have hfrac : Window φ (φ (C (w i)) / φ (X - C (x i))) 1 := by
      refine ⟨C (w i), X - C (x i), hi', div_mul_cancel₀ _ hi', ?_, ?_⟩
      · exact lt_of_le_of_lt degree_C_le (by simp)
      · simp
    have hsum := ih (fun j hj => hn j (mem_insert_of_mem hj))
    simpa only [add_comm, add_left_comm, add_assoc] using add_window hsum hfrac

/-- A first derivative plus a polynomial of degree strictly below h
has the required numerator cap. -/
theorem base_window {φ : K[X] →+* L} {Q P : K[X]} (c : K) {h : ℕ}
    (hn : φ Q ≠ 0) (hq : Q.degree ≤ (h : WithBot ℕ))
    (hp : P.degree < (h : WithBot ℕ)) :
    Window φ (φ (derivative Q + C c * P) / φ Q) h := by
  refine ⟨_, Q, hn, div_mul_cancel₀ _ hn, ?_, hq⟩
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · have hne : Q ≠ 0 := by
      intro he
      exact hn (by simp [he])
    exact lt_of_lt_of_le (degree_derivative_lt hne) hq
  · apply lt_of_le_of_lt (degree_mul_le_of_le degree_C_le le_rfl)
    simpa using hp

end Window

/-- Per-site prices for the predictable poles. The term on the right
charges a missed prediction or an unexpected high-order hit. -/
theorem mask_price {ι : Type*} [DecidableEq ι] (grid hits : Finset ι) (g loss : ι → ℚ)
    (star C X Z e u B : ℚ) (hsub : hits ⊆ grid)
    (he : 0 ≤ e) (hc : 0 ≤ C) (hx : C ≤ X)
    (hs : ∑ a ∈ hits, g a = B + e - u)
    (hl : ∀ a ∈ grid, 0 ≤ loss a)
    (hp : ∀ a ∈ grid, C * (star - g a) ≤ loss a)
    (hgap : ∀ a ∈ grid, g a < star → 1 ≤ star - g a)
    (hgap' : ∀ a ∈ grid, star < g a → 1 ≤ g a - star) :
    C * (hits.card * star - B) + (Z + C) * u + C *
      (((grid \ hits).filter (fun a => g a < star)).card +
       (hits.filter (fun a => star < g a)).card) ≤
      X * e + Z * u + ∑ a ∈ grid, loss a := by
  have h1 : C * (((grid \ hits).filter (fun a => g a < star)).card : ℚ) ≤
      ∑ a ∈ grid \ hits, loss a := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    apply sum_le_sum
    intro a ha
    have hh := (mem_sdiff.mp ha).1
    split
    · next h =>
      exact le_trans (by simpa using mul_le_mul_of_nonneg_left (hgap a hh h) hc)
        (hp a hh)
    · exact hl a hh
  have h2 : C * ((hits.filter (fun a => star < g a)).card : ℚ) ≤
      ∑ a ∈ hits, (loss a - C * (star - g a)) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    apply sum_le_sum
    intro a ha
    have hh := hsub ha
    split
    · next h =>
      linarith [hl a hh, mul_le_mul_of_nonneg_left (hgap' a hh h) hc]
    · exact sub_nonneg.mpr (hp a hh)
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hs, sum_const, nsmul_eq_mul] at h2
  have hsplit := sum_sdiff (f := loss) hsub
  linarith [mul_le_mul_of_nonneg_right hx he]

#print axioms add_window
#print axioms append_poles
#print axioms base_window
#print axioms mask_price

end ProximityGap.ContactObservable
