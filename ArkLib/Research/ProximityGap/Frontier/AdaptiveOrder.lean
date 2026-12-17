/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed changes of width with nonuniform interpolation orders

The simultaneous ordinary and marked contact bounds give a larger cutoff
at intermediate steps. The first width differences can be negative. The
comparison works with signed integers and requires only an upper bound
on the initial local rank. The contacts and dimension estimates are inputs.
-/

namespace ProximityGap.AdaptiveOrder

open Finset

/-- Global strict cutoff at step i when marked sites receive 2l extra orders. -/
def cutoff (m A δ γ c h l i : ℤ) : ℤ :=
  m * A - i * (δ + γ) + min i l * (γ - c + h)

/-- Use the marked inequality for min i l steps, the ordinary one thereafter. -/
theorem contact {m A δ γ c h l i s x : ℤ} (hi : 0 ≤ i) (hl : 0 ≤ l)
    (hx : 0 ≤ x) (ord : s ≤ δ + γ) (marked : s ≤ δ + c + 2 * x - h) :
    cutoff m A δ γ c h l i ≤ m * A + 2 * l * x - i * s := by
  unfold cutoff
  have h₁ := mul_le_mul_of_nonneg_left marked (le_min hi hl)
  have h₂ := mul_le_mul_of_nonneg_left ord (sub_nonneg.mpr (min_le_left i l))
  have h₃ := mul_nonneg (sub_nonneg.mpr (min_le_right i l)) hx
  linarith only [h₁, h₂, h₃]

/-- For any selected hits and nonnegative marks, the truncated local
orders cover the cutoff. The application takes marks in {0,1}. -/
theorem covers {ι : Type*} (I : Finset ι) (g b : ι → ℤ)
    (m δ γ c h l i : ℤ) (hi : 0 ≤ i) (hl : 0 ≤ l)
    (hb : ∀ a ∈ I, 0 ≤ b a) (ord : ∑ a ∈ I, g a ≤ δ + γ)
    (marked : ∑ a ∈ I, g a ≤ δ + c + 2 * (∑ a ∈ I, b a) - h) :
    cutoff m I.card δ γ c h l i ≤
      ∑ a ∈ I, max (m + 2 * l * b a - i * g a) 0 := by
  apply (contact hi hl (sum_nonneg hb) ord marked).trans
  have hm : m * (I.card : ℤ) = ∑ _a ∈ I, m := by simp [mul_comm]
  rw [hm, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_left _ _

/-- In the early steps the multiple-space cutoff can be smaller. -/
theorem early (m A δ γ c h l i : ℤ) (hi : i + 1 ≤ l) :
    cutoff m A δ γ c h l i - δ =
      cutoff m A δ γ c h l (i + 1) + (c - h) := by
  simp only [cutoff, min_eq_left hi, min_eq_left (show i ≤ l by omega)]
  ring

/-- Later steps incur exactly the ordinary gap. -/
theorem late (m A δ γ c h l i : ℤ) (hi : l ≤ i) :
    cutoff m A δ γ c h l i - δ =
      cutoff m A δ γ c h l (i + 1) + γ := by
  simp only [cutoff, min_eq_right hi, min_eq_right (show l ≤ i + 1 by omega)]
  ring

/-- Every width on the smaller support with degree at most the smaller
cutoff saves the entire gap. Leaving a width uncounted saves at least zero. -/
theorem saving (L d t : ℤ) (ht : 0 ≤ t) :
    max (L - d) 0 - max (L + t - d) 0 ≤ -(if d ≤ L then t else 0) := by
  split <;> omega

/-- In the tail, only terms of degree strictly below L + t can cost anything. -/
theorem loss (L d t : ℤ) (ht : 0 ≤ t) :
    max (L + t - d) 0 - max (L - d) 0 ≤ if d < L + t then t else 0 := by
  split <;> omega

/-- Ranks cancel with arbitrary signed width differences. -/
theorem telescope (S B R Z : ℕ → ℤ) (n : ℕ)
    (cost : ∀ i < n, B (i + 1) - S (i + 1) ≤ Z i)
    (bad : ∀ i < n, S i + R (i + 1) ≤ R i + B (i + 1)) :
    S 0 - R 0 ≤ S n - R n + ∑ i ∈ range n, Z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => cost i (by omega)) (fun i hi => bad i (by omega))
    have hcost := cost n (by omega)
    have hbad := bad n (by omega)
    rw [sum_range_succ]
    omega

/-- Early savings can pay for raising the initial rank. The proof needs
no separate lower bound on any intermediate rank. -/
theorem exists_cut (S B R Z : ℕ → ℤ) (n : ℕ) (rank tail gain : ℤ)
    (empty : S n ≤ R n) (initial : R 0 ≤ rank)
    (cost : ∀ i < n, B (i + 1) - S (i + 1) ≤ Z i)
    (net : ∑ i ∈ range n, Z i ≤ tail - gain)
    (surplus : rank + tail < S 0 + gain) :
    ∃ i < n, R i + B (i + 1) < S i + R (i + 1) := by
  by_contra hn
  have h := telescope S B R Z n cost fun i hi =>
    le_of_not_gt fun hlt => hn ⟨i, hi, hlt⟩
  omega

#print axioms covers
#print axioms early
#print axioms late
#print axioms saving
#print axioms loss
#print axioms exists_cut

end ProximityGap.AdaptiveOrder
