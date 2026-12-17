/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second moments from prescribed two-row and two-column marginals

An outcome gives a probability vector on the edges. For normalized sampling
on two fixed-size subsets, the edge pair probabilities are a constant plus
two same-endpoint terms and one diagonal term. The identity holds for any
law with these marginals. Existence of a law with additional arithmetic
restrictions is a separate question.
-/

namespace ProximityGap.PaleyPoleMarginals

open Finset

variable {E R C Ω : Type*} [Fintype E] [Fintype Ω]
  [DecidableEq R] [DecidableEq C]

/-- Coincidence of one endpoint contributes a sum of squares. -/
theorem fiber_energy [Fintype R] (r : E → R) (f : E → ℝ) :
    (∑ e, ∑ d, if r e = r d then f e * f d else 0) =
      ∑ i, (∑ e, if r e = i then f e else 0) ^ 2 := by
  simp_rw [pow_two, sum_mul_sum]
  rw [sum_comm (f := fun i e => ∑ d,
    (if r e = i then f e else 0) * (if r d = i then f d else 0))]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp [ite_mul, eq_comm (a := r d)]

/-- Expand the second moment while keeping the edge labels. -/
theorem pair_expansion (p : Ω → ℝ) (w : Ω → E → ℝ) (f : E → ℝ) :
    (∑ x, p x * (∑ e, w x e * f e) ^ 2) =
      ∑ e, ∑ d, (∑ x, p x * w x e * w x d) * (f e * f d) := by
  simp_rw [pow_two, sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  ring

variable [DecidableEq E] [Finite R] [Finite C]

/-- The diagonal coefficient alone controls the second moment from below. -/
theorem diagonal_le (r : E → R) (c : E → C) (p : Ω → ℝ) (w : Ω → E → ℝ)
    (f : E → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : ∀ e d, (∑ x, p x * w x e * w x d) =
      a ^ 2 + (if r e = r d then a * b else 0) +
        (if c e = c d then a * b else 0) + (if e = d then b ^ 2 else 0)) :
    b ^ 2 * (∑ e, f e ^ 2) ≤ ∑ x, p x * (∑ e, w x e * f e) ^ 2 := by
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite C
  rw [pair_expansion]
  have hi : ∀ (P : Prop) [Decidable P] (t z : ℝ),
      (if P then t else 0) * z = t * (if P then z else 0) := by
    intro P _ t z
    by_cases h : P <;> simp [h]
  simp_rw [hm, add_mul, hi, sum_add_distrib, ← mul_sum]
  rw [fiber_energy r, fiber_energy c, ← sum_mul]
  have hd : (∑ e, ∑ d, if e = d then f e * f d else 0) = ∑ e, f e ^ 2 := by
    simp [pow_two]
  rw [hd, ← pow_two]
  exact le_add_of_nonneg_left (by positivity)

omit [DecidableEq E] in
/-- Centering a sign vector leaves the exact residual energy. -/
theorem sign_variance (f : E → ℝ) (μ : ℝ) (hs : ∀ e, f e ^ 2 = 1)
    (hf : ∑ e, f e = Fintype.card E * μ) :
    ∑ e, (f e - μ) ^ 2 = Fintype.card E * (1 - μ ^ 2) := by
  simp_rw [sub_sq, hs, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hf]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

omit [DecidableEq E] in
/-- A weighted mean on a nonempty finite support has a point at least as large. -/
theorem select (p F : Ω → ℝ) (hp : ∀ x, 0 < p x) (h1 : ∑ x, p x = 1)
    (t : ℝ) (ht : t ≤ ∑ x, p x * F x) :
    ∃ x, t ≤ F x := by
  have hne : (univ : Finset Ω).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at h1
    exact zero_ne_one h1
  have hg : (∑ x, p x * t) ≤ ∑ x, p x * F x := by rwa [← sum_mul, h1, one_mul]
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le hne hg
  exact ⟨x, le_of_mul_le_mul_left hx (hp x)⟩

/-- A bias increment with no sign loss. The support can carry any extra conditions,
provided the law has the indicated first and second moments. -/
theorem increment (r : E → R) (c : E → C) (p : Ω → ℝ) (w : Ω → E → ℝ)
    (f : E → ℝ) (μ a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ x, 0 < p x) (h1 : ∑ x, p x = 1) (hw : ∀ x, ∑ e, w x e = 1)
    (hs : ∀ e, f e ^ 2 = 1) (hf : ∑ e, f e = Fintype.card E * μ)
    (hμ : (∑ x, p x * ∑ e, w x e * f e) = μ)
    (hm : ∀ e d, (∑ x, p x * w x e * w x d) =
      a ^ 2 + (if r e = r d then a * b else 0) +
        (if c e = c d then a * b else 0) + (if e = d then b ^ 2 else 0)) :
    ∃ x, μ ^ 2 + b ^ 2 * (Fintype.card E * (1 - μ ^ 2)) ≤
      (∑ e, w x e * f e) ^ 2 := by
  apply select p (fun x => (∑ e, w x e * f e) ^ 2) hp h1
  have hd := diagonal_le r c p w (fun e => f e - μ) a b ha hb hm
  have hc (x : Ω) : (∑ e, w x e * (f e - μ)) = (∑ e, w x e * f e) - μ := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hw, one_mul]
  have hv (x : Ω) :
      p x * ((∑ e, w x e * f e) - μ) ^ 2 =
      p x * (∑ e, w x e * f e) ^ 2 -
        (p x * ∑ e, w x e * f e) * (2 * μ) + p x * μ ^ 2 := by ring
  rw [sign_variance f μ hs hf] at hd
  simp_rw [hc, hv, sum_add_distrib, sum_sub_distrib, ← sum_mul, h1, hμ] at hd
  linarith

#print axioms fiber_energy
#print axioms pair_expansion
#print axioms diagonal_le
#print axioms sign_variance
#print axioms select
#print axioms increment

end ProximityGap.PaleyPoleMarginals
