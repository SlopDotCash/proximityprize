/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Four-hit accounting after the Hesse exclusion

The geometric and cyclotomic-norm arguments are written in
`docs/research/proximity-gap/four-hit-hesse-exclusion.md`.
This module proves the point prices and their complete global summation.
It does not formalize the geometric hypotheses or claim production closure.
-/
set_option autoImplicit false
namespace ProximityGap.FourHitHesseExclusion

/-- Every possible number of full three-site lines through one of 32 sites. -/
theorem point_price (d : ℕ) (hd : d ≤ 15) :
    21840 * d ≤ 46578 + 3630 * (d - 1) + 2491 * (d * (d - 1)) := by
  interval_cases d <;> norm_num

/-- Exact summation of the 32 point inequalities. -/
theorem point_sum (d : Fin 32 → ℕ) (hd : ∀ i, d i ≤ 15) :
    21840 * (∑ i, d i) ≤
      1490496 + 3630 * (∑ i, (d i - 1)) + 2491 * (∑ i, d i * (d i - 1)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point_price (d i) (hd i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  exact h

/-- The incidence sum, with every geometric price exposed as a hypothesis. -/
theorem four_hit_cap (M L H : ℕ) (d : Fin 32 → ℕ)
    (hd : ∀ i, d i ≤ 15)
    (flags : ∑ i, d i = 3 * L)
    (anchored : (∑ i, (d i - 1)) ≤ H)
    (planes : 9360 * M + 3630 * H + 2491 * (∑ i, d i * (d i - 1)) ≤
      11606400 + 65520 * L) : M ≤ 1399 := by
  have hp := point_sum d hd
  rw [flags] at hp
  omega

/-- The norm threshold is a 61-bit integer, independent of extension degree. -/
theorem norm_threshold : (192 : ℕ)^8 = 1846757322198614016 := by norm_num

/-- An all-degree-four configuration is excluded by triple incidence alone. -/
theorem no_all_four_three_line_degrees (L : ℕ) (incidences : 3 * L = 128) : False := by
  omega

section Frame
variable {F : Type*} [Field F]

/-- The rows of the projectively normalized nine-point incidence configuration
force the sixth-root relation. No division by three is used. -/
theorem frame_parameter (x y s t : F) (hx : x ≠ 0)
    (h1 : x = (s-1)*y) (h2 : y = (t-1)*x) (h3 : s*t = 1) :
    s+t = 1 ∧ s^2-s+1 = 0 := by
  have h : s+t = 1 := by
    apply mul_right_cancel₀ hx
    linear_combination h1 + (s-1)*h2 + x*h3
  exact ⟨h, by linear_combination s*h - h3⟩

/-- Eliminate the two denominator parameters at the three basis points. -/
theorem projection_identity (a b c d e f s g h : F)
    (hg : g * (a-d) = d-c) (hh : h * (b-e) = e-c)
    (hf : s*g*(a-f) + h*(b-f) + c-f = 0) :
    (a-d)*(e-f)*(b-c) + s*((d-c)*(b-e)*(a-f)) = 0 := by
  linear_combination (a-d)*(b-e)*hf - s*(a-f)*(b-e)*hg - (a-d)*(b-f)*hh

/-- The signed multiratio identity before reducing to exponent multisets. -/
theorem eliminate_s (A B s : F) (hs : s^2 - s + 1 = 0) (he : A + s * B = 0) :
    A^2 + A*B + B^2 = 0 := by
  linear_combination (A+B-s*B)*he + B^2*hs

/-- A six-cycle whose alternate edges point towards d,b,f. The shared scale
is crucial to the sign of the mixed term in the norm sieve. -/
theorem cycle_products (a b c d e f : F) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) :
    let U := (1-a/d)*(1-c/b)*(1-e/f)
    let V := (1-c/d)*(1-e/b)*(1-a/f)
    d*b*f*U = (a-d)*(e-f)*(b-c) ∧ d*b*f*V = -((d-c)*(b-e)*(a-f)) ∧
    a/d*(c/b)*(e/f) = c/d*(e/b)*(a/f) := by
  dsimp
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · ring

/-- The common multiplier cancels without any characteristic hypothesis. -/
theorem cycle_zero (A B U V k : F) (hk : k ≠ 0) (hA : k*U = A)
    (hB : k*V = -B) (h : A^2+A*B+B^2 = 0) :
    U^2-U*V+V^2 = 0 := by
  have hB' : B = -(k*V) := by rw [hB, neg_neg]
  rw [← hA, hB'] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hk)
  linear_combination h

end Frame

/-- The one field passing the preliminary screen in budgets 1399 to 1412. -/
theorem exception_budget : (162079 : ℕ)^8 / 2^128 = 1399 ∧
    (162079 : ℕ)^8 % 32 = 1 ∧ (162079 : ℕ) % 32 = 31 := by norm_num

end ProximityGap.FourHitHesseExclusion
