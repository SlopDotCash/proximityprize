/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adaptive dictionaries of partner distributions for Paley products

The observation `x` can consist of one anchor and the product label.
The chosen code may depend on the entire observation. A complete moment
bound for each code, together with an observation collision bound, then
controls the resulting bias. Neither bound is assumed for individual rows
of the true posterior.
-/

set_option autoImplicit false

namespace ProximityGap.PaleyPosterior
open Finset

variable {X C B : Type*} [Fintype X] [Fintype C] [Fintype B]

/-- After seeing the observation, choose any entry of the score dictionary.
The loss in the powered bound is linear in the dictionary size. -/
theorem adaptive_moment (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (f : C → X → ℝ) (choose : X → C) (r : ℕ) {M : ℝ}
    (hm : ∀ c, ∑ x, |f c x| ^ (r * 2) ≤ M) :
    (∑ x, w x * |f (choose x) x|) ^ (r * 2) ≤
      (∑ x, w x ^ 2) * (Fintype.card C * M) := by
  let u : X → ℝ := fun x => |f (choose x) x|
  have hj : (∑ x, w x * u x) ^ r ≤ ∑ x, w x * (u x ^ r) := by
    simpa only [smul_eq_mul] using
      (convexOn_pow (𝕜 := ℝ) r).map_sum_le (w := w) (p := u)
        (fun x _ => hw x) hw1 (fun x _ => show 0 ≤ u x from abs_nonneg (f (choose x) x))
  have hcost : (∑ x, (u x ^ r) ^ 2) ≤ Fintype.card C * M := by
    calc
      _ ≤ ∑ x : X, ∑ c : C, |f c x| ^ (r * 2) := by
        refine sum_le_sum fun x _ => ?_
        rw [← pow_mul]
        exact single_le_sum (f := fun c => |f c x| ^ (r * 2))
          (fun _ _ => by positivity) (mem_univ (choose x))
      _ = ∑ c : C, ∑ x : X, |f c x| ^ (r * 2) := sum_comm
      _ ≤ ∑ _c : C, M := sum_le_sum fun c _ => hm c
      _ = _ := by simp
  rw [pow_mul]
  have hu : 0 ≤ ∑ x, w x * u x := sum_nonneg fun x _ => mul_nonneg (hw x) (abs_nonneg _)
  exact (pow_le_pow_left₀ (pow_nonneg hu r) hj 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ w (fun x => u x ^ r)).trans
      (mul_le_mul_of_nonneg_left hcost (sum_nonneg fun _ _ => sq_nonneg _)))

/-- Transfer an actual posterior score to adaptively chosen approximations.
The subtracted error is the mean ℓ¹ distance. The approximants can be
subprobabilities, for example after deleting their large atoms. -/
theorem posterior_moment (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (p : X → B → ℝ) (d : C → X → B → ℝ) (s : X → B → ℝ) (hs : ∀ x b, |s x b| ≤ 1)
    (choose : X → C) (r : ℕ) {M : ℝ}
    (hm : ∀ c, ∑ x, |∑ b, d c x b * s x b| ^ (r * 2) ≤ M) :
    max 0 ((∑ x, w x * ∑ b, p x b * s x b) -
      ∑ x, w x * ∑ b, |p x b - d (choose x) x b|) ^ (r * 2) ≤
      (∑ x, w x ^ 2) * (Fintype.card C * M) := by
  let f : C → X → ℝ := fun c x => ∑ b, d c x b * s x b
  refine le_trans (pow_le_pow_left₀ (le_max_left _ _) ?_ _)
    (adaptive_moment w hw hw1 f choose r hm)
  refine max_le (sum_nonneg fun x _ => mul_nonneg (hw x) (abs_nonneg _)) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  apply le_trans _ (le_abs_self (f (choose x) x))
  apply sub_le_iff_le_add'.mpr
  unfold f
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h := (le_abs_self ((p x b - d (choose x) x b) * s x b)).trans
    ((abs_mul _ _).le.trans (mul_le_of_le_one_right (abs_nonneg _) (hs x b)))
  rw [sub_mul] at h
  linarith only [h]

/-- An average of rows inherits a collision bound from their diagonal
and pairwise inner products. The diagonal price here is an excess over
the off-diagonal bound. -/
theorem mixture_collision [DecidableEq B] (v : B → X → ℝ) {L D : ℝ}
    (h : ∀ b c, (∑ x, v b x * v c x) ≤ L + if b = c then D else 0) :
    (∑ x, (∑ b, v b x) ^ 2) ≤
      (Fintype.card B : ℝ) ^ 2 * L + Fintype.card B * D := by
  calc
    _ = ∑ b, ∑ c, ∑ x, v b x * v c x := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun x _ => mul_comm _ _
    _ ≤ ∑ b : B, ∑ c : B, (L + if b = c then D else 0) :=
      sum_le_sum fun b _ => sum_le_sum fun c _ => h b c
    _ = _ := by
      simp [sum_add_distrib]
      ring

/-- Any set of exceptional observations can be charged using its size
and the same collision probability. -/
theorem exceptional_mass (w : X → ℝ) (E : Finset X) :
    (∑ x ∈ E, w x) ^ 2 ≤ (E.card : ℝ) * ∑ x, w x ^ 2 := by
  exact (sq_sum_le_card_mul_sum_sq (s := E) (f := w)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ E)
      fun x _ _ => sq_nonneg (w x)) (by positivity))

section Pairs

variable {F : Type*} [Field F]

/-- The paired-product law in reciprocal coordinates. -/
def output (t c d : F) : F := c + d - t * c * d

theorem product_rule (t c d : F) :
    1 - t * output t c d = (1 - t*c) * (1 - t*d) := by
  unfold output
  ring

/-- One edge cannot represent two second anchors at the same label. -/
theorem unique_anchor {c d t u : F} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : output t c d = output u c d) : t = u := by
  apply mul_right_cancel₀ hc
  apply mul_right_cancel₀ hd
  unfold output at h
  linear_combination -h

/-- At fixed first coordinate an admissible label determines the partner. -/
theorem unique_partner {c d e t : F} (ht : 1 - t*c ≠ 0)
    (h : output t c d = output t c e) : d = e := by
  apply mul_left_cancel₀ ht
  simpa only [output, sub_mul, one_mul, add_sub_assoc, add_right_inj] using h

/-- Two distinct prescriptions for the fresh endpoint of an edge
can coincide at only one label. This is the exclusion in the greedy
selection of witness rows. -/
theorem unique_crossing {t u c e d d' : F} (hc : c ≠ 0)
    (hneq : (t, c) ≠ (u, e)) (h : output t c d = output u e d)
    (h' : output t c d' = output u e d') : d = d' := by
  by_contra hd
  have hmul : (t * c - u * e) * (d - d') = 0 := by
    unfold output at h h'
    linear_combination h' - h
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hd))
  unfold output at h
  rw [heq] at h
  have hce : c = e := by linear_combination h
  subst e
  exact hneq (Prod.ext (mul_right_cancel₀ hc heq) rfl)

end Pairs

#print axioms product_rule
#print axioms unique_anchor
#print axioms unique_partner
#print axioms unique_crossing
#print axioms mixture_collision
#print axioms exceptional_mass
#print axioms adaptive_moment
#print axioms posterior_moment

end ProximityGap.PaleyPosterior
