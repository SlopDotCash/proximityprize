/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (2aaefea460bb28c211da2976c1739ae6a6e44cad).
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Response tails for signed sparse challenges

Fix the transcript and the challenge supports before drawing signs. Each response coefficient
is a signed sum of fixed weights. A uniform draw from `ι → Bool` supplies independent signs
within the sum. Different outputs can use the same signs.

The expectation of a zero-one indicator is the fraction of draws in the event.
The sparse bound uses the squared norm of each challenge block and an absolute bound on
the source coefficients. It addresses the response size in [DBKVBGLZT26, Appendix K.1].

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
    Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
    Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open Finset Real
open scoped BigOperators

namespace ArkLib.Lattices

variable {ι : Type*} [Fintype ι]

/-- Sum the weights with sign $+1$ for `true` and $-1$ for `false`. -/
def signedSum {R : Type*} [AddCommGroup R] (a : ι → R) (s : ι → Bool) : R :=
  ∑ i, if s i then a i else -a i

variable [DecidableEq ι] {V t : ℝ}

/-- Averaging the exponential of a signed sum factors over the independent signs. -/
theorem expect_exp_signedSum_eq_prod_cosh (a : ι → ℝ) (u : ℝ) :
    𝔼 s, exp (u * signedSum a s) = ∏ i, cosh (u * a i) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool]
  simp_rw [signedSum, mul_sum, Real.exp_sum]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦ exp (u * if b then a i else -a i))]
  simp [Real.cosh_eq, prod_div_distrib]

/-- The sum of squared weights bounds the variance proxy of the signed sum. -/
theorem expect_exp_signedSum_le (a : ι → ℝ) (ha : ∑ i, a i ^ 2 ≤ V) (u : ℝ) :
    𝔼 s, exp (u * signedSum a s) ≤ exp (u ^ 2 / 2 * V) := by
  rw [expect_exp_signedSum_eq_prod_cosh]
  calc
    _ ≤ ∏ i, exp ((u * a i) ^ 2 / 2) :=
      prod_le_prod₀ (fun i _ ↦ (cosh_pos _).le) (fun i _ ↦ cosh_le_exp_half_sq _)
    _ = exp (u ^ 2 / 2 * ∑ i, a i ^ 2) := by
      rw [← Real.exp_sum, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha (by positivity))

/-- Two-sided Hoeffding bound for a fixed row of weights and independent uniform signs. -/
theorem prob_abs_signedSum_gt_le (a : ι → ℝ) (ha : ∑ i, a i ^ 2 ≤ V)
    (hV : 0 < V) (ht : 0 ≤ t) :
    (𝔼 s, if t < |signedSum a s| then (1 : ℝ) else 0) ≤
      2 * exp (-(t ^ 2) / (2 * V)) := by
  let u := t / V
  have hu : 0 ≤ u := div_nonneg ht hV.le
  calc
    _ ≤ 𝔼 s, (exp (u * signedSum a s) + exp (-u * signedSum a s)) / exp (u * t) := by
      apply expect_le_expect
      intro s _
      split
      · rename_i h
        rw [le_div_iff₀ (exp_pos _), one_mul]
        rcases le_abs.mp h.le with h | h
        · exact le_add_of_le_of_nonneg
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hu)) (exp_pos _).le
        · rw [neg_mul, ← mul_neg]
          exact le_add_of_nonneg_of_le (exp_pos _).le
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hu))
      · positivity
    _ ≤ (exp (u ^ 2 / 2 * V) + exp ((-u) ^ 2 / 2 * V)) / exp (u * t) := by
      rw [← expect_div, expect_add_distrib]
      exact div_le_div_of_nonneg_right
        (add_le_add (expect_exp_signedSum_le a ha u) (expect_exp_signedSum_le a ha (-u)))
        (exp_pos _).le
    _ = _ := by
      rw [neg_sq, ← two_mul, mul_div_assoc, ← Real.exp_sub]
      have he : u ^ 2 / 2 * V - u * t = -(t ^ 2) / (2 * V) := by
        dsimp [u]
        field_simp
        ring
      rw [he]

/-- With zero squared weight, no sign assignment exceeds a nonnegative threshold. -/
theorem prob_abs_signedSum_gt_eq_zero (a : ι → ℝ) (ha : ∑ i, a i ^ 2 = 0) (ht : 0 ≤ t) :
    (𝔼 s, if t < |signedSum a s| then (1 : ℝ) else 0) = 0 := by
  have hzero : ∀ i, a i = 0 := by
    intro i
    have hi : a i ^ 2 ≤ ∑ j, a j ^ 2 :=
      single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (hi.trans ha.le) (sq_nonneg _))
  simp [signedSum, hzero, ht.not_gt]

variable {U : Type*} [Fintype U]

/-- The chance that any output misses the closed encoding interval $[-t,t]$.
The outputs share a sign vector and need not be independent. -/
theorem prob_exists_abs_signedSum_gt_le (a : U → ι → ℝ)
    (ha : ∀ j, ∑ i, a j i ^ 2 ≤ V) (hV : 0 < V) (ht : 0 ≤ t) :
    (𝔼 s, if ∃ j, t < |signedSum (a j) s| then (1 : ℝ) else 0) ≤
      2 * Fintype.card U * exp (-(t ^ 2) / (2 * V)) := by
  calc
    _ ≤ 𝔼 s, ∑ j, if t < |signedSum (a j) s| then (1 : ℝ) else 0 := by
      apply expect_le_expect
      intro s _
      split
      · rename_i h
        obtain ⟨j, hj⟩ := h
        have hle := single_le_sum
          (f := fun k ↦ if t < |signedSum (a k) s| then (1 : ℝ) else 0)
          (fun _ _ ↦ by split <;> norm_num) (mem_univ j)
        simpa only [ite_eq_left hj] using hle
      · exact sum_nonneg fun _ _ ↦ by split <;> norm_num
    _ ≤ ∑ _j : U, 2 * exp (-(t ^ 2) / (2 * V)) := by
      rw [expect_sum_comm]
      exact sum_le_sum fun j _ ↦ prob_abs_signedSum_gt_le (a j) (ha j) hV ht
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- For integer weights, bound the probability that some output cannot be encoded in
the inclusive integer range from `-r` to `r`. -/
theorem prob_exists_signedSum_notMem_Icc_le (a : U → ι → ℤ) (r : ℕ)
    (ha : ∀ j, ∑ i, (a j i : ℝ) ^ 2 ≤ V) (hV : 0 < V) :
    (𝔼 s, if ∃ j, signedSum (a j) s ∉ Set.Icc (-(r : ℤ)) r then (1 : ℝ) else 0) ≤
      2 * Fintype.card U * exp (-((r : ℝ) ^ 2) / (2 * V)) := by
  refine le_trans (le_of_eq ?_) (prob_exists_abs_signedSum_gt_le
    (fun j i ↦ (a j i : ℝ)) ha hV (Nat.cast_nonneg r))
  apply expect_congr rfl
  intro s _
  apply if_congr _ rfl rfl
  apply exists_congr
  intro j
  have hcast : ((signedSum (a j) s : ℤ) : ℝ) = signedSum (fun i ↦ (a j i : ℝ)) s := by
    simp [signedSum, Int.cast_sum, apply_ite Int.cast]
  rw [← hcast, ← not_le, abs_le, Set.mem_Icc]
  norm_cast

/-- Average a conditional bound over a uniform choice of support and magnitudes.
Each choice fixes the weights before drawing the signs. -/
theorem prob_exists_abs_signedSum_gt_le_of_uniform {S : Type*} [Fintype S] [Nonempty S]
    (a : S → U → ι → ℝ) (ha : ∀ x j, ∑ i, a x j i ^ 2 ≤ V) (hV : 0 < V) (ht : 0 ≤ t) :
    (𝔼 p : S × (ι → Bool), if ∃ j, t < |signedSum (a p.1 j) p.2| then (1 : ℝ) else 0) ≤
      2 * Fintype.card U * exp (-(t ^ 2) / (2 * V)) := by
  rw [← univ_product_univ, expect_product]
  exact expect_le univ_nonempty fun x _ ↦ prob_exists_abs_signedSum_gt_le (a x) (ha x) hV ht

variable {B : Type*} [Fintype B] {κ β : ℝ}

omit [DecidableEq ι] in
/-- Each block has squared challenge norm at most $κ$. The selected source coefficients,
including any negacyclic wrap signs, have magnitude at most $β$. -/
theorem sum_sq_mul_le_card_mul (c : B → ι → ℝ) (x : B → ι → ℝ)
    (hc : ∀ b, ∑ i, c b i ^ 2 ≤ κ) (hx : ∀ b i, |x b i| ≤ β) :
    ∑ p : B × ι, (c p.1 p.2 * x p.1 p.2) ^ 2 ≤ Fintype.card B * κ * β ^ 2 := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ b, ∑ i, c b i ^ 2 * β ^ 2 := by
      refine sum_le_sum fun b _ ↦ sum_le_sum fun i _ ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hx b i).trans (le_abs_self β)))
        (sq_nonneg _)
    _ ≤ ∑ _b : B, κ * β ^ 2 := by
      refine sum_le_sum fun b _ ↦ ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hc b) (sq_nonneg _)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

/-- Conditional response tail for sparse challenge blocks. Use a slot for each possible
support position and set unused challenge magnitudes to zero. The source entry for a slot
can depend on the output position, but the sign for that slot is shared by all outputs. -/
theorem prob_exists_abs_signedSum_mul_gt_le [DecidableEq B] (c : B → ι → ℝ)
    (x : U → B → ι → ℝ) (hc : ∀ b, ∑ i, c b i ^ 2 ≤ κ) (hx : ∀ j b i, |x j b i| ≤ β)
    (hV : 0 < Fintype.card B * κ * β ^ 2) (ht : 0 ≤ t) :
    (𝔼 s, if ∃ j, t < |signedSum (fun p : B × ι ↦ c p.1 p.2 * x j p.1 p.2) s|
      then (1 : ℝ) else 0) ≤
      2 * Fintype.card U * exp (-(t ^ 2) / (2 * (Fintype.card B * κ * β ^ 2))) :=
  prob_exists_abs_signedSum_gt_le _ (fun j ↦ sum_sq_mul_le_card_mul c (x j) hc (hx j)) hV ht

variable {d : ℕ}

/-- Coefficient `u` of $X^v x$ modulo $X^d + 1$. Subtraction in `Fin d` wraps modulo
`d`, and the coefficient changes sign exactly when `v` exceeds `u`. -/
def negacyclicShift {R : Type*} [Neg R] (x : Fin d → R) (v u : Fin d) : R :=
  if v ≤ u then x (u - v) else -x (u - v)

/-- Response tail for negacyclic convolution of fixed sources with signed challenges.
Each block uses its own independent signs, shared across all output positions. -/
theorem prob_exists_abs_negacyclic_gt_le [DecidableEq B] (c x : B → Fin d → ℝ)
    (hc : ∀ b, ∑ v, c b v ^ 2 ≤ κ) (hx : ∀ b i, |x b i| ≤ β)
    (hV : 0 < Fintype.card B * κ * β ^ 2) (ht : 0 ≤ t) :
    (𝔼 s, if ∃ u, t < |signedSum (fun p : B × Fin d ↦
      c p.1 p.2 * negacyclicShift (x p.1) p.2 u) s| then (1 : ℝ) else 0) ≤
      2 * d * exp (-(t ^ 2) / (2 * (Fintype.card B * κ * β ^ 2))) := by
  have hs (u : Fin d) (b : B) (v : Fin d) : |negacyclicShift (x b) v u| ≤ β := by
    unfold negacyclicShift
    split <;> simpa using hx b (u - v)
  convert prob_exists_abs_signedSum_mul_gt_le c
    (fun u b v ↦ negacyclicShift (x b) v u) hc hs hV ht using 1
  · apply expect_congr rfl
    intro s _
    congr 1
  · rw [Fintype.card_fin]

end ArkLib.Lattices
