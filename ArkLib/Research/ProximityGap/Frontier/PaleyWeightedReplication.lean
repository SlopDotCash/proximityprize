/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Restricting a biased rectangle before replication (`paley-weighted-replication.md`)

Standalone Mathlib-only formalization of the exact replication-cost lower bound `(2)` and the
directed-edge disjoint-matching bound from
`docs/research/proximity-gap/paley-weighted-replication.md`:

1. **`replication_cost_lower_bound`:** for finite sets of centers (`Z`) and shifts (`I`) with
   `2 ≤ m`, `0 ≤ C`, weights `w : I → ℝ` (`0 ≤ w i`, `∑ i, w i = 1`, `q = ∑ i, w i ^ 2`),
   row occupancies `r : Z → ℝ` (`0 ≤ r z`, `∑ z, r z = m`, `∑ z, r z ^ 2 ≤ m * q + C * (1 - q)`),
   reconstruction weights `h : Z → ℝ` (`0 ≤ h z`, `L = (∑ z, h z ^ 2) / m`, `0 < L`,
   `m ≤ ∑ z, Real.sqrt (r z) * h z`), and block norms `Rnorm : Z → ℝ` satisfying
   `Real.sqrt ((m - 1) * max q (1 / m)) ≤ Rnorm z`, proves:
   - `(∑ z, Real.sqrt (r z) * h z) ^ 4 ≤ (∑ z, r z ^ 2) * (∑ z, h z ^ 2) * (∑ z, h z) ^ 2`
     (via two applications of Cauchy-Schwarz),
   - `m * q + C * (1 - q) ≤ (1 + C) * m * max q (1 / m)`,
   - `Real.sqrt ((1 - 1 / (m : ℝ)) / ((1 + C) * L)) ≤ (Real.sqrt m * ∑ z, Rnorm z * h z) / m ^ 2`.
2. **`directed_edge_matching_bound`:** deleting a directed edge and all edges incident to its
   endpoints removes at most `3` edges in a graph of indegree and outdegree at most `1`, so
   `3 * k + 2 < overlap` implies at least `k` disjoint non-fixed edges (`k ≤ (overlap - 1) / 3`).
3. **`replication_weight_sq_le_max`:** for nonnegative `w : Fin n → ℝ` with `∑ i, w i = 1`,
   `∑ i, w i ^ 2 ≤ w i_max` for any maximizer `i_max`.

This file does NOT formalize the hypergeometric thinning probability union bound `(1)` over
`PGL_2(F_p)` or the Frobenius lower bound `‖R_z‖^2 ≥ (m - 1) * max(q, 1 / m)` for the projective
determinant character matrix (taken as hypothesis `hRnorm`).
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyWeightedReplication

/-! ### 1. Exact replication-cost lower bound (2) -/

theorem replication_cost_lower_bound {Z I : Type*} [Fintype Z] [Fintype I]
    (m : ℕ) (hm : 2 ≤ m) (C : ℝ) (hC : 0 ≤ C)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (r h Rnorm : Z → ℝ) (hr : ∀ z, 0 ≤ r z) (hh : ∀ z, 0 ≤ h z)
    (hr2 : ∑ z, r z ^ 2 ≤ (m : ℝ) * (∑ i, w i ^ 2) + C * (1 - ∑ i, w i ^ 2))
    (hrec : (m : ℝ) ≤ ∑ z, Real.sqrt (r z) * h z)
    (hLpos : 0 < (∑ z, h z ^ 2) / (m : ℝ))
    (hRnorm : ∀ z, Real.sqrt (((m : ℝ) - 1) * max (∑ i, w i ^ 2) (1 / (m : ℝ))) ≤ Rnorm z) :
    let q : ℝ := ∑ i, w i ^ 2
    let L : ℝ := (∑ z, h z ^ 2) / (m : ℝ)
    let cost : ℝ := Real.sqrt (m : ℝ) * ∑ z, Rnorm z * h z
    (∑ z, Real.sqrt (r z) * h z) ^ 4 ≤
      (∑ z, r z ^ 2) * (∑ z, h z ^ 2) * (∑ z, h z) ^ 2 ∧
    (m : ℝ) * q + C * (1 - q) ≤ (1 + C) * (m : ℝ) * max q (1 / (m : ℝ)) ∧
    Real.sqrt ((1 - 1 / (m : ℝ)) / ((1 + C) * L)) ≤ cost / (m : ℝ) ^ 2 := by
  dsimp only
  set q : ℝ := ∑ i, w i ^ 2
  set L : ℝ := (∑ z, h z ^ 2) / (m : ℝ)
  set cost : ℝ := Real.sqrt (m : ℝ) * ∑ z, Rnorm z * h z
  set M : ℝ := max q (1 / (m : ℝ))
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  have hq_le1 : q ≤ 1 := by
    have h1 : ∀ i : I, w i ≤ 1 := fun i =>
      (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans_eq hwsum
    calc ∑ i, w i ^ 2 ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => by
          have := hw i; have := h1 i; nlinarith
      _ = 1 := hwsum
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right q (1 / (m : ℝ)))
  -- Step 1: Double Cauchy-Schwarz gives (∑ √r * h)^4 ≤ (∑ r^2) * (∑ h^2) * (∑ h)^2.
  have hcs1 : (∑ z, Real.sqrt (r z) * h z) ^ 2 ≤
      (∑ z, r z * h z) * (∑ z, h z) := by
    have heq : ∀ z, Real.sqrt (r z) * h z =
        (Real.sqrt (r z) * Real.sqrt (h z)) * Real.sqrt (h z) := fun z => by
      rw [mul_assoc, Real.mul_self_sqrt (hh z)]
    simp_rw [heq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun z : Z => Real.sqrt (r z) * Real.sqrt (h z)) (fun z : Z => Real.sqrt (h z))
    have hl : (∑ z : Z, (Real.sqrt (r z) * Real.sqrt (h z)) ^ 2) = ∑ z : Z, r z * h z :=
      Finset.sum_congr rfl fun z _ => by rw [mul_pow, Real.sq_sqrt (hr z), Real.sq_sqrt (hh z)]
    have hr' : (∑ z : Z, (Real.sqrt (h z)) ^ 2) = ∑ z : Z, h z :=
      Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hh z)
    rwa [hl, hr'] at hcs
  have hcs2 : (∑ z, r z * h z) ^ 2 ≤ (∑ z, r z ^ 2) * (∑ z, h z ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r h
  have hholder : (∑ z, Real.sqrt (r z) * h z) ^ 4 ≤
      (∑ z, r z ^ 2) * (∑ z, h z ^ 2) * (∑ z, h z) ^ 2 := by
    have h1_nn : 0 ≤ ∑ z, Real.sqrt (r z) * h z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (Real.sqrt_nonneg _) (hh z)
    have h2_nn : 0 ≤ ∑ z, h z := Finset.sum_nonneg fun z _ => hh z
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    rw [show ((∑ z, Real.sqrt (r z) * h z) ^ 2) ^ 2 = (∑ z, Real.sqrt (r z) * h z) ^ 4 by ring,
      mul_pow] at hsq
    have hm2 := mul_le_mul_of_nonneg_right hcs2 (sq_nonneg (∑ z, h z))
    linarith
  -- Step 2: m*q + C*(1-q) ≤ (1 + C) * m * M.
  have hr2_ub : (m : ℝ) * q + C * (1 - q) ≤ (1 + C) * (m : ℝ) * M := by
    have hqM : q ≤ M := le_max_left q (1 / (m : ℝ))
    have h1M : 1 ≤ (m : ℝ) * M := by
      have : 1 / (m : ℝ) ≤ M := le_max_right q (1 / (m : ℝ))
      have := mul_le_mul_of_nonneg_left this hmpos.le
      have hsimp : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hmpos.ne']
      linarith
    have h1q : 1 - q ≤ (m : ℝ) * M := by linarith
    nlinarith
  -- Step 3: Square the final inequality.
  have hcost_lb : Real.sqrt (m : ℝ) * Real.sqrt (((m : ℝ) - 1) * M) * ∑ z, h z ≤ cost := by
    dsimp only [cost]
    have h1 : Real.sqrt (((m : ℝ) - 1) * M) * ∑ z, h z ≤ ∑ z, Rnorm z * h z := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hRnorm z) (hh z)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (m : ℝ))
    linarith
  have hmain : Real.sqrt ((1 - 1 / (m : ℝ)) / ((1 + C) * L)) ≤ cost / (m : ℝ) ^ 2 := by
    have hcost_nn : 0 ≤ cost / (m : ℝ) ^ 2 :=
      div_nonneg (le_trans (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun z _ => hh z)) hcost_lb) (sq_nonneg _)
    rw [Real.sqrt_le_iff]
    refine ⟨hcost_nn, ?_⟩
    have hm4 : (m : ℝ) ^ 4 ≤ (∑ z, r z ^ 2) * (∑ z, h z ^ 2) * (∑ z, h z) ^ 2 :=
      (pow_le_pow_left₀ hmpos.le hrec 4).trans hholder
    have hsh2 : ∑ z, h z ^ 2 = (m : ℝ) * L := by
      dsimp only [L]; field_simp [hmpos.ne']
    have hr2_full : ∑ z, r z ^ 2 ≤ (1 + C) * (m : ℝ) * M := hr2.trans hr2_ub
    have hprod_le : (∑ z, r z ^ 2) * (∑ z, h z ^ 2) * (∑ z, h z) ^ 2 ≤
        ((1 + C) * (m : ℝ) * M) * ((m : ℝ) * L) * (∑ z, h z) ^ 2 := by
      rw [hsh2]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right hr2_full (mul_nonneg hmpos.le hLpos.le)
    have h4 : (m : ℝ) ^ 4 ≤ (1 + C) * L * (m : ℝ) ^ 2 * M * (∑ z, h z) ^ 2 := by linarith
    have hcost_sq : (m : ℝ) * (((m : ℝ) - 1) * M) * (∑ z, h z) ^ 2 ≤ cost ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun z _ => hh z)) hcost_lb 2
      have hL : (Real.sqrt (m : ℝ) * Real.sqrt (((m : ℝ) - 1) * M) * ∑ z, h z) ^ 2 =
          (m : ℝ) * (((m : ℝ) - 1) * M) * (∑ z, h z) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hmpos.le,
          Real.sq_sqrt (mul_nonneg hm1.le hMpos.le)]
      linarith
    have hden_pos : 0 < (1 + C) * L := mul_pos (by linarith) hLpos
    rw [div_pow, div_le_div_iff₀ hden_pos (by positivity)]
    have hgoal_eq : (1 - 1 / (m : ℝ)) * ((m : ℝ) ^ 2) ^ 2 = ((m : ℝ) - 1) * (m : ℝ) ^ 3 := by
      field_simp [hmpos.ne']
    rw [hgoal_eq]
    have h4' : (m : ℝ) ^ 2 ≤ (1 + C) * L * M * (∑ z, h z) ^ 2 := by
      have hm2pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hmpos
      nlinarith
    have h2 : (m : ℝ) * (((m : ℝ) - 1) * M) * (∑ z, h z) ^ 2 * ((1 + C) * L) ≤
        cost ^ 2 * ((1 + C) * L) := mul_le_mul_of_nonneg_right hcost_sq hden_pos.le
    have h3 : ((m : ℝ) - 1) * (m : ℝ) ^ 3 ≤
        (m : ℝ) * (((m : ℝ) - 1) * M) * (∑ z, h z) ^ 2 * ((1 + C) * L) := by
      have hfactor : ((m : ℝ) - 1) * (m : ℝ) ≥ 0 := mul_nonneg hm1.le hmpos.le
      nlinarith
    exact h3.trans h2
  exact ⟨hholder, hr2_ub, hmain⟩

/-! ### 2. Directed-edge matching bound and weight-square bound -/

theorem directed_edge_matching_bound (k overlap : ℕ) (h : 3 * k + 2 < overlap) :
    k ≤ (overlap - 1) / 3 := by
  omega

theorem replication_weight_sq_le_max {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (imax : Fin n)
    (hmax : ∀ i, w i ≤ w imax) :
    ∑ i, w i ^ 2 ≤ w imax := by
  calc ∑ i, w i ^ 2 ≤ ∑ i, w imax * w i :=
        Finset.sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hmax i) (hw i)
    _ = w imax * ∑ i, w i := (Finset.mul_sum _ _ _).symm
    _ = w imax := by rw [hsum, mul_one]

end ArkLib.Research.ProximityGap.Frontier.PaleyWeightedReplication
