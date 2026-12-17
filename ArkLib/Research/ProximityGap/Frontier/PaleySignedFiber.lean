/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Simultaneous sign recovery on a Paley fiber

The parity checks of the signed orders give a polynomial of degree at most
half the number of nonzero field elements. The squares fix a single sign
for all evaluations, even when some entries are zero.
-/

namespace ProximityGap.PaleySignedFiber

open Finset Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- Convert d parity checks on a word of length 2d+1 to a low-degree interpolant. -/
theorem checks {d : ℕ} (hd : 0 < d) (hc : Fintype.card K = 2 * d + 1)
    (w : K → K) (hw : ∀ j < d, ∑ s : K, w s * s ^ j = 0) :
    ∃ W : K[X], W.natDegree ≤ d ∧ ∀ t : K, W.eval t = w t := by
  classical
  let W : K[X] := ∑ s : K, C (w s) * (1 - (X + C (-s)) ^ (2 * d))
  refine ⟨W, ?_, ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have h0 : k ≠ 0 := by omega
    have h1 : 2 * d - k < d := by omega
    unfold W
    rw [finsetSum_coeff]
    calc
      _ = (∑ s : K, w s * s ^ (2 * d - k)) *
          (-((-1 : K) ^ (2 * d - k)) * ((2 * d).choose k : K)) := by
        rw [sum_mul]
        refine sum_congr rfl fun s _ => ?_
        rw [coeff_C_mul, coeff_sub, coeff_one, ite_eq_right h0, coeff_X_add_C_pow,
          neg_pow]
        ring
      _ = 0 := by rw [hw _ h1, zero_mul]
  · intro t
    unfold W
    rw [eval_finsetSum, sum_eq_single t]
    · simp [show 2 * d ≠ 0 by omega]
    · intro s _ hst
      have he := FiniteField.pow_card_sub_one_eq_one (t - s) (sub_ne_zero.mpr hst.symm)
      rw [hc, Nat.add_sub_cancel] at he
      simp only [eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_add, eval_X,
        ← sub_eq_add_neg, he, sub_self, mul_zero]
    · simp

/-- The conclusion uses a common sign, including on the zero coordinates. -/
theorem common_sign {d : ℕ} (hd : 0 < d) (hc : Fintype.card K = 2 * d + 1)
    (w : K → K) (hw : ∀ j < d, ∑ s : K, w s * s ^ j = 0)
    (G : K[X]) (hg : G.natDegree ≤ d) (hs : ∀ s : K, w s ^ 2 = G.eval s ^ 2) :
    (∀ s, w s = G.eval s) ∨ (∀ s, w s = -G.eval s) := by
  obtain ⟨W, hW, evalW⟩ := checks hd hc w hw
  have low (P : K[X]) (hP : P.natDegree ≤ d) :
      (P ^ 2).degree < ((univ : Finset K).card : WithBot ℕ) := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [card_univ, hc]
    apply Nat.cast_lt.mpr
    rw [natDegree_pow]
    omega
  have he : W ^ 2 = G ^ 2 := by
    refine eq_of_degrees_lt_of_eval_finset_eq univ (low W hW) (low G hg) ?_
    intro s _
    rw [eval_pow, eval_pow, evalW, hs]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact Or.inl fun s => by rw [← evalW, h]
  · exact Or.inr fun s => by rw [← evalW, h, eval_neg]

#print axioms checks
#print axioms common_sign

end ProximityGap.PaleySignedFiber
