/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank, interpolation and counting for a common parameter

The mathematical input is generic contraction of the ordinary diagonal spaces
and the two pencil edges, followed by interpolation on the active parameters.
-/
namespace ProximityGap.CommonWordInverse

/-- For dimensions r = i+2 and s = j+1 the full-rank pencil obstruction
costs at least choose(r+s-2,r-1) relative to the shared label ceiling. -/
theorem pencil_deficit (T : ℕ → ℕ → ℕ)
    (left : ∀ j, T 0 j + (j + 1) ≤ (j + 3).choose 2)
    (bottom : ∀ i, T i 0 ≤ i + 2)
    (step : ∀ i j, T (i + 1) (j + 1) ≤ T i (j + 1) + T (i + 1) j)
    (i j : ℕ) :
    T i j + (i + j + 1).choose (i + 1) ≤ (i + j + 3).choose (i + 2) := by
  induction i generalizing j with
  | zero => simpa using left j
  | succ i ih =>
    induction j with
    | zero =>
      have h := bottom (i + 1)
      simp only [Nat.add_zero, Nat.choose_self, Nat.choose_succ_self_right]
      omega
    | succ j hj =>
      have hi := ih (j + 1)
      have h := step i j
      have a : (i + 1 + (j + 1) + 1).choose (i + 1 + 1) =
          (i + (j + 1) + 1).choose (i + 1) + (i + 1 + j + 1).choose (i + 1 + 1) := by
        rw [show i + 1 + (j + 1) + 1 = i + (j + 1) + 1 + 1 by omega,
          Nat.choose_succ_succ, show i + 1 + j + 1 = i + (j + 1) + 1 by omega]
      have b : (i + 1 + (j + 1) + 3).choose (i + 1 + 2) =
          (i + (j + 1) + 3).choose (i + 2) + (i + 1 + j + 3).choose (i + 1 + 2) := by
        rw [show i + 1 + (j + 1) + 3 = i + (j + 1) + 3 + 1 by omega,
          show i + 1 + 2 = i + 2 + 1 by omega, Nat.choose_succ_succ,
          show i + 1 + j + 3 = i + (j + 1) + 3 by omega]
      rw [a, b]
      omega

/-- If every plain decoder had disjoint (r-1)-subsets, or one active value
belonged to all plain decoders, the plain count would contradict this estimate.
The second conclusion is used for s at least two. -/
theorem plain_density (r s D E M p : ℚ) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hE : 0 ≤ E) (hchoose : E * (r + s) * (r + s - 1) = D * r * s)
    (hdense : D - E < M) (hcount : p + (r + 1) * (M - p) ≤ D) :
    D < (s + 1) * p ∧ (2 ≤ s → (r + s) * (D - p) < D * s) := by
  have hr' : 0 < r := by linarith
  have hs' : 0 < s := by linarith
  have h : r * (D - p) < (r + 1) * E := by
    linarith [mul_lt_mul_of_pos_left hdense (show 0 < r + 1 by linarith)]
  constructor
  · have hbound : (r + 1) * (s + 1) ≤ (r + s) * (r + s - 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs),
        sq_nonneg (r - 2), sq_nonneg (s - 1)]
    have ht := mul_lt_mul_of_pos_right h (show 0 < s + 1 by linarith)
    apply lt_of_mul_lt_mul_left _ hr'.le
    linarith [mul_le_mul_of_nonneg_left hbound hE]
  · intro hs2
    have ht := mul_lt_mul_of_pos_right h (show 0 < r + s by linarith)
    have hu := mul_le_mul_of_nonneg_left (show r + 1 ≤ r + s - 1 by linarith)
      (mul_nonneg hE (show 0 ≤ r + s by linarith))
    apply lt_of_mul_lt_mul_left _ hr'.le
    linarith

/-- At A = 549453955 the necessary full fibres cannot fit for N at least 86. -/
theorem half_capacity (n h : ℕ) (hn : 86 ≤ n) (hg : 12583044 ≤ h) :
    2 ^ 30 < n * h :=
  lt_of_lt_of_le (by decide : 2 ^ 30 < 86 * 12583044) (Nat.mul_le_mul hn hg)

open Polynomial

/-- In progression coordinates, closure of the common word times every
locator under the product space bounds the number of active values. It
suffices to have two different decoders, each with r distinct agreements.
The injections can mark different positions. -/
theorem active_bound {F I : Type} [Field F] [Fintype I] {r s : ℕ} (hr : 0 < r)
    (t : I ↪ F) (w : I → F) (P : ℕ → F[X])
    (deg : ∀ j ≤ s, (P j).natDegree < r + s)
    (lift : ∀ j ≤ s, ∀ i, (P j).eval (t i) = (t i) ^ j * w i)
    {f g : F[X]} (hne : f ≠ g) (df : f.natDegree < r) (dg : g.natDegree < r)
    (a b : Fin r ↪ I) (fa : ∀ i, f.eval (t (a i)) = w (a i))
    (gb : ∀ i, g.eval (t (b i)) = w (b i)) :
    Fintype.card I ≤ r + s := by
  by_contra! h
  have eq (j : ℕ) (hj : j ≤ s) : P j = X ^ j * P 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hjs : j ≤ s := by omega
      rw [pow_succ', mul_assoc, ← ih hjs]
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := t) t.injective
      · intro i
        rw [eval_mul, eval_X, lift _ hj, lift _ hjs, pow_succ', mul_assoc]
      · have hu := natDegree_mul_le (p := (X : F[X])) (q := P j)
        rw [natDegree_X] at hu
        have := deg j hjs
        exact max_lt (lt_trans (deg _ hj) h) (by omega)
  have low : (P 0).natDegree < r := by
    by_cases hp : P 0 = 0
    · simpa [hp] using hr
    have hi := deg s le_rfl
    rw [eq s le_rfl, natDegree_X_pow_mul s hp] at hi
    omega
  have unique (u : F[X]) (du : u.natDegree < r) (c : Fin r ↪ I)
      (hu : ∀ i, u.eval (t (c i)) = w (c i)) : u = P 0 := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := c.trans t) (c.trans t).injective
    · intro i
      change u.eval (t (c i)) = (P 0).eval (t (c i))
      rw [hu, lift 0 (Nat.zero_le _), pow_zero, one_mul]
    · rw [Fintype.card_fin]
      exact max_lt du low
  exact hne ((unique f df a fa).trans (unique g dg b gb).symm)

#print axioms ProximityGap.CommonWordInverse.active_bound
#print axioms ProximityGap.CommonWordInverse.pencil_deficit
#print axioms ProximityGap.CommonWordInverse.plain_density
#print axioms ProximityGap.CommonWordInverse.half_capacity
end ProximityGap.CommonWordInverse
