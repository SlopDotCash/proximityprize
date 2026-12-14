/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedCurvature
import Mathlib.Algebra.BigOperators.Field

/-! # The weighted rank debit over all tuples and all sites

The positive tuple contributes its available ordinate exponents and
ungraded promotion function. The rank estimate is uniform in the
tuple set, and the rounded orders need only stay below the real shifts.
-/

set_option autoImplicit false
open Finset

namespace ProximityGap.GradedCurvature

structure Row where
  G : ℕ
  c : ℕ
  s : Finset ℕ
  δ : ℕ → ℕ
  allowed : ∀ b ∈ s, 3*b ≤ G
  increasing : Monotone δ

variable {ι κ : Type*} (I : Finset ι) (r : ι → Row)

noncomputable def Row.order (R : Row) : ℕ → ℝ := level R.G R.c R.δ

noncomputable def rank (m : ℝ) : ℝ :=
  ∑ i ∈ I, ∑ b ∈ (r i).s, max (m-(r i).order b) 0

noncomputable def slope (m : ℝ) : ℝ :=
  ∑ i ∈ I, ∑ b ∈ (r i).s, if (r i).order b < m then (1:ℝ) else 0

theorem rank_mono : Monotone (rank I r) := by
  intro x y h
  exact sum_le_sum fun i _ => sum_le_sum fun b _ => max_le_max (sub_le_sub h le_rfl) le_rfl

theorem rank_change (m z a v : ℝ) (ha : 1/2 ≤ a) (hv : 0 ≤ v)
    (hb : ∀ u : ℝ, 0 ≤ u → 2*u ≤ u^2+2*(a*u+v)) :
    rank I r (m+z) ≤ rank I r m + z*slope I r m +
      I.card * (9*z^2/14 + 3*a*|z| + 15*v) := by
  have h := sum_le_sum (s := I) fun i _ =>
    tuple_bound (r i).s (c := (r i).c) (r i).increasing (r i).allowed m z a v ha hv hb
  simp only [bend, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  unfold rank slope Row.order
  linarith only [h]

/-- Original curvature bound. -/
theorem curvature (m z : ℝ) :
    rank I r (m+z) ≤ rank I r m + z*slope I r m + I.card * (9*z^2/14 + 3*|z|) := by
  simpa using rank_change I r m z 1 0 (by norm_num) le_rfl
    (by intro u hu; nlinarith [sq_nonneg u])

/-- The linear penalty can be halved for a fixed additive correction. -/
theorem curvature_sharp (m z : ℝ) :
    rank I r (m+z) ≤ rank I r m + z*slope I r m +
      I.card * (9*z^2/14 + 3*(1/2)*|z| + 15*(1/8)) := by
  exact rank_change I r m z _ _ le_rfl (by norm_num)
    (by intro u hu; nlinarith only [sq_nonneg (u-1/2)])

theorem debit (S : Finset κ) (m a v : ℝ) (z y : κ → ℝ)
    (ha : 1/2 ≤ a) (hv : 0 ≤ v)
    (hb : ∀ u : ℝ, 0 ≤ u → 2*u ≤ u^2+2*(a*u+v))
    (hround : ∀ x ∈ S, y x ≤ m+z x)
    (hzero : ∑ x ∈ S, z x = 0)
    {V L : ℝ} (hsq : ∑ x ∈ S, (z x)^2 ≤ S.card * V)
    (habs : ∑ x ∈ S, |z x| ≤ S.card * L) :
    ∑ x ∈ S, rank I r (y x) ≤ S.card * rank I r m +
      I.card * S.card * (9*V/14 + 3*a*L + 15*v) := by
  have h := sum_le_sum (s := S) fun x hx =>
    (rank_mono I r (hround x hx)).trans (rank_change I r m (z x) a v ha hv hb)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, hzero, zero_mul, add_zero,
    ← mul_sum, ← sum_div] at h
  apply h.trans
  apply add_le_add le_rfl
  rw [mul_assoc (I.card : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith only [hsq, mul_le_mul_of_nonneg_left habs (by linarith : 0 ≤ a)]

/-- Weighted interpolation with the parameters in the signed comparison. -/
theorem weighted (S : Finset κ) (m l V : ℝ) (z y : κ → ℝ)
    (hround : ∀ x ∈ S, y x ≤ m+z x)
    (hzero : ∑ x ∈ S, z x = 0)
    (hsq : ∑ x ∈ S, (z x)^2 ≤ S.card * (l^2*V))
    (habs : ∑ x ∈ S, |z x| ≤ S.card * (l/30)) :
    ∑ x ∈ S, rank I r (y x) ≤ S.card * rank I r m +
      I.card * S.card * (9*l^2*V/14 + 3*l/30) := by
  have h := debit I r S m 1 0 z y (by norm_num) le_rfl
    (by intro u hu; nlinarith [sq_nonneg u]) hround hzero hsq habs
  exact h.trans_eq (by ring)

#print axioms curvature
#print axioms curvature_sharp
#print axioms weighted

end ProximityGap.GradedCurvature
