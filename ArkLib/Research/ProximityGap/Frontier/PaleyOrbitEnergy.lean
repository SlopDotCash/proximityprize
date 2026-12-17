/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A moment estimate for blocks grouped by their relative position

A nonnegative squared block norm has two upper bounds, one from its
unrestricted position and one from the density of its two supports.
Grouping by position after applying the power mean retains the squared
mass of the density distribution rather than its maximum.
-/

namespace ProximityGap.PaleyOrbitEnergy

open Finset

variable {ι G : Type*} [DecidableEq G] [Fintype G]

noncomputable def mass (T : Finset ι) (g : ι → G) (a : ι → ℝ) (u : G) : ℝ :=
  ∑ i ∈ T, if g i = u then a i else 0

/-- Group a weighted sum by its position. -/
theorem regroup (T : Finset ι) (g : ι → G) (L : G → ℝ) (w : ι → ℝ) :
    (∑ i ∈ T, w i * L (g i)) = ∑ u, mass T g w u * L u := by
  simp only [mass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := (univ : Finset G))]
  simp

/-- Interpolate between density and the complete position moment. -/
theorem block_moment (T : Finset ι) (g : ι → G) (a w : ι → ℝ)
    (L : G → ℝ) (l : ℕ) (hw : ∀ i ∈ T, 0 ≤ w i)
    (ha : ∀ i ∈ T, w i ≤ a i) (hL : ∀ i ∈ T, w i ≤ L (g i) ^ 2) :
    (∑ i ∈ T, w i) ^ (2 * (l + 1)) ≤
      (T.card : ℝ) ^ (2 * l) * (∑ u, mass T g a u ^ 2) * ∑ u, L u ^ (4 * l) := by
  have hp : (∑ i ∈ T, w i ^ (l + 1)) ≤ ∑ i ∈ T, a i * (L (g i) ^ 2) ^ l := by
    refine sum_le_sum fun i hi => ?_
    rw [pow_succ']
    exact mul_le_mul (ha i hi) (pow_le_pow_left₀ (hw i hi) (hL i hi) l)
      (pow_nonneg (hw i hi) _) ((hw i hi).trans (ha i hi))
  rw [regroup T g (fun u => (L u ^ 2) ^ l) a] at hp
  have hb := (pow_sum_le_card_mul_sum_pow hw l).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))
  have hc := sum_mul_sq_le_sq_mul_sq univ (mass T g a) (fun u => (L u ^ 2) ^ l)
  have he (u : G) : ((L u ^ 2) ^ l) ^ 2 = L u ^ (4 * l) := by
    rw [← pow_mul, ← pow_mul, show 2 * (l * 2) = 4 * l by ring]
  simp only [he] at hc
  rw [mul_comm 2 (l + 1), pow_mul, mul_comm 2 l, pow_mul, mul_assoc]
  refine (pow_le_pow_left₀ (pow_nonneg (sum_nonneg hw) _) hb 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

omit [DecidableEq G] in
/-- Squared mass cannot increase under an average of permutations
followed by pointwise restriction to smaller nonnegative weights. -/
theorem smooth (J : Finset ι) (hj : J.Nonempty) (σ : ι → Equiv.Perm G)
    (a b : G → ℝ) (ha : ∀ u, 0 ≤ a u)
    (h : ∀ u, (J.card : ℝ) * a u ≤ ∑ i ∈ J, b (σ i u)) :
    (∑ u, a u ^ 2) ≤ ∑ u, b u ^ 2 := by
  have hJ : (0 : ℝ) < J.card := by exact_mod_cast card_pos.mpr hj
  apply le_of_mul_le_mul_left _ (pow_pos hJ 2)
  calc
    _ ≤ (J.card : ℝ) * ∑ u, ∑ i ∈ J, b (σ i u) ^ 2 := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [← mul_pow]
      refine (pow_le_pow_left₀ (mul_nonneg hJ.le (ha u)) (h u) 2).trans ?_
      simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun i => b (σ i u))
    _ = _ := by
      rw [sum_comm (s := (univ : Finset G))]
      have he (i : ι) : (∑ u, b (σ i u) ^ 2) = ∑ u, b u ^ 2 :=
        Equiv.sum_comp (σ i) (fun u => b u ^ 2)
      simp_rw [he]
      rw [sum_const, nsmul_eq_mul]
      ring

/-- Expand a signed Gram matrix before passing to absolute values.
For complex scalars use the conjugate of the first array as the second. -/
theorem gram_swap {κ R : Type*} [CommSemiring R] (T : Finset ι) (I : Finset κ)
    (f g : κ → ι → R) :
    (∑ z ∈ T, ∑ w ∈ T,
      (∑ i ∈ I, f i z * g i w) * ∑ j ∈ I, g j z * f j w) =
      ∑ i ∈ I, ∑ j ∈ I,
        (∑ z ∈ T, f i z * g j z) * ∑ w ∈ T, g i w * f j w := by
  simp only [sum_mul, mul_sum]
  conv_lhs =>
    arg 2
    ext z
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2
    ext z
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  ac_rfl

/-- Weighted Chebyshev for adjacent powers, by pairing both orders. -/
theorem weighted_step (T : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hf : ∀ i ∈ T, 0 ≤ f i) (d : ℕ) :
    (∑ i ∈ T, w i * f i ^ d) * (∑ i ∈ T, w i * f i) ≤
      (∑ i ∈ T, w i) * ∑ i ∈ T, w i * f i ^ (d + 1) := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by positivity)
  rw [two_mul, two_mul]
  conv_lhs => rhs; rw [mul_comm]
  conv_rhs => rhs; rw [mul_comm]
  simp only [sum_mul, mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hp : 0 ≤ (f i ^ d - f j ^ d) * (f i - f j) := by
    rcases le_total (f i) (f j) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (hf i hi) h d)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hf j hj) h d)) (sub_nonneg.mpr h)
  rw [← sub_nonneg]
  convert mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) hp using 1
  ring

/-- Power means with nonnegative, unnormalized weights. -/
theorem weighted_power (T : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hf : ∀ i ∈ T, 0 ≤ f i) (l : ℕ) :
    (∑ i ∈ T, w i * f i) ^ (l + 1) ≤
      (∑ i ∈ T, w i) ^ l * ∑ i ∈ T, w i * f i ^ (l + 1) := by
  have hw' := sum_nonneg hw
  have ha := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi)
  have h (k : ℕ) : (∑ i ∈ T, w i * f i) ^ (k + 1) ≤
      (∑ i ∈ T, w i) ^ k * ∑ i ∈ T, w i * f i ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ _ (k + 1)]
      refine (mul_le_mul_of_nonneg_right ih ha).trans ?_
      rw [mul_assoc, pow_succ _ k, mul_assoc]
      exact mul_le_mul_of_nonneg_left (weighted_step T w f hw hf (k + 1)) (pow_nonneg hw' _)
  exact h l

/-- Interpolate between total mass, its squared mass and the complete
moment. The power of the total mass vanishes for the second moment. -/
theorem gram_holder (T : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hf : ∀ i ∈ T, 0 ≤ f i) (l : ℕ) :
    (∑ i ∈ T, w i * f i) ^ (2 * (l + 1)) ≤
      (∑ i ∈ T, w i) ^ (2 * l) * (∑ i ∈ T, w i ^ 2) *
        ∑ i ∈ T, f i ^ (2 * (l + 1)) := by
  have ha := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi)
  have hc := sum_mul_sq_le_sq_mul_sq T w (fun i => f i ^ (l + 1))
  rw [mul_comm 2 (l + 1), pow_mul, mul_comm 2 l, pow_mul, mul_assoc]
  simp only [pow_mul _ (l + 1) 2]
  refine (pow_le_pow_left₀ (pow_nonneg ha _) (weighted_power T w f hw hf l) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

/-- Keep the signed correlation in the final squared mass. Use
w times f for the modulus of the averaged correlation. -/
theorem signed_holder (T : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hf : ∀ i ∈ T, 0 ≤ f i) (d : ℕ) :
    (∑ i ∈ T, w i * f i) ^ ((2 * d + 1) * 2) ≤
      (∑ i ∈ T, w i) ^ (2 * d * 2) * (∑ i ∈ T, (w i * f i) ^ 2) *
        ∑ i ∈ T, f i ^ (2 * d * 2) := by
  have ha := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi)
  have hp := weighted_power T w f hw hf (2 * d)
  have hc := sum_mul_sq_le_sq_mul_sq T (fun i => w i * f i) (fun i => f i ^ (2 * d))
  conv_rhs at hp =>
    simp only [pow_succ' _ (2 * d), ← mul_assoc]
  rw [pow_mul, pow_mul _ (2 * d) 2, mul_assoc]
  simp only [pow_mul _ (2 * d) 2]
  refine (pow_le_pow_left₀ (pow_nonneg ha _) hp 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

#print axioms gram_swap
#print axioms weighted_step
#print axioms weighted_power
#print axioms gram_holder
#print axioms signed_holder
#print axioms regroup
#print axioms block_moment
#print axioms smooth

end ProximityGap.PaleyOrbitEnergy
