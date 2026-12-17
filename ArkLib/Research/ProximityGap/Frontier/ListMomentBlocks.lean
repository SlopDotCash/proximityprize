/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.DyadicFoldedNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Integer lifts of sparse odd Fourier sums on a dyadic block

The large number of *zero* frequencies in the dual of the moment map
makes a nonzero integer lift expensive. This applies separately to
each coset, before any absolute values are taken in the subset count.
-/

set_option autoImplicit false
namespace ProximityGap.ListMomentBlocks
open Finset

variable {m p : ℕ} [Fact p.Prime]

/-- Orthogonality between distinct roots of the same negacyclic polynomial. -/
private theorem pair_sum {u v : ZMod p} (hu : u ^ m = -1) (hv : v ^ m = -1)
    (hne : u ≠ v) (hm : 0 < m) :
    (∑ i : Fin m, (u⁻¹) ^ i.val * v ^ i.val) = 0 := by
  have h0 : u ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne'] at hu
    simp at hu
  have hr : u⁻¹ * v ≠ 1 := by
    intro eq
    exact hne (by simpa [h0] using (congrArg (fun z => u * z) eq).symm)
  simp_rw [← mul_pow]
  rw [Fin.sum_univ_eq_sum_range]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hr)
  rw [zero_mul, geom_sum_mul, mul_pow, inv_pow, hu, hv]
  simp

/-- A sparse spectrum forces vanishing of the integer lift's polynomial
at all complementary nodes after reduction. -/
theorem complementary_zeros (node : Fin m → ZMod p) (inj : Function.Injective node)
    (odd : ∀ j, node j ^ m = -1) (S : Finset (Fin m)) (c : Fin m → ZMod p)
    (a : Fin m → ℤ)
    (rep : ∀ i, (a i : ZMod p) = ∑ j ∈ S, c j * (node j)⁻¹ ^ i.val)
    (j : Fin m) (hj : j ∉ S) :
    ∑ i, (a i : ZMod p) * node j ^ i.val = 0 := by
  simp_rw [rep, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  rw [← mul_sum, pair_sum (odd k) (odd j) (fun h => hj (inj h ▸ hk))
    (Nat.zero_lt_of_lt j.isLt), mul_zero]

/-- A nonzero mode prevents the whole lifted block from being zero. -/
theorem nonzero_lift (node : Fin m → ZMod p) (inj : Function.Injective node)
    (S : Finset (Fin m)) (c : Fin m → ZMod p)
    (a : Fin m → ℤ)
    (rep : ∀ i, (a i : ZMod p) = ∑ j ∈ S, c j * (node j)⁻¹ ^ i.val)
    (live : ∃ j ∈ S, c j ≠ 0) : a ≠ 0 := by
  classical
  intro zero
  let d := fun j => if j ∈ S then c j else 0
  have dd : d = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun j => (node j)⁻¹) (fun i j e => inj (inv_injective e))
    intro i
    simpa [d, ite_mul, ← sum_filter, zero] using (rep i).symm
  obtain ⟨j, hj, nz⟩ := live
  exact nz (by simpa [d, hj] using congrFun dd j)

/-- For a block of length 2m, the m paired differences have squared
energy at least half the squared modulus when p^(2|S|) ≤ 2^m. -/
theorem lift_energy {k : ℕ} (node : Fin (2 ^ k) → ZMod p)
    (inj : Function.Injective node) (odd : ∀ j, node j ^ (2 ^ k) = -1)
    (S : Finset (Fin (2 ^ k))) (c : Fin (2 ^ k) → ZMod p) (a : Fin (2 ^ k) → ℤ)
    (rep : ∀ i, (a i : ZMod p) = ∑ j ∈ S, c j * (node j)⁻¹ ^ i.val)
    (live : ∃ j ∈ S, c j ≠ 0) (room : p ^ (2 * S.card) ≤ 2 ^ (2 ^ k)) :
    (p : ℤ) ^ 2 ≤ 2 * ∑ i, a i ^ 2 := by
  let T := univ \ S
  have total : T.card + S.card = 2 ^ k := by
    simp [T, card_sdiff_add_card_eq_card (subset_univ S)]
  let B := (∑ i, a i ^ 2).toNat
  have en : (B : ℤ) = ∑ i, a i ^ 2 := Int.toNat_of_nonneg (by positivity)
  by_contra! h
  have low : 2 * B < p ^ 2 := by
    rw [← en] at h
    exact_mod_cast h
  have cmp : B ^ (2 ^ k) < p ^ (2 * T.card) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 ^ (2 ^ k) by positivity)
    calc
      _ = (2 * B) ^ (2 ^ k) := (mul_pow _ _ _).symm
      _ < (p ^ 2) ^ (2 ^ k) := Nat.pow_lt_pow_left low (by positivity)
      _ = p ^ (2 * T.card) * p ^ (2 * S.card) := by
        rw [← pow_mul, ← pow_add, ← mul_add, total]
      _ ≤ _ := by rw [mul_comm (2 ^ (2 ^ k))]; exact Nat.mul_le_mul_left _ room
  apply nonzero_lift node inj S c a rep live
  exact DyadicFoldedNorm.zero_of_moments a node inj T (fun j _ => odd j)
    (fun j hj => complementary_zeros node inj odd S c a rep j (mem_sdiff.mp hj).2)
    en.symm.le cmp


/-- Distance cost of a whole block, using any compatible real lifts of
the phases. A common additive offset drops out before the norm estimate. -/
theorem phase_energy {k : ℕ} (node : Fin (2 ^ k) → ZMod p)
    (inj : Function.Injective node) (odd : ∀ j, node j ^ (2 ^ k) = -1)
    (S : Finset (Fin (2 ^ k))) (c : Fin (2 ^ k) → ZMod p) (a : Fin (2 ^ k) → ℤ)
    (rep : ∀ i, (a i : ZMod p) = ∑ j ∈ S, c j * (node j)⁻¹ ^ i.val)
    (live : ∃ j ∈ S, c j ≠ 0) (room : p ^ (2 * S.card) ≤ 2 ^ (2 ^ k))
    (x y : Fin (2 ^ k) → ℝ) (compat : ∀ i, (a i : ℝ) = p * (x i - y i)) :
    1 / 4 ≤ ∑ i, (x i ^ 2 + y i ^ 2) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : (p : ℝ) ^ 2 ≤ 2 * ∑ i, (a i : ℝ) ^ 2 := by
    exact_mod_cast lift_energy node inj odd S c a rep live room
  have cost : (∑ i, (a i : ℝ) ^ 2) ≤
      2 * (p : ℝ) ^ 2 * ∑ i, (x i ^ 2 + y i ^ 2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [compat, mul_pow, mul_assoc, mul_left_comm]
    nlinarith [mul_nonneg (sq_nonneg (p : ℝ)) (sq_nonneg (x i + y i))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith

open Real in
/-- Characteristic function of a single Bernoulli selection. -/
theorem bernoulli (r x : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : |x| ≤ 1 / 2) :
    ‖(((1 - r : ℝ) : ℂ) + (r : ℂ) * Complex.exp (↑(2 * (π * x)) * Complex.I))‖ ≤
      Real.exp (-8 * (r * (1 - r)) * x ^ 2) := by
  have chord : 2 * |x| ≤ |Real.sin (π * x)| := by
    have h := Real.mul_abs_le_abs_sin (x := π * x) (by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos])
    rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at h
    exact h
  have hsq : 4 * x ^ 2 ≤ Real.sin (π * x) ^ 2 := by
    have he := pow_le_pow_left₀ (by positivity) chord 2
    rw [mul_pow, sq_abs, sq_abs] at he
    linarith
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Real.cos_two_mul_eq_one_sub, one_pow, pow_two (Real.exp _), ← Real.exp_add]
  refine le_trans ?_ (Real.add_one_le_exp _)
  nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ r * (1 - r) from
    mul_nonneg hr (sub_nonneg.mpr hr'))]

/-- Product estimate, ready to use before projecting onto a fixed size. -/
theorem product_estimate {ι : Type*} (s : Finset ι) (x : ι → ℝ) (r : ℝ)
    (hr : 1 / 16 ≤ r) (hr' : r ≤ 15 / 16)
    (hx : ∀ i ∈ s, |x i| ≤ 1 / 2) (cost : 16384 ≤ ∑ i ∈ s, x i ^ 2) :
    ‖∏ i ∈ s, (((1 - r : ℝ) : ℂ) + (r : ℂ) *
       Complex.exp (↑(2 * (Real.pi * x i)) * Complex.I))‖ ≤ Real.exp (-7680) := by
  rw [norm_prod]
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i hi => bernoulli r (x i) (by linarith) (by linarith) (hx i hi))) ?_
  rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp]
  have low : 15 / 256 ≤ r * (1 - r) := by nlinarith
  nlinarith [mul_le_mul low cost (by norm_num) (by linarith)]

#print axioms complementary_zeros
#print axioms nonzero_lift
#print axioms lift_energy
#print axioms phase_energy
#print axioms bernoulli
#print axioms product_estimate
end ProximityGap.ListMomentBlocks
