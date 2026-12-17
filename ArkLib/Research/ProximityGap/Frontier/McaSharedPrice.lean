/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Shared charges in the half-rate MCA argument

Finite variance, discriminant averaging, per-coordinate prices and
arithmetic from mca-shared-price.md. The geometry and numerical rank
inequalities remain separate inputs in the written argument.
-/

set_option autoImplicit false

namespace ProximityGap.McaSharedPrice

open Finset

/-- The square of a weighted root count is controlled by its variance.
Here x is the root-count function minus its mean on each subinterval,
p gives the lengths, and w gives the two-step or three-step weights. -/
theorem variance {ι : Type*} (s : Finset ι) (x w p : ι → ℚ)
    {z a : ℚ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (ha : 0 < a) (hw : ∑ i ∈ s, p i * w i ^ 2 = a)
    (hz : ∑ i ∈ s, p i * w i * x i = z) :
    z^2 ≤ a * ∑ i ∈ s, p i * x i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, (a^2 * (p i * x i ^ 2) -
      2*a*z * (p i * w i * x i) + z^2 * (p i * w i ^ 2)) := by
    apply sum_nonneg
    intro i hi
    have he := mul_nonneg (hp i hi) (sq_nonneg (a*x i-z*w i))
    linarith only [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hw, hz] at h
  apply le_of_mul_le_mul_left _ ha
  linarith only [h]

/-- In the two-step test the squared weight integrates to one.
In the three-step test it integrates to six. -/
theorem weights :
    ((1:ℚ)^2+(-1)^2)/2 = 1 ∧ ((3:ℚ)^2+0^2+(-3)^2)/3 = 6 := by norm_num

/-- A grid-wide discriminant charge for one squarefree layer.
d is the sum of the lower bounds on the local discriminant orders. -/
theorem layer {n a D r d δ : ℚ} (hr : 1 ≤ r) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hc : 2*a*(r-1) ≤ n) (hf : 2*D ≤ n)
    (hdeg : D*r ≤ δ) (hd : d ≤ (r-1)*(2*δ-D*r)) :
    n*(D*r)+a*(d-n*r*(r-1)/2) ≤ n*δ := by
  have hx := mul_le_mul_of_nonneg_left hd ha
  have hy := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hdeg)
  have hz := mul_le_mul_of_nonneg_right hf
    (mul_nonneg (mul_nonneg ha (show 0 ≤ r by linarith)) (sub_nonneg.mpr hr))
  linarith only [hx,hy,hz]

/-- The pointwise maximum of the two prices is taken before summing.
No coordinate of the original product can be spent twice. -/
theorem shared {ι : Type*} (s : Finset ι) (x z u v b : ι → ℚ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (hb : ∀ i ∈ s, u i + v i ≤ b i)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, (u i * x i + v i * z i) ≤ ∑ i ∈ s, b i * max (x i) (z i) := by
  apply sum_le_sum
  intro i hi
  have h := add_le_add (mul_le_mul_of_nonneg_left (le_max_left (x i) (z i)) (hu i hi))
    (mul_le_mul_of_nonneg_left (le_max_right (x i) (z i)) (hv i hi))
  rw [← add_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hb i hi) ((hx i hi).trans (le_max_left _ _)))

/-- Uniform slope in the marked term, local slope in the rank.
This eliminates the known degree of the omitted copies. -/
theorem omitted {R M θ L d : ℚ} (hr : M*θ ≤ R) (hd : L ≤ d) :
    (R-M*θ)*L ≤ R*d - M*θ*d := by
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hr)

def prefixCost : ℕ :=
  3007605083364404098068225117312021845 +
  97000642194792087800024454360330775111 +
  448209293722363160414975633469206797 +
  4225899481718291313630598921010267201 +
  6053399783208721081127745451958719583

def terminalCost : ℕ :=
  max 14291614436544231335277025354158397793
    (max 36374035370646529841384992862242774800
      (max 4768481966991524944707198471524275680
        (max 20391004681975078739974297668218284800
          20347102623028582399948337556296006400)))

def bls : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

theorem price :
    prefixCost + terminalCost = 147109791207452397294650992346323765337 ∧
    bls / 2^128 - (prefixCost + terminalCost) = 6985396414506259134171162180577759148 ∧
    2^128 * (prefixCost + terminalCost) < bls ∧
    2^30+1-730000000 = (343741825 : ℕ) := by decide

theorem tolerance {P labels : ℕ} (hp : bls ≤ P) (h : labels ≤ prefixCost + terminalCost) :
    2^128*labels < P :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ h) (lt_of_lt_of_le price.2.2.1 hp)

#print axioms variance
#print axioms weights
#print axioms layer
#print axioms shared
#print axioms omitted
#print axioms price
#print axioms tolerance

end ProximityGap.McaSharedPrice
