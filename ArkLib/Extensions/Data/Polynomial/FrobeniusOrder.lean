/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from patternrecognition9-del's binary lower submission to
proximity-prize/proximity-prize at b0b0f33b2fb52d8e24e53aef2c96e2d66b666e8e,
ProximityPrize/SubmissionBinaryLower/AlphaDiscBreaker6418.lean,
alpha_odd_order_exact and alpha_odd_order_min_le, and the even-root bound from
NativeAlphaDerivativeCap6407.lean used by AlphaDiscBreakerTransportLossHasse6418.lean.
This version supports arbitrary prime characteristic and additive valuations.
-/

import ArkLib.Data.CodingTheory.ProximityGap.HasseSchmidt
import ArkLib.ToMathlib.Polynomial.RootMultiplicity
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Torsion
import Mathlib.Tactic.Ring

/-!
# Orders of Frobenius components at a simple zero

At a point where `t - s ^ p` has order one, the finite orders of the terms of
`(a + s * u) ^ p + (t - s ^ p) * u ^ p` are distinct modulo `p`.
If their sum has order `1 + p * k`, the component `u` therefore has order `k`.

A determinant identity bounds the simultaneous vanishing of two linear
combinations of this component. We retain infinite values for zero terms.
-/

set_option autoImplicit false

namespace ArkLib.FrobeniusOrder

section Additive

variable {R A : Type*} [CommRing R] [AddCancelCommMonoid A] [LinearOrder A]
  [IsOrderedAddMonoid A]

/-- Recover a component whose order lies in a different residue class from a power.
The order group can include negative values, allowing poles. -/
theorem component_order (v : AddValuation R (WithTop A)) {p : ℕ} (hp : p ≠ 0)
    {d k : A} (sep : ∀ i j : A, p • i ≠ d + p • j)
    {a t u : R} (ht : v t = ↑d)
    (hf : v (a ^ p + t * u ^ p) = ↑(d + p • k)) : v u = ↑k := by
  have top : p • (⊤ : WithTop A) = ⊤ := by
    cases p with
    | zero => contradiction
    | succ => rfl
  have hleft : v (a ^ p) ≠ ↑(d + p • k) := by
    rw [v.map_pow]
    cases v a with
    | top => rw [top]; exact WithTop.top_ne_coe
    | coe i => rw [← WithTop.coe_nsmul, ne_eq, WithTop.coe_inj]; exact sep i k
  have hmin := v.map_add (a ^ p) (t * u ^ p)
  rw [hf] at hmin
  have hne : v (a ^ p) ≠ v (t * u ^ p) := by
    rw [v.map_pow, v.map_mul, v.map_pow, ht] at hmin ⊢
    revert hmin
    cases v a <;> cases v u <;> intro hmin <;>
      simp only [top, WithTop.add_top, min_self, WithTop.top_le_iff,
        ← WithTop.coe_nsmul, ← WithTop.coe_add, ne_eq, WithTop.coe_inj,
        WithTop.coe_ne_top, WithTop.top_ne_coe, sep, not_false_eq_true] at hmin ⊢
  rw [v.map_add_of_distinct_val hne] at hf
  have hright : v (t * u ^ p) = ↑(d + p • k) := by
    rcases min_choice (v (a ^ p)) (v (t * u ^ p)) with h | h
    · exact (hleft (h.symm.trans hf)).elim
    · exact h.symm.trans hf
  rw [v.map_mul, v.map_pow, ht] at hright
  cases hu : v u with
  | top => rw [hu, top, WithTop.add_top] at hright; exact (WithTop.top_ne_coe hright).elim
  | coe i =>
    rw [hu, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_inj] at hright
    exact congrArg WithTop.some (nsmul_right_injective hp (add_left_cancel hright))

/-- Shift by a Frobenius power before applying the distinct-order argument. -/
theorem shifted_order (v : AddValuation R (WithTop A)) {p : ℕ} [Fact p.Prime] [CharP R p]
    {d k : A} (sep : ∀ i j : A, p • i ≠ d + p • j)
    {a t s u : R} (ht : v (t - s ^ p) = ↑d)
    (hf : v (a ^ p + t * u ^ p) = ↑(d + p • k)) : v u = ↑k := by
  apply component_order v (Fact.out : p.Prime).ne_zero sep (a := a + s * u) ht
  rw [show (a + s * u) ^ p + (t - s ^ p) * u ^ p = a ^ p + t * u ^ p by
    rw [add_pow_char, mul_pow]; ring]
  exact hf

end Additive

section Determinant

variable {R Γ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ]

/-- Eliminate the auxiliary component `w` from two contacts.
The bound keeps the orders of both multipliers, including poles. -/
theorem weighted_pair_le (v : AddValuation R Γ) {p : ℕ} [Fact p.Prime] [CharP R p]
    (u w y d g n : R) :
    min (p • v g + v (u * y ^ p + w * d ^ p))
      (p • v d + v (g ^ p * w + n ^ p * u)) ≤
      v u + p • v (g * y - n * d) := by
  have h := v.map_sub (g ^ p * (u * y ^ p + w * d ^ p)) (d ^ p * (g ^ p * w + n ^ p * u))
  have heq : g ^ p * (u * y ^ p + w * d ^ p) - d ^ p * (g ^ p * w + n ^ p * u) =
      u * (g * y - n * d) ^ p := by
    rw [sub_pow_char, mul_pow, mul_pow]
    ring
  rw [heq, v.map_mul, v.map_mul, v.map_mul, v.map_pow, v.map_pow, v.map_pow] at h
  exact h

/-- When both multipliers are regular at the chosen place, one can drop their orders. -/
theorem pair_le (v : AddValuation R Γ) {p : ℕ} [Fact p.Prime] [CharP R p]
    (u w y d g n : R) (hg : 0 ≤ v g) (hd : 0 ≤ v d) :
    min (v (u * y ^ p + w * d ^ p)) (v (g ^ p * w + n ^ p * u)) ≤
      v u + p • v (g * y - n * d) := by
  exact (min_le_min (le_add_of_nonneg_left (nsmul_nonneg hg p))
    (le_add_of_nonneg_left (nsmul_nonneg hd p))).trans (weighted_pair_le (p := p) v u w y d g n)

end Determinant

/-- In characteristic two an odd signed order determines the order of the odd
component exactly, even for a pole. -/
theorem binary_order {R : Type*} [CommRing R] [CharP R 2]
    (v : AddValuation R (WithTop ℤ)) {a t s u : R} {m : ℤ}
    (ht : v (t - s ^ 2) = ↑(1 : ℤ))
    (hf : v (a ^ 2 + t * u ^ 2) = ↑m) (hm : Odd m) : v u = ↑(m / 2) := by
  apply shifted_order v (fun i j => by simp only [two_nsmul]; omega) ht
  rw [hf, two_nsmul]
  obtain ⟨b, hb⟩ := hm
  exact congrArg WithTop.some (by omega)

section Polynomial

open Polynomial ArkLib.CodingTheory.HasseSchmidtDerivation

variable {K : Type*} [CommRing K] {p : ℕ} [CharP K p]

/-- Recover the root multiplicity of the second component at any `p`-th power in
the base field. No global perfectness assumption is needed. -/
theorem root_component [IsDomain K] [Fact p.Prime] (s : K) {a u : K[X]} {k : ℕ}
    (hm : (a ^ p + X * u ^ p).rootMultiplicity (s ^ p) = 1 + p * k) :
    u ≠ 0 ∧ u.rootMultiplicity (s ^ p) = k := by
  let v := (polynomialHasse K).detectionValuation (evalRingHom (s ^ p))
  have sep (i j : ℕ) : p • i ≠ 1 + p • j := by
    simp only [smul_eq_mul]
    intro h
    have ht := congrArg (· % p) h
    rw [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt
      (Fact.out : p.Prime).one_lt] at ht
    contradiction
  have hne : a ^ p + X * u ^ p ≠ 0 := by
    intro h
    rw [h, rootMultiplicity_zero] at hm
    omega
  have ht : v (X - (C s) ^ p) = 1 := by
    rw [← C_pow, detectionValuation_apply, detectionOrder_polynomialHasse_eval _
      (X_sub_C_ne_zero _), rootMultiplicity_X_sub_C_self, Nat.cast_one]
  have hf : v (a ^ p + X * u ^ p) = ↑(1 + p * k) := by
    rw [detectionValuation_apply, detectionOrder_polynomialHasse_eval _ hne, hm]
  have hu : v u = ↑k := by
    exact shifted_order (A := ℕ) (p := p) (d := 1) (k := k) (a := a)
      (t := X) (s := C s) v sep ht hf
  have hnu : u ≠ 0 := by
    intro h
    rw [h, v.map_zero] at hu
    exact ENat.top_ne_natCast k hu
  rw [detectionValuation_apply, detectionOrder_polynomialHasse_eval _ hnu] at hu
  exact ⟨hnu, ENat.natCast_inj.mp hu⟩

/-- A derivative loses at most one copy of a linear factor of `f`, and loses
none when the characteristic divides its multiplicity. Extra factors in `e`
can only improve this bound. -/
theorem derivative_order {f e : K[X]} (hne : (f * e).derivative ≠ 0) (x : K) :
    f.rootMultiplicity x - (if p ∣ f.rootMultiplicity x then 0 else 1) ≤
      (f * e).derivative.rootMultiplicity x := by
  have hd := dvd_mul_of_dvd_left (f.pow_rootMultiplicity_dvd x) e
  rw [le_rootMultiplicity_iff hne]
  split
  · rename_i h
    rw [Nat.sub_zero]
    obtain ⟨q, hq⟩ := hd
    rw [hq, derivative_mul, derivative_pow, (CharP.cast_eq_zero_iff K p _).mpr h,
      map_zero, zero_mul, zero_mul, zero_mul, zero_add]
    exact dvd_mul_right _ _
  · exact pow_sub_one_dvd_derivative_of_pow_dvd hd

/-- A degree bound for the multiplicities retained by the derivative.
For `p = 2` the summand is the largest even integer at most the multiplicity. -/
theorem sum_derivative_order_le [IsDomain K] {f e : K[X]}
    (hne : (f * e).derivative ≠ 0) (S : Finset K) :
    (∑ x ∈ S, (f.rootMultiplicity x - (if p ∣ f.rootMultiplicity x then 0 else 1))) ≤
      (f * e).derivative.natDegree :=
  (Finset.sum_le_sum (fun x _ => derivative_order (p := p) hne x)).trans
    (sum_rootMultiplicity_le_natDegree S)

end Polynomial

end ArkLib.FrobeniusOrder
