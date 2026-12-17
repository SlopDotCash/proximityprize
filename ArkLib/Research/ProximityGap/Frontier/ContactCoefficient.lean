/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# An affine substitution bounds contact by the order of one coefficient

After triangular elimination of the derivative slots the translated
ordinate is T L + T^(s+1) W. The constant coefficient of the remaining
polynomial can be recovered by translating back. Only the terms through
order c matter modulo T^(c+1), so the inverse loses at most s c orders.
-/

namespace ProximityGap.ContactCoefficient

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem scale (f : R[X]) (a : R) (i : ℕ) :
    (f.comp (C a * X)).coeff i = f.coeff i * a ^ i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, coeff_add, hf, hg, coeff_add, add_mul]
  | monomial n v =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      mul_pow, ← mul_assoc, ← map_pow, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split
    · subst n
      rfl
    · simp

/-- Any common order of the coefficients after substitution is bounded
by the order of the constant term times the scaling exponent. -/
theorem translated {T : R} (hT : T ≠ 0) (L : R) (f : R[X]) (s c m : ℕ)
    (hc : ¬ T ^ (c + 1) ∣ f.eval 0)
    (h : C (T ^ m) ∣ f.comp (C (T ^ (s+1)) * X + C (T*L))) :
    m ≤ (s+1)*c := by
  by_contra! hm
  let g := f.comp (X + C (T*L))
  have hg : C (T ^ m) ∣ g.comp (C (T ^ (s+1)) * X) := by
    simpa only [g, comp_assoc, add_comp, X_comp, C_comp] using h
  have he : g.eval (-(T*L)) = f.eval 0 := by simp [g, eval_comp]
  apply hc
  rw [← he, eval_eq_sum_range]
  refine Finset.dvd_sum fun i _ => ?_
  rw [show -(T*L) = T*(-L) by ring, mul_pow, ← mul_assoc]
  apply dvd_mul_of_dvd_left
  by_cases hi : i ≤ c
  · have hd := (C_dvd_iff_dvd_coeff _ _).mp hg i
    rw [scale, ← pow_mul, Nat.add_mul, one_mul, pow_add] at hd
    apply (mul_dvd_mul_iff_right (pow_ne_zero (s*i) hT)).mp
    rw [← pow_add, mul_assoc, mul_comm (T^i)]
    exact dvd_trans (pow_dvd_pow T (by nlinarith)) hd
  · exact dvd_mul_of_dvd_right (pow_dvd_pow T (by omega)) _

/-- A forced power of the translated ordinate costs exactly its own
exponent when the linear coefficient is a unit at the marked site. -/
theorem contact {T L : R} (hT : Prime T) (hL : ¬ T ∣ L) (f : R[X]) (s c r m : ℕ)
    (hc : ¬ T ^ (c + 1) ∣ f.eval 0)
    (h : C (T ^ m) ∣ (X ^ r * f).comp (C (T ^ (s+1)) * X + C (T*L))) :
    m ≤ r + (s+1)*c := by
  by_cases hr : r ≤ m
  · let V : R[X] := C (T ^ (s+1)) * X + C (T*L)
    let U : R[X] := C (T ^ s) * X + C L
    have fac : V = C T * U := by simp [V, U, pow_succ', map_mul, mul_add, mul_assoc]
    have hp : Prime (C T : R[X]) := prime_C_iff.mpr hT
    have hu : ¬ C T ∣ U := by
      intro hu
      exact hL (by simpa [U] using (C_dvd_iff_dvd_coeff _ _).mp hu 0)
    have hh : C (T ^ m) ∣ V ^ r * f.comp V := by
      simpa only [V, mul_comp, pow_comp, X_comp] using h
    rw [show m = r + (m-r) by omega, pow_add, map_mul, fac, mul_pow, mul_assoc,
      map_pow, mul_dvd_mul_iff_left (pow_ne_zero r hp.ne_zero)] at hh
    have sub : C (T^(m-r)) ∣ f.comp V := by
      rw [fac, map_pow]
      rw [map_pow] at hh
      exact hp.pow_dvd_of_dvd_mul_left _ (fun hd => hu (hp.dvd_of_dvd_pow hd)) hh
    have := translated hT.ne_zero L f s c (m-r) hc sub
    omega
  · omega

/-- Charge every site against one scalar coefficient. The local cost may be signed.
A price bounded by the coefficient of the excess degree absorbs every excess at once. -/
theorem price {ι : Type*} (S : Finset ι) (g c : ι → ℕ) (s r : ℕ)
    (cost : ℕ → ℤ) (intercept slope budget excess credit left : ℤ)
    (hpoint : ∀ i ∈ S, g i ≤ r + (s+1) * c i)
    (hprice : ∀ (j k : ℕ), j ≤ r + (s+1) * k → cost j ≤ intercept + slope * k)
    (hbudget : ∑ i ∈ S, (c i : ℤ) ≤ budget + excess)
    (hslope : 0 ≤ slope) (hexcess : 0 ≤ excess) (hcredit : slope ≤ credit)
    (hgap : S.card * intercept + slope * budget < left) :
    ∑ i ∈ S, cost (g i) < left + credit * excess := by
  calc
    _ ≤ ∑ i ∈ S, (intercept + slope * (c i : ℤ)) :=
      Finset.sum_le_sum fun i hi => hprice _ _ (hpoint i hi)
    _ = S.card * intercept + slope * ∑ i ∈ S, (c i : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ S.card * intercept + slope * (budget + excess) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hbudget hslope) _
    _ < _ := by
      rw [mul_add, ← add_assoc]
      exact add_lt_add_of_lt_of_le hgap (mul_le_mul_of_nonneg_right hcredit hexcess)

#print axioms price
#print axioms translated
#print axioms contact

end ProximityGap.ContactCoefficient
