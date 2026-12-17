/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! # A triangular obstruction for narrow Taylor strips

The inner variable is `u`, the outer variable is `w`; the homogeneous
coordinate `v` has been set to one. Taylor substitution sends
`u` to `1 + E - B` and `w` to `B`. The first nonzero outer coefficient
cannot acquire more than twice its source exponent span in weighted order.
All statements hold in arbitrary characteristic.
-/
set_option autoImplicit false
namespace ProximityGap.TaylorStripFiltration
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- A unit translation cannot create more contact than the source exponent span. -/
theorem shift_order_le_span (p : K[X]) (hp : p ≠ 0) :
    (p.comp (X + C 1)).natTrailingDegree ≤ p.natDegree - p.natTrailingDegree := by
  obtain ⟨q, hq⟩ := (X_pow_dvd_iff.mpr
    (fun n hn => coeff_eq_zero_of_lt_natTrailingDegree hn) :
      X ^ p.natTrailingDegree ∣ p)
  have hq0 : q ≠ 0 := by
    intro hz
    exact hp (by simpa only [hz, mul_zero] using hq)
  have hs : q.comp (X + C 1) ≠ 0 := comp_X_add_C_ne_zero_iff.mpr hq0
  have hu : ((X + C 1 : K[X]) ^ p.natTrailingDegree).coeff 0 ≠ 0 := by
    simp [coeff_zero_eq_eval_zero]
  have hunit := natTrailingDegree_eq_zero.mpr (Or.inr hu)
  have hdeg : p.natDegree = p.natTrailingDegree + q.natDegree := by
    conv_lhs => rw [hq]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hq0, natDegree_X_pow]
  have he : p.comp (X + C 1) =
      (X + C 1) ^ p.natTrailingDegree * q.comp (X + C 1) := by
    conv_lhs => rw [hq]
    rw [mul_comp, pow_comp, X_comp]
  rw [he, natTrailingDegree_mul (fun h => hu (by rw [h]; rfl)) hs, hunit, zero_add]
  have hb := natTrailingDegree_le_natDegree (q.comp (X + C 1))
  rw [natDegree_comp, natDegree_X_add_C, mul_one] at hb
  omega

/-- Substitution on a coefficient polynomial, with outer variable `B`. -/
def coefficientShift : K[X] →+* K[X][X] :=
  eval₂RingHom (C.comp C) (C (X + C 1) - X)

/-- The dehomogenized second-order Taylor transformation. -/
def triangular : K[X][X] →+* K[X][X] :=
  eval₂RingHom coefficientShift X

@[simp] theorem coefficientShift_constant (p : K[X]) :
    (coefficientShift p).coeff 0 = p.comp (X + C 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_all only [map_add, coeff_add, add_comp]
  | monomial n a =>
    simp [coefficientShift, coeff_zero_eq_eval_zero, eval₂_monomial,
      comp]

@[simp] theorem triangular_constant (P : K[X][X]) :
    (triangular P).coeff 0 = (P.coeff 0).comp (X + C 1) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp_all only [map_add, coeff_add, add_comp]
  | monomial n a =>
    by_cases hn : n = 0
    · subst n; simp [triangular]
    · simp [triangular, eval₂_monomial, coeff_mul, Ne.symm hn]

/-- Triangularity isolates the first nonzero top-jet layer. -/
theorem triangular_first (P : K[X][X]) (i : ℕ)
    (hlow : ∀ j < i, P.coeff j = 0) :
    (triangular P).coeff i = (P.coeff i).comp (X + C 1) := by
  obtain ⟨Q, rfl⟩ := X_pow_dvd_iff.mpr hlow
  have hx : triangular (X : K[X][X]) = X := by simp [triangular]
  rw [map_mul, map_pow, hx]
  have hq : (X ^ i * Q).coeff i = Q.coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul Q i 0
  rw [hq]
  simpa only [zero_add] using (coeff_X_pow_mul (triangular Q) i 0).trans
    (triangular_constant Q)

/-- The first layer contains a nonzero coefficient at weighted cost at most `i+2d`. -/
theorem exists_low_weight_coefficient (P : K[X][X]) (i d : ℕ)
    (hlow : ∀ j < i, P.coeff j = 0) (hne : P.coeff i ≠ 0)
    (hspan : (P.coeff i).natDegree - (P.coeff i).natTrailingDegree ≤ d) :
    ∃ j ≤ d, ((triangular P).coeff i).coeff j ≠ 0 := by
  rw [triangular_first P i hlow]
  exact ⟨_, (shift_order_le_span _ hne).trans hspan,
    coeff_natTrailingDegree_ne_zero.mpr (comp_X_add_C_ne_zero_iff.mpr hne)⟩

/-- A prescribed exponent interval implies the span hypothesis, even with holes. -/
theorem span_le_of_band (p : K[X]) (hp : p ≠ 0) (r d : ℕ)
    (hband : ∀ n, p.coeff n ≠ 0 → r ≤ n ∧ n ≤ r + d) :
    p.natDegree - p.natTrailingDegree ≤ d := by
  have hmin := hband _ (coeff_natTrailingDegree_ne_zero.mpr hp)
  have hmax := hband _ (by exact leadingCoeff_ne_zero.mpr hp)
  omega

/-- Vanishing below contact `m` forces a common top-jet factor. The cost test
can vary by layer, allowing irregular and sparse source supports. -/
theorem kernel_divisibility (P : K[X][X]) (m s : ℕ) (d : ℕ → ℕ)
    (hspan : ∀ i < s, P.coeff i ≠ 0 →
      (P.coeff i).natDegree - (P.coeff i).natTrailingDegree ≤ d i)
    (hcost : ∀ i < s, i + 2 * d i < m)
    (hzero : ∀ i j, i + 2 * j < m → ((triangular P).coeff i).coeff j = 0) :
    X ^ s ∣ P := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_contra hn
    obtain ⟨j,hj,hne⟩ := exists_low_weight_coefficient P i (d i)
      (fun b hb => ih b hb (by omega)) hn (hspan i hi hn)
    exact hne (hzero i j (by have := hcost i hi; omega))

/-- Full column injectivity once every source layer is cheaper than the cutoff. -/
theorem eq_zero_of_layer_cost (P : K[X][X]) (m : ℕ) (d : ℕ → ℕ)
    (hspan : ∀ i ≤ P.natDegree, P.coeff i ≠ 0 →
      (P.coeff i).natDegree - (P.coeff i).natTrailingDegree ≤ d i)
    (hcost : ∀ i ≤ P.natDegree, i + 2 * d i < m)
    (hzero : ∀ i j, i + 2 * j < m → ((triangular P).coeff i).coeff j = 0) :
    P = 0 := by
  have hdiv := kernel_divisibility P m (P.natDegree + 1) d
    (fun i hi => hspan i (by omega)) (fun i hi => hcost i (by omega)) hzero
  ext i : 2
  rw [coeff_zero]
  by_cases hi : i < P.natDegree + 1
  · exact X_pow_dvd_iff.mp hdiv i hi
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

#print axioms shift_order_le_span
#print axioms triangular_first
#print axioms exists_low_weight_coefficient
#print axioms kernel_divisibility
#print axioms eq_zero_of_layer_cost
end
end ProximityGap.TaylorStripFiltration
