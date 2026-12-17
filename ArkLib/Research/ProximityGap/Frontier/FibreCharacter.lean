/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.GroupTheory.OrderOfElement

/-! # Support of a polynomial scaling under a multiplicative shift -/

set_option autoImplicit false
namespace ProximityGap.WeightedFibreJohnson
open Polynomial

variable {K : Type*} [Field K] [Finite K]

/-- The polynomial scales by the r-th power exactly when every nonzero
coefficient occurs in the residue class of r modulo the shift order. -/
theorem comp_scale_iff_support (f : K[X]) (r : ℕ) {τ : K} (hτ : τ ≠ 0) :
    f.comp (C τ * X) = C (τ ^ r) * f ↔
      ∀ i ∈ f.support, i % orderOf τ = r % orderOf τ := by
  have : Finite Kˣ := .of_injective _ Units.val_injective
  have ho : IsOfFinOrder τ := (isUnit_iff_ne_zero.mpr hτ).isOfFinOrder
  constructor
  · intro he i hi
    have hc := congrArg (fun p : K[X] => p.coeff i) he
    change (f.comp (C τ * X)).coeff i = (C (τ ^ r) * f).coeff i at hc
    rw [comp_C_mul_X_coeff, coeff_C_mul, mul_comm (τ ^ r)] at hc
    exact ho.pow_inj_mod.mp (mul_left_cancel₀ (mem_support_iff.mp hi) hc)
  · intro h
    ext i
    rw [comp_C_mul_X_coeff, coeff_C_mul, mul_comm (τ ^ r)]
    by_cases hi : f.coeff i = 0
    · rw [hi, zero_mul, zero_mul]
    · rw [ho.pow_inj_mod.mpr (h i (mem_support_iff.mpr hi))]

#print axioms comp_scale_iff_support
end ProximityGap.WeightedFibreJohnson
