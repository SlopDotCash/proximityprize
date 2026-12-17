/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

/-!
# Lifting a step-frequency product by its traces

An integral multiplication matrix gives the same bilinear form in two
calculations. Over the number field this is a coordinate of a product
in a trace-dual basis. After reduction it is a fixed multiple of the
modular product, even when the basis is not an integral basis.
-/

namespace ProximityGap.PaleyFieldPacking

open Finset

variable {ι K : Type*} [Fintype ι] [CommRing K]

/-- Integer bilinear form used for a single trace. -/
def form (C : ι → ι → ℤ) (a k : ι → ℤ) : ℤ :=
  ∑ i, a i * ∑ l, C i l * k l

/-- A product pairing with an arbitrary frequency vector in the dual basis. -/
theorem trace_form [DecidableEq ι] (tr : K →+ K) (e dual : ι → K)
    (hd : ∀ i j, tr (e i * dual j) = if i = j then 1 else 0)
    (β : K) (C : ι → ι → ℤ)
    (hc : ∀ i, β * e i = ∑ l, (C i l : K) * e l)
    (a k : ι → ℤ) :
    tr (β * (∑ i, (a i : K) * e i) * ∑ l, (k l : K) * dual l) =
      (form C a k : K) := by
  have hint (x : ℤ) (y : K) : tr ((x : K) * y) = (x : K) * tr y := by
    simpa only [zsmul_eq_mul] using map_zsmul tr x y
  let γ := ∑ l, (k l : K) * dual l
  have he (i : ι) : tr (e i * γ) = (k i : K) := by
    unfold γ
    rw [mul_sum, map_sum]
    simp_rw [fun j => (show e i * ((k j : K) * dual j) = k j * (e i * dual j) by ring),
      hint, hd]
    simp
  change tr (β * _ * γ) = _
  have hh : β * (∑ i, (a i : K) * e i) = ∑ i, β * ((a i : K) * e i) := by
    rw [mul_sum]
  rw [hh, sum_mul, map_sum, form, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm β, mul_assoc, hint, hc, sum_mul, map_sum, Int.cast_mul, Int.cast_sum]
  simp_rw [mul_assoc, hint, he, Int.cast_mul]

/-- The eigenvector relation for the generators gives the reduction of the same form. -/
theorem modular_form (C : ι → ι → ℤ) (a k : ι → ℤ) (v : ι → K) (c ξ : K)
    (hc : ∀ i, ∑ l, (C i l : K) * v l = c * v i)
    (hk : ∀ i, (k i : K) = ξ * v i) :
    (form C a k : K) = c * ((∑ i, (a i : K) * v i) * ξ) := by
  have h (i : ι) : (∑ l, (C i l : K) * k l) = ξ * (c * v i) := by
    rw [← hc, mul_sum]
    exact sum_congr rfl fun l _ => by rw [hk]; ring
  simp only [form, Int.cast_sum, Int.cast_mul, h]
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

#print axioms trace_form
#print axioms modular_form

end ProximityGap.PaleyFieldPacking
