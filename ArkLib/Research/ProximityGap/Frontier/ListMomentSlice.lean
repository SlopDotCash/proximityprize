/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Projecting a subset product onto sets of a prescribed size

An average over just n+1 rotations isolates a coefficient of a polynomial
of degree n. The projection preserves a uniform norm bound. This is the
fixed-cardinality step in the dyadic moment estimate.
-/

set_option autoImplicit false
namespace ProximityGap.ListMomentSlice
open Finset

variable {ι : Type*} {N : ℕ}

private theorem orthogonal {z : ℂ} (hz : IsPrimitiveRoot z N) (t u : ℕ)
    (ht : t < N) (hu : u < N) :
    (∑ j ∈ range N, (z ^ u / z ^ t) ^ j) = if u = t then (N : ℂ) else 0 := by
  have nz := hz.ne_zero (by omega)
  split
  next h => simp [h, nz]
  next h =>
    have ne : z ^ u / z ^ t ≠ 1 := fun e =>
      h (hz.pow_inj hu ht ((div_eq_one_iff_eq (pow_ne_zero _ nz)).mp e))
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    rw [zero_mul, geom_sum_mul, div_pow, pow_right_comm z u N, pow_right_comm z t N,
      hz.pow_eq_one]
    simp

/-- Extracting the weighted sum over precisely t selected sites. -/
theorem extract [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ) {z : ℂ}
    (hz : IsPrimitiveRoot z N) (t : ℕ) (ht : t < N) (hs : s.card < N) :
    (∑ j ∈ range N, ((∏ i ∈ s, (a i * z ^ j + b i)) / (z ^ t) ^ j)) =
      (N : ℂ) * ∑ T ∈ s.powersetCard t, (∏ i ∈ T, a i) * ∏ i ∈ s \ T, b i := by
  simp_rw [prod_add, sum_div, prod_mul_distrib, prod_const]
  rw [sum_comm, powersetCard_eq_filter, sum_filter, mul_sum]
  apply sum_congr rfl
  intro T hT
  have bound := (card_le_card (mem_powerset.mp hT)).trans_lt hs
  have eq (j : ℕ) :
      ((∏ i ∈ T, a i) * (z ^ j) ^ T.card * ∏ i ∈ s \ T, b i) / (z ^ t) ^ j =
      ((∏ i ∈ T, a i) * ∏ i ∈ s \ T, b i) * (z ^ T.card / z ^ t) ^ j := by
    rw [div_pow, pow_right_comm z j T.card]
    ring
  simp_rw [eq]
  rw [← mul_sum, orthogonal hz t T.card ht bound]
  split <;> ring

/-- The fixed-size contribution is controlled by the worst rotated product. -/
theorem slice_bound [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ) {z : ℂ}
    (hz : IsPrimitiveRoot z N) (t : ℕ) (ht : t < N) (hs : s.card < N)
    (M : ℝ) (control : ∀ j ∈ range N, ‖∏ i ∈ s, (a i * z ^ j + b i)‖ ≤ M) :
    ‖∑ T ∈ s.powersetCard t, (∏ i ∈ T, a i) * ∏ i ∈ s \ T, b i‖ ≤ M := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ht)
  apply le_of_mul_le_mul_left _ hN
  rw [← Complex.norm_natCast N, ← norm_mul, ← extract s a b hz t ht hs]
  refine (norm_sum_le _ _).trans ?_
  have normz : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega)
  simp only [norm_div, norm_pow, normz, one_pow, div_one, Complex.norm_natCast]
  simpa using sum_le_sum control

#print axioms extract
#print axioms slice_bound
end ProximityGap.ListMomentSlice
