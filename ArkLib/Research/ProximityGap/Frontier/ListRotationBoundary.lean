/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# The cost of losing hits under a rotation

A determinant compares two residuals with their rotations. Common roots
contributed by both rows must be counted twice, so the relevant divisor
is a product even if the two sets of sites overlap.
-/

set_option autoImplicit false
namespace ProximityGap.ListRotationBoundary
open Polynomial Finset

variable {K : Type*} [Field K]

private theorem factor (s : Finset K) (P : K[X]) (zeros : ∀ x ∈ s, P.eval x = 0) :
    (s.val.map (fun a => X - C a)).prod ∣ P := by
  by_cases nz : P = 0
  · simp [nz]
  rw [Multiset.prod_X_sub_C_dvd_iff_le_roots nz, Multiset.le_iff_subset s.nodup]
  intro x hx
  exact (mem_roots nz).mpr (zeros x hx)

/-- Two sets of common zeros force the determinant to vanish. The difference
of the two unrotated residuals and its rotation each have a lower degree. -/
theorem skew (P Q U V : K[X]) (s t : Finset K) (r c : ℕ)
    (dP : P.natDegree ≤ 68 * r + c) (dU : U.natDegree ≤ 68 * r + c)
    (d1 : (Q - P).natDegree < 64 * r + c) (d2 : (V - U).natDegree < 64 * r + c)
    (p : ∀ x ∈ s, P.eval x = 0) (u : ∀ x ∈ s, U.eval x = 0)
    (q : ∀ x ∈ t, Q.eval x = 0) (v : ∀ x ∈ t, V.eval x = 0)
    (hits : 132 * r + 2 * c ≤ s.card + t.card) : U * Q = P * V := by
  by_contra ne
  have dvd := dvd_sub (mul_dvd_mul (factor s U u) (factor t Q q))
    (mul_dvd_mul (factor s P p) (factor t V v))
  have low := natDegree_le_of_dvd dvd (sub_ne_zero.mpr ne)
  have hs : (s.val.map (fun a => X - C a)).prod ≠ (0 : K[X]) := by
    exact (monic_prod_X_sub_C (fun x : K => x) s).ne_zero
  have ht : (t.val.map (fun a => X - C a)).prod ≠ (0 : K[X]) := by
    exact (monic_prod_X_sub_C (fun x : K => x) t).ne_zero
  rw [natDegree_mul hs ht, natDegree_multiset_prod_X_sub_C_eq_card,
    natDegree_multiset_prod_X_sub_C_eq_card] at low
  have high : (U * Q - P * V).natDegree < 132 * r + 2 * c := by
    rw [show U * Q - P * V = U * (Q - P) - P * (V - U) by ring]
    have h₁ := natDegree_mul_le (p := U) (q := Q - P)
    have h₂ := natDegree_mul_le (p := P) (q := V - U)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    omega
  exact high.not_ge (hits.trans low)

/-- The pairs of surviving sites need no global alignment of the errors. -/
theorem surviving (r c e loss remaining : ℕ) (cost : loss + c + 2 * e ≤ 2 * r)
    (paid : 68 * r ≤ remaining + loss + 2 * e) : 66 * r + c ≤ remaining := by omega

/-- The pointwise minimum of the two vanishing orders measures the variation
of the difference of the two hit indicators. -/
theorem common_order (a b u v : ℤ) :
    2 * min (u + b) (a + v) = a + b + u + v - |(u - a) - (v - b)| := by
  rw [min_def, abs_eq_max_neg, max_def]
  split_ifs <;> omega

#print axioms skew
#print axioms surviving
#print axioms common_order
end ProximityGap.ListRotationBoundary
