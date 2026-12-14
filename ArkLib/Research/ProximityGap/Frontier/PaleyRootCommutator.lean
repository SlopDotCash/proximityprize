/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/


import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The four radical product is nonsquare

The hypotheses model two independent sign changes on a field containing
four radicals. The two fixed square roots can be taken in the geometric
constant field when the squared radicals differ by constants.
-/

namespace ProximityGap.PaleyRootCommutator

variable {K : Type*} [Field K]

private theorem fixed_sqrt (σ : K ≃+* K) {x r : K} (hr : σ r = r)
    (he : x ^ 2 = r ^ 2) : σ x = x := by
  have h : (x - r) * (x + r) = 0 := by linear_combination he
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, hr]
  · rw [eq_neg_of_add_eq_zero_left h, map_neg, hr]

theorem nonsquare (σ τ : K ≃+* K) (comm : ∀ z, σ (τ z) = τ (σ z))
    (h2 : (2 : K) ≠ 0) (a b c d : K)
    (hn : (a-c)*(a-d)*(b-c)*(b-d) ≠ 0)
    (sa : σ a = -a) (sb : σ b = b) (sc : σ c = c) (sd : σ d = d)
    (ta : τ a = a) (tb : τ b = b) (tc : τ c = -c) (td : τ d = d)
    (r s : K) (hr : τ r = r) (hs : σ s = s)
    (hr2 : r ^ 2 = (a^2 - c^2)*(a^2 - d^2))
    (hs2 : s ^ 2 = (a^2 - c^2)*(b^2 - c^2)) :
    ¬ ∃ u : K, u ^ 2 = (a-c)*(a-d)*(b-c)*(b-d) := by
  rintro ⟨u, hu⟩
  have nu : u ≠ 0 := by
    intro h
    apply hn
    rw [← hu, h, zero_pow (by decide : 2 ≠ 0)]
  have ns : σ u ≠ 0 := (map_ne_zero σ).mpr nu
  have nt : τ u ≠ 0 := (map_ne_zero τ).mpr nu
  have h₁ := left_ne_zero_of_mul hn
  have h₂ := left_ne_zero_of_mul h₁
  have hA := fixed_sqrt τ hr (x := σ u / u * ((a-c)*(a-d))) (by
    rw [mul_pow, div_pow, ← map_pow, hu, div_mul_eq_mul_div, div_eq_iff hn, hr2]
    simp only [map_mul, map_sub, sa, sb, sc, sd]
    ring)
  have hC := fixed_sqrt σ hs (x := τ u / u * ((a-c)*(b-c))) (by
    rw [mul_pow, div_pow, ← map_pow, hu, div_mul_eq_mul_div, div_eq_iff hn, hs2]
    simp only [map_mul, map_sub, ta, tb, tc, td]
    ring)
  simp only [map_mul, map_div₀, map_sub, ta, tc, td, sub_neg_eq_add] at hA
  simp only [map_mul, map_div₀, map_sub, sa, sb, sc, comm u] at hC
  rw [← mul_assoc, ← mul_assoc] at hA hC
  have e := mul_right_cancel₀ (right_ne_zero_of_mul h₂) hA
  have f := mul_right_cancel₀ (right_ne_zero_of_mul h₁) hC
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff nt nu] at e
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff ns nu] at f
  apply mul_ne_zero h2 (mul_ne_zero (mul_ne_zero ns nt) (left_ne_zero_of_mul h₂))
  linear_combination -e - f

#print axioms nonsquare

end ProximityGap.PaleyRootCommutator
