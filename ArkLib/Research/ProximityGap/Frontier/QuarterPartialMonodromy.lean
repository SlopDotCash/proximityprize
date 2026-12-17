/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Minimum support and the partial-fiber inertia budget

Arithmetic for [outer degrees five and six](../../../../docs/research/proximity-gap/quarter-partial-monodromy.md).
The geometry and the derivation of the expectation inequalities are written.
-/

set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.QuarterPartialMonodromy

/-- The conditional intersection estimate forces a quarter of the sheets. -/
theorem quarter_support (q t : ℤ) (hq : 42 ≤ q) (ht : 4 ≤ t)
    (h : t*(q-t) ≤ 3*(q-1+(t-1)^2-2*(t-1))) :
    q ≤ 4*t := by
  by_contra he
  have hd : (t-3)*(q-4*t) ≤ 6 := by linarith only [h]
  have ht' : t ≤ 9 := by
    have hp := mul_nonneg (show 0 ≤ t-3 by omega) (show 0 ≤ q-4*t-1 by omega)
    linarith only [hd, hp]
  linarith only [hd, ht, ht',
    mul_nonneg (show 0 ≤ t-4 by omega) (show 0 ≤ 9-t by omega),
    mul_nonneg (show 0 ≤ t-3 by omega) (show 0 ≤ q-42 by omega)]

/-- Write a = t/q, r = (t−1)/(q−1), c for the commuting probability and
b for the commuting part of the mean intersection divided by q.
The first expectation hypothesis uses √(q−1) ≥ 10 in the covariance estimate. -/
theorem support_improved {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (a r b c : F) (ha : 1 ≤ 4*a) (hr : r ≤ a)
    (h₁ : 20*a^2*c ≤ 20*b+a*(1-a)) (h₂ : b ≤ a^2*r)
    (h₃ : a*(1-c) ≤ a^2*(3-2*r)-b) :
    27 < 100*a := by
  by_contra hn
  have hp : 0 < a := by linarith only [ha]
  have hm : 0 < 1-a := by linarith only [hn]
  have h : 20*a*(1-3*a) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (mul_pos hp hm)
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hm.le,
      mul_le_mul_of_nonneg_left h₃ hp.le,
      mul_le_mul_of_nonneg_left hr
        (mul_nonneg (sq_nonneg a) (show 0 ≤ 1-3*a by linarith only [hn]))]
  linarith only [h, ha, hn,
    mul_nonneg (show 0 ≤ 4*a-1 by linarith only [ha])
      (show 0 ≤ 27-100*a by linarith only [hn])]

/-- Cancellation of the two linear-in-degree boundary terms between the
ramification estimate for the quotient pullback and the Wronskian. -/
theorem inertia_budget (m q s δ x y Z G : ℤ) (hδ : 0 < δ) (hm : m = δ*q)
    (hG : G ≤ δ^2*(2*(q-1)^2-Z) + 4*δ*(δ-1)*(q-1))
    (hw : (s*m-8*x-6*y-12)*(m-δ) ≤ 3*G) :
    3*δ*Z ≤ ((6-s)*m+6*δ+8*x+6*y)*(q-1) := by
  subst m
  apply le_of_mul_le_mul_left _ hδ
  linarith only [hG, hw]

/-- Convert a lower bound u/v on the moved fraction into an upper
bound on the reduced degree. -/
theorem inertia_support (m q s δ x y Z u v : ℤ)
    (hδ : 0 ≤ δ) (hq : 1 < q) (hv : 0 ≤ v) (hm : m = δ*q)
    (hz : 2*u*q*(q-1) ≤ v*Z)
    (hi : 3*δ*Z ≤ ((6-s)*m+6*δ+8*x+6*y)*(q-1)) :
    6*u*m ≤ v*((6-s)*m+6*δ+8*x+6*y) := by
  subst m
  apply le_of_mul_le_mul_right _ (show 0 < q-1 by omega)
  linarith only [mul_le_mul_of_nonneg_left hi hv,
    mul_le_mul_of_nonneg_left hz hδ]

/-- The ordinary quarter-support bound already rules out degree six. -/
theorem outer_six (m δ x y : ℤ) (hδ : δ ≤ 1048576)
    (hm : 6*m+x = 268435456) (hd : 3*x+2*y ≤ 10179211)
    (hx : 0 ≤ x)
    (hi : 6*1*m ≤ 4*((6-6)*m+6*δ+8*x+6*y)) :
    False := by omega

/-- The stronger support bound covers all large degree-five quotients. -/
theorem outer_five (m δ x y : ℤ) (hδ : δ ≤ 524288)
    (hm : 5*m+x = 268435456) (hd : 3*x+2*y ≤ 10179211)
    (hx : δ ≤ x)
    (hi : 6*27*m ≤ 100*((6-5)*m+6*δ+8*x+6*y)) :
    False := by omega

/-- The sole smaller quotient in degree five has degree 51. -/
theorem excess_cap (Z y : ℤ) (hd : 3*1048576+2*y ≤ 10179211)
    (hi : 3*1048576*Z ≤
      ((6-5)*(1048576*51)+6*1048576+8*1048576+6*y)*(51-1)) :
    Z-1400 < 19 := by omega

/-- The five branch options from the independent cycle-type computation
cannot have both genus zero and excess less than nineteen. The written
proof also excludes this case directly without enumerating cycle types. -/
theorem branch_options (a b c d e : ℕ)
    (hj : 7*a + 8*b + 10*c + 12*d + 14*e = 100)
    (hz : 16*b + 10*c + 12*d + 14*e < 19) :
    False := by
  have h : (b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
      (b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
      (b = 0 ∧ c = 1 ∧ d = 0 ∧ e = 0) ∨
      (b = 0 ∧ c = 0 ∧ d = 1 ∧ e = 0) ∨
      (b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 1) := by
    clear hj
    omega
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> omega

#print axioms quarter_support
#print axioms support_improved
#print axioms inertia_budget
#print axioms inertia_support
#print axioms outer_six
#print axioms outer_five
#print axioms excess_cap
#print axioms branch_options

end ArkLib.ProximityGap.Frontier.QuarterPartialMonodromy
