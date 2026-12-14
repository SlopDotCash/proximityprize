/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The shared quotient of the tangent lifts

Component lemmas for half-slope-quotient.md. The polynomial interpolation,
geometric point counts, and resultant comparisons are written hypotheses.
-/

set_option autoImplicit false

namespace ProximityGap.HalfSlopeQuotient

/-- Discriminant under translation and multiplication by a common polynomial. -/
theorem translate_disc {K : Type*} [CommRing K] (a b c t g : K) :
    g^2 * (b^2-4*a*c) =
      (g*(2*a*t+b))^2 - 4*(g*(a*t^2+b*t+c))*(g*a) := by ring

/-- Evaluation at a root gives a square even before dividing by the leading term. -/
theorem root_disc {K : Type*} [CommRing K] (a b c t : K) (h : a*t^2+b*t+c = 0) :
    b^2-4*a*c = (2*a*t+b)^2 := by
  calc
    _ = (2*a*t+b)^2 - 4*a*(a*t^2+b*t+c) := by ring
    _ = _ := by rw [h, mul_zero, sub_zero]

/-- A nonzero square specialization determines the scalar square class. -/
theorem scalar_square {K : Type*} [Field K] (s t v : K)
    (h : s*v^2 = t^2) (hv : v ≠ 0) : s = (t/v)^2 := by
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hv), h]

/-- A square discriminant supplies a root of a genuine quadratic. -/
theorem quadratic_root {K : Type*} [Field K] (a b c w : K)
    (ha : 2*a ≠ 0) (hw : b^2-4*a*c = w^2) :
    ∃ t : K, a*t^2+b*t+c = 0 := by
  let t := (w-b)/(2*a)
  have ht : 2*a*t+b = w := by
    dsimp [t]
    rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  refine ⟨t, ?_⟩
  have hz : (2*a)*(2*a)*(a*t^2+b*t+c) = 0 := by
    calc
      _ = a*((2*a*t+b)^2 - (b^2-4*a*c)) := by ring
      _ = 0 := by rw [ht, hw, sub_self, mul_zero]
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero ha ha)

/-- All the available discriminant degree is forced at the eight labels.
Here v is the sum of the minimum orders of the multipliers there. -/
theorem disc_budget {j v cost : ℕ} (hg : j + v ≤ 12)
    (hl : 24 ≤ cost + 2*v) (hu : cost ≤ 2*j) :
    cost = 2*j ∧ j+v = 12 := by omega

/-- A scalar solution space this large cannot have rational-function rank three. -/
theorem rank_budget {ρ D : ℕ} (hd : D = 324*ρ) :
    3*(D+1) + (44*(D+1)-36*ρ) < 48*(D+1)-360*ρ := by omega

/-- Small quotient height contradicts the number of low-index sites. -/
theorem height_floor {h ρ R : ℕ} (hr : ρ ≤ 2)
    (hcount : 2*268435455+6+3*R ≤ 12*(h+ρ)+14) :
    40000000 < h := by omega

/-- In a possible linear relation the degree in the quotient would have to be five. -/
theorem linear_degree {j h R : ℕ} (hR : 25565277 ≤ R) (hs : 9*R ≤ 268435455)
    (hh : h ≤ 2*R+9)
    (hcount : 2*268435455+6+3*R ≤ 12*(h+2)+14)
    (hl : j*h ≤ 268435455+30000) (hu : 268435455 ≤ j*h+1000) :
    j = 5 := by
  by_contra bad
  rcases lt_or_gt_of_ne bad with low | high
  · have h4 := Nat.mul_le_mul_right h (show j ≤ 4 by omega)
    omega
  · have h6 := Nat.mul_le_mul_right h (show 6 ≤ j by omega)
    omega

/-- A rational function of degree five cannot realize the three distinct
multiplicity classes often enough. The additive error is 24 times 10,000. -/
theorem five_impossible {h R W : ℕ} (hR : 25565277 ≤ R)
    (hh : 5*h ≤ 268435455 + 30000)
    (hw : 4*268435455+8+4*R ≤ W+21)
    (hm : 3*W ≤ 64*(h+2)+720000) : False := by omega

/-- Losing one Taylor order on a small class still gives the quadratic budget. -/
theorem collision {ρ J W small d : ℕ}
    (hs : 2*small ≤ J+ρ) (hw : W ≤ d+7*(J+ρ)+105*ρ+small) :
    2*W ≤ 2*d+15*J+324*ρ := by omega

/-- Final comparison after charging all three local degrees simultaneously. -/
theorem escape {d R ρ δ J W : ℕ}
    (hj : J ≤ 2*R+6+δ)
    (hl : 4*d+8+4*R ≤ W+3*(6+δ)+8*(J+ρ))
    (hu : 2*W ≤ 2*d+15*J+324*ρ) :
    6*d+16 ≤ 54*R+37*(6+δ)+340*ρ := by omega

/-- The arithmetic implication includes the three rounding cases. -/
theorem endpoint {R ρ δ : ℕ} (hr : ρ ≤ 2) (hd : δ ≤ 1)
    (h : 6*268435455+16 ≤ 54*R+37*(6+δ)+340*ρ) :
    29826145 ≤ R ∧ (δ = 0 → 29826146 ≤ R) ∧ (δ = 0 → ρ = 1 → 29826152 ≤ R) := by
  omega

#print axioms translate_disc
#print axioms root_disc
#print axioms scalar_square
#print axioms quadratic_root
#print axioms disc_budget
#print axioms rank_budget
#print axioms height_floor
#print axioms linear_degree
#print axioms five_impossible
#print axioms collision
#print axioms escape
#print axioms endpoint

end ProximityGap.HalfSlopeQuotient
