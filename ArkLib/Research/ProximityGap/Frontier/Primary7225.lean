import Mathlib.Tactic

/-!
# Primary7225

Standalone arithmetic checks from `primary-7225.md`.
Covers:
- Half-rate parameters `n = 2^30`, `D = 2^29 - 1`, `k = D + 1`, `A = 722500000`,
  `γ = A - D + 4 = 185629093`, and `3 * γ > D`.
- Population comparison: the proper cofactor section bound is strictly below the
  residual census population lower bound.
- Free-source caps `(353662, 646316, 66060, 2269006)` fit strictly below `k - 2600`.
- Row L and Row X surplus values are positive.
- Monomial grade `grade t x = 3 * t + 2 * x` and grade-shift monotonicity.
- Optional agreement count `722600000` also satisfies `3 * γ > D`.

Note: This file does not formalize the differential proper-section bound,
the height refinement, or the Python `TERMINAL` table intersection.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Primary7225

/-- Grid length `n = 2^30`. -/
def nBls : ℕ := 2 ^ 30

/-- Degree bound `D = 2^29 - 1`. -/
def dBls : ℕ := 2 ^ 29 - 1

/-- Dimension `k = D + 1 = 2^29`. -/
def kBls : ℕ := dBls + 1

/-- Primary agreement count `A = 722500000`. -/
def aPrimary : ℕ := 722500000

/-- Spacing `γ = A - D + 4 = 185629093`. -/
def gammaPrimary : ℕ := aPrimary - dBls + 4

/-- Exact spacing value and `3 * γ > D`. -/
theorem gamma_primary_props :
    gammaPrimary = 185629093 ∧ 3 * gammaPrimary > dBls := by
  decide

/-- Proper cofactor section bound is strictly smaller than the carried population. -/
theorem population_strictly_exceeds_section :
    2658162900055927722120465083834651990
      < 146759943553630590310599705471681762236 := by
  norm_num

/-- Free-source weight, degree, and last-degree caps fit below `k - 2600`. -/
theorem cofactor_caps_below_k :
    353662 < kBls - 2600 ∧ 646316 < kBls - 2600 ∧ 66060 < kBls - 2600 := by
  decide

/-- Free-source grade cap `2269006` fits strictly below `k - 2600`. -/
theorem cofactor_grade_cap_below_k : 2269006 < kBls - 2600 := by
  decide

/-- Row L and Row X surpluses at `A = 722500000` are strictly positive. -/
theorem row_surpluses_pos :
    0 < 12757036155549714715410235225433569218
      ∧ 0 < 11827446378078596948677226824400525978 := by
  norm_num

/-- Optional higher agreement count `722600000` also satisfies `3 * γ > D`. -/
theorem optional_7226_spacing :
    let gamma2 := 722600000 - dBls + 4
    gamma2 = 185729093 ∧ 3 * gamma2 > dBls := by
  decide

/-- Grade of a monomial with total degree `t` and positive-slot degree `x`. -/
def grade (t x : ℕ) : ℕ := 3 * t + 2 * x

/-- Grade is additive under monomial multiplication. -/
theorem grade_add (t1 x1 t2 x2 : ℕ) :
    grade (t1 + t2) (x1 + x2) = grade t1 x1 + grade t2 x2 := by
  simp only [grade]
  ring

/-- Grade is monotone in both total degree and positive-slot degree. -/
theorem grade_mono {t1 x1 t2 x2 : ℕ} (ht : t1 ≤ t2) (hx : x1 ≤ x2) :
    grade t1 x1 ≤ grade t2 x2 := by
  simp only [grade]
  omega

end ArkLib.Research.ProximityGap.Frontier.Primary7225
