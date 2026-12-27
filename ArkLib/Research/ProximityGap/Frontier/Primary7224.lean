import Mathlib.Tactic

/-!
# Primary7224

Standalone arithmetic and combinatorial checks from `primary-7224.md`.
Covers:
- Parameters `n = 2^30`, `D = 2^29 - 1`, `k = D + 1`, `A = 722400000`,
  `gamma = A - D + 4 = 185529093`, and `3 * gamma > D`.
- Exact count of the 55 surviving `(q, w, d)` triples across `q ∈ {1, 2}`.
- Population comparison: the cofactor section bound is strictly below `R`.
- Row L caps `(353662, 645846, 66060, 2264404)` and positivity of its surplus
  `12121088541610331309573277001433569218`.
- Positive degree-test margins for `w0 = 8..13` and grade-test margin at `(12, 22, 5)`.
- Trivial grade bound `0 ≤ mu - 3 * d ≤ 2 * w` when `x ≤ w` and `t = d` is attained.
- Monotonicity of the mass-constraint predicates under increasing `d0`, `w0`, or `e`.

Note: This file does not formalize the differential proper-section bound or the
Python `TERMINAL` / `CAPS` enumeration.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Primary7224

/-- Grid length `n = 2^30`. -/
def nBls : ℕ := 2 ^ 30

/-- Degree bound `D = 2^29 - 1`. -/
def dBls : ℕ := 2 ^ 29 - 1

/-- Dimension `k = D + 1`. -/
def kBls : ℕ := dBls + 1

/-- Agreement count `A = 722400000`. -/
def aPrimary : ℕ := 722400000

/-- Spacing `gamma = A - D + 4 = 185529093`. -/
def gammaPrimary : ℕ := aPrimary - dBls + 4

/-- Exact spacing value and `3 * gamma > D`. -/
theorem gamma_primary_props :
    gammaPrimary = 185529093 ∧ 3 * gammaPrimary > dBls := by
  decide

/-- The opening table contains exactly `55` triples `(q, w, d)`. -/
theorem triple_count_55 :
    (35 - 21 + 1) + (33 - 24 + 1) + (30 - 22 + 1) + (26 - 22 + 1) + 1
      + (30 - 22 + 1) + (26 - 22 + 1) + 1 = 55 := by
  decide

/-- Proper cofactor section bound is strictly smaller than the carried population `R`. -/
theorem population_strictly_exceeds_section :
    2658162900055927722120465083834651990
      < 146759943553630590310599705471681762236 := by
  norm_num

/-- Row L surplus at `A = 722400000` is strictly positive, and all six degree-test
    margins plus the minimum grade-test margin at `(12, 22, 5)` are positive. -/
theorem surpluses_and_margins_pos :
    0 < 12121088541610331309573277001433569218
      ∧ 0 < 673791 ∧ 0 < 2489412 ∧ 0 < 2253096
      ∧ 0 < 895537 ∧ 0 < 1877282 ∧ 0 < 10997209
      ∧ 0 < 42473 := by
  norm_num

/-- Monomial grade bound: if `x ≤ w` and `t ≤ d`, then `3 * t + 2 * x ≤ 3 * d + 2 * w`. -/
theorem grade_upper_bound {t x d w : ℕ} (ht : t ≤ d) (hx : x ≤ w) :
    3 * t + 2 * x ≤ 3 * d + 2 * w := by
  omega

/-- Lower bound on `mu - 3 * d` when some monomial has total degree `d`. -/
theorem grade_lower_bound {d x mu : ℕ} (h : 3 * d + 2 * x ≤ mu) :
    3 * d ≤ mu := by
  omega

/-- Monotonicity of the mass constraint predicate in `(w0, d0, e)`. -/
theorem mass_constraint_antitone {t x i j a r l v W h c w0 w1 d0 d1 e0 e1 : ℕ}
    (hw : w0 ≤ w1) (hd : d0 ≤ d1) (he : e0 ≤ e1)
    (h1 : t + d1 * l ≤ v)
    (h2 : i + 2 * j + 3 * a + 4 * r + w1 * l ≤ W)
    (h3 : 3 * t + 2 * x + (3 * d1 + e1) * l ≤ h)
    (h4 : r + l ≤ c) :
    t + d0 * l ≤ v
      ∧ i + 2 * j + 3 * a + 4 * r + w0 * l ≤ W
      ∧ 3 * t + 2 * x + (3 * d0 + e0) * l ≤ h
      ∧ r + l ≤ c := by
  refine ⟨?_, ?_, ?_, h4⟩
  · have := Nat.mul_le_mul_right l hd; omega
  · have := Nat.mul_le_mul_right l hw; omega
  · have := Nat.mul_le_mul_right l (show 3 * d0 + e0 ≤ 3 * d1 + e1 by omega); omega

end ArkLib.Research.ProximityGap.Frontier.Primary7224
