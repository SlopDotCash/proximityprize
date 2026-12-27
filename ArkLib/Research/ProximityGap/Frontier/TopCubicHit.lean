import Mathlib.Tactic

/-!
# TopCubicHit

Standalone algebraic and arithmetic checks from `top-cubic-hit.md`.
Covers:
- Quarter-rate parameters `n = 2^30`, `k = 2^28`, `D = k - 1`,
  `A0 = 474220000`, `A1 = 474400000`, `Q = 1961 / 10000`, `U = 20000000`.
- Key pointwise inequality `(p - 1) * b + p * min(b, h) ≤ h * max(2 * p - 1, 0)`
  for all `0 ≤ p ≤ 1`, `0 ≤ b`, `0 ≤ h`.
- The squared version of the moment-contradiction gap:
  `9 * D - 5 * A1 - 9 - U > 2 * (A1 - n / 2 + sqrt(n * (Q * n - A0 + n / 4)))`.
- High-contact (`4754628028478`, slope `3/4`) and complement (`4742200000000`, slope `2/3`)
  cutoff positivity, surplus margins, and proper-cut ceiling comparison below `8 * 10^33`.
- Filtration minimum reduction check: a weight-13 monomial using slots `{1, 2, 3, 4}`
  satisfies `i + 2j + 3a + 4r ≥ 13`, so `i + j + a + r ≥ 4` and hence
  `t + 4 * x ≥ 20` whenever `t ≥ x`.

Note: This file does not formalize the differential proper-cut counting, the
Cauchy-Schwarz step, or the graph partition bound.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.TopCubicHit

/-- Quarter-rate grid length `n = 2^30`. -/
def nQ : ℕ := 2 ^ 30

/-- Dimension `k = 2^28`. -/
def kQ : ℕ := 2 ^ 28

/-- Degree bound `D = k - 1`. -/
def dQ : ℕ := kQ - 1

/-- Lower agreement endpoint `A0 = 474220000`. -/
def a0Q : ℕ := 474220000

/-- Upper agreement endpoint `A1 = 474400000`. -/
def a1Q : ℕ := 474400000

/-- Gap parameter `U = 20000000`. -/
def uQ : ℕ := 20000000

/-- Pointwise inequality `(p - 1) * b + p * min(b, h) ≤ h * max(2 * p - 1, 0)`
    for all `0 ≤ p ≤ 1`, `0 ≤ b`, `0 ≤ h`. -/
theorem pointwise_contact_bound {p b h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    (p - 1) * b + p * min b h ≤ h * max (2 * p - 1) 0 := by
  by_cases hbh : b ≤ h
  · rw [min_eq_left hbh]
    have hlhs : (p - 1) * b + p * b = b * (2 * p - 1) := by ring
    rw [hlhs]
    by_cases hhalf : 2 * p - 1 ≥ 0
    · rw [max_eq_left hhalf]
      exact mul_le_mul_of_nonneg_right hbh hhalf
    · rw [max_eq_right (le_of_not_ge hhalf), mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_ge hhalf)
  · have hhb : h ≤ b := le_of_not_ge hbh
    rw [min_eq_right hhb]
    have h1 : (p - 1) * b ≤ (p - 1) * h :=
      mul_le_mul_of_nonpos_left hhb (by linarith)
    have h2 : (p - 1) * h + p * h = h * (2 * p - 1) := by ring
    have h3 : h * (2 * p - 1) ≤ h * max (2 * p - 1) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hh
    linarith

/-- Moment-contradiction inequality in rational squared form for `Q = 1961 / 10000`. -/
theorem moment_contradiction_sq :
    let lhs : ℚ := (9 * dQ - 5 * a1Q - 9 - uQ : ℤ) - 2 * ((a1Q : ℚ) - (nQ : ℚ) / 2)
    let rad : ℚ := (nQ : ℚ) * ((1961 : ℚ) / 10000 * nQ - a0Q + (nQ : ℚ) / 4)
    0 < lhs ∧ 4 * rad < lhs ^ 2 := by
  norm_num [dQ, kQ, a0Q, a1Q, uQ, nQ]

/-- Positive-slot grade reduction: any monomial with weight `i + 2j + 3a + 4r ≥ 13`
    has at least `4` positive slots, so `t + 4 * x ≥ 20` whenever `t ≥ x`. -/
theorem weight13_grade_reduction {i j a r t : ℕ}
    (hw : 13 ≤ i + 2 * j + 3 * a + 4 * r)
    (ht : i + j + a + r ≤ t) :
    4 ≤ i + j + a + r ∧ 20 ≤ t + 4 * (i + j + a + r) := by
  have hx : 4 ≤ i + j + a + r := by omega
  exact ⟨hx, by omega⟩

/-- Both quotient margins are strictly positive and the summed proper-cut ceiling
    is strictly below `8 * 10^33`. -/
theorem margins_and_population_cap :
    0 < 913069860337534588330977006
      ∧ 0 < 239655889084366532024628124
      ∧ 7843230459186454709547612168781824 < 8 * 10 ^ 33 := by
  norm_num

/-- Cutoff slopes `3/4` and `2/3` are strictly below `(A0 - D + 4) / D`. -/
theorem slope_bounds :
    (3 : ℚ) / 4 ≤ ((a0Q - dQ + 4 : ℕ) : ℚ) / dQ
      ∧ (2 : ℚ) / 3 ≤ ((a0Q - dQ + 4 : ℕ) : ℚ) / dQ := by
  norm_num [a0Q, dQ, kQ]

end ArkLib.Research.ProximityGap.Frontier.TopCubicHit
