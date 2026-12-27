import Mathlib.Tactic

/-!
# FourFiveExtraAgreements

Standalone parameter and exponent checks from `four-five-extra-agreements.md`.
Covers:
- For every row `(d, a, w, b, l, am1)` of the five-case table (`d ∈ {4, 5}`):
  - `1 ≤ a ≤ 3`, `w ≤ 3 - a`, `b ≤ a + 2 - d`, `d - 2 ≤ a`,
  - `l = d + b - a - w`, and `am1 = a - 1`.
- Crossing comparison for `T = min(p, n^(3/2))`:
  - At `b = 0` (`d = 4` -> `1 / (n * T^3)` and `d = 5` -> `1 / (n * T^4)`),
    `T^2 ≥ n^3` implies `n^10 ≤ n^2 * T^6` and `n^6 ≤ n * T^4`.
  - At `b = 1` (`d = 4` -> `1 / T^4`), `T^2 ≥ n^3` implies `n^5 ≤ T^4`.

Note: This file does not formalize the switch-family concentration proof or the
rational-function rigidity step.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.FourFiveExtraAgreements

/-- Structure representing one row `(d, a, w, b, l, a - 1)` of the five-case table. -/
structure CaseRow where
  d : ℕ
  a : ℕ
  w : ℕ
  b : ℕ
  l : ℕ
  am1 : ℕ
deriving DecidableEq

/-- The five cases from `four-five-extra-agreements.md`. -/
def fiveCases : List CaseRow := [
  ⟨4, 2, 1, 0, 1, 1⟩,
  ⟨4, 2, 0, 0, 2, 1⟩,
  ⟨4, 3, 0, 0, 1, 2⟩,
  ⟨4, 3, 0, 1, 2, 2⟩,
  ⟨5, 3, 0, 0, 2, 2⟩
]

/-- Every row satisfies the parameter bounds `1 ≤ a ≤ 3`, `w ≤ 3 - a`, `d - 2 ≤ a`,
    `b ≤ a + 2 - d`, `l + a + w = d + b`, and `am1 + 1 = a`. -/
theorem five_cases_valid :
    fiveCases.all (fun r =>
      decide (1 ≤ r.a ∧ r.a ≤ 3 ∧ r.w ≤ 3 - r.a ∧ r.d - 2 ≤ r.a ∧
              r.b ≤ r.a + 2 - r.d ∧ r.l + r.a + r.w = r.d + r.b ∧ r.am1 + 1 = r.a)) = true := by
  decide

/-- The three `d = 4, b = 0` cases satisfy `1 / (n * T^3) ≤ 1 / n^5` when `T ≥ n^(3/2)`
    (checked in squared form `n^2 * T^6 ≥ n^10`, i.e., `T^2 ≥ n^3`). -/
theorem d4_b0_large_T {n T : ℕ} (hT : n ^ 3 ≤ T ^ 2) :
    n ^ 10 ≤ n ^ 2 * T ^ 6 := by
  have h1 : n ^ 9 ≤ T ^ 6 := by
    calc n ^ 9 = (n ^ 3) ^ 3 := by ring
      _ ≤ (T ^ 2) ^ 3 := Nat.pow_le_pow_left hT 3
      _ = T ^ 6 := by ring
  have h2 : n ^ 10 ≤ n ^ 11 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (by decide)
  calc n ^ 10 ≤ n ^ 11 := h2
    _ = n ^ 2 * n ^ 9 := by ring
    _ ≤ n ^ 2 * T ^ 6 := Nat.mul_le_mul_left (n ^ 2) h1

/-- The `d = 4, b = 1` case satisfies `1 / T^4 ≤ 1 / n^5` when `T^2 ≥ n^3`. -/
theorem d4_b1_large_T {n T : ℕ} (hT : n ^ 3 ≤ T ^ 2) :
    n ^ 5 ≤ T ^ 4 := by
  calc n ^ 5 ≤ n ^ 6 := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (by decide)
    _ = (n ^ 3) ^ 2 := by ring
    _ ≤ (T ^ 2) ^ 2 := Nat.pow_le_pow_left hT 2
    _ = T ^ 4 := by ring

/-- The `d = 5, b = 0` case satisfies `1 / (n * T^4) ≤ 1 / n^6` when `T^2 ≥ n^3`. -/
theorem d5_b0_large_T {n T : ℕ} (hT : n ^ 3 ≤ T ^ 2) :
    n ^ 6 ≤ n * T ^ 4 := by
  have h := d4_b1_large_T hT
  calc n ^ 6 = n * n ^ 5 := by ring
    _ ≤ n * T ^ 4 := Nat.mul_le_mul_left n h

/-- At `n = 2^30`, any `p ≥ n^(3/2)` satisfies `n^3 ≤ p^2`, and in particular `p ≥ 2^45`. -/
theorem bls_scale_crossing : (2 ^ 30) ^ 3 = (2 ^ 45) ^ 2 := by
  norm_num

/-- Every row has `l + am1 ≥ 2`, ensuring at least two linear constraints besides product. -/
theorem five_cases_constraints :
    fiveCases.all (fun r => decide (2 ≤ r.l + r.am1)) = true := by
  decide

end ArkLib.Research.ProximityGap.Frontier.FourFiveExtraAgreements
