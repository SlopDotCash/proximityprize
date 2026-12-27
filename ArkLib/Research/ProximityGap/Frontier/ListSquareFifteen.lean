import Mathlib.Tactic

/-!
# ListSquareFifteen

Standalone arithmetic and algebraic checks from `list-square-fifteen.md`.
Covers:
- BLS coset parameters `n = 2^30`, `D = 2^26 - 1`, `A = 71303168`,
  constant-translate cap `n / A = 15`, excess `16 * A - n = D + 1`, and period-1 cap `15 * d ≤ D`.
- Exact arithmetic ceilings for excluding sixteen messages using the two BLS shared periods
  `a = 2437` and `b' = 242243` with Wronskian parameter `e = 500`:
  `63,792,502 < D + 1` and `59,875,182 < D + 1`.
- Feasibility of attaining fifteen messages with `d = D / 15 = 4473924`.
- Pell parametrization equivalence `y^2 + 2*I*w*y - 1 = 0 ↔ w = I*(y - y⁻¹)/2` (`I^2 = -1`).
- Odd-order point distinctness: `y^(2*t) = 1` with `t` odd implies `y ≠ -y⁻¹`.

Note: This file does not formalize the Riemann-Hurwitz genus bound or the Wronskian
gcd proof.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListSquareFifteen

/-- BLS coset size `n = 2^30`. -/
def nBls : ℕ := 2 ^ 30

/-- Degree bound `D = 2^26 - 1`. -/
def dBls : ℕ := 2 ^ 26 - 1

/-- Agreement threshold `A = 71303168`. -/
def aBls : ℕ := 71303168

/-- First BLS odd shared period `a = 2437`. -/
def periodA : ℕ := 2437

/-- Second BLS odd shared period `b' = 242243`. -/
def periodB : ℕ := 242243

/-- Constant-translate cap `⌊n / A⌋ = 15`. -/
theorem constant_translate_cap : nBls / aBls = 15 := by
  decide

/-- Excess occupancy for 16 messages equals `D + 1 = 67108864`. -/
theorem sixteen_msg_excess : 16 * aBls - nBls = 67108864 ∧ 16 * aBls - nBls = dBls + 1 := by
  decide

/-- Maximum Chebyshev degree `d = ⌊D / 15⌋ = 4473924`. -/
theorem attainment_degree : dBls / 15 = 4473924 := by
  decide

/-- Attainment feasibility: `15` messages fit in degree `D` and disjoint extra hits fit in `n`. -/
theorem attainment_feasible :
    let d := dBls / 15
    15 * d ≤ dBls ∧ 15 * (aBls - d) ≤ nBls - d := by
  decide

/-- Period-1 excess alone is capped at `15 * d ≤ D < D + 1`. -/
theorem period_one_insufficient {d : ℕ} (h : 15 * d ≤ dBls) : 15 * d < dBls + 1 := by
  omega

/-- Excess ceiling for shared period `t = a = 2437` with `e = 500` is strictly below `D + 1`. -/
theorem period_a_ceiling :
    let main := (15 * nBls + 500 * dBls) / 1001 + 500 * (dBls / periodA)
    let smaller := 15 * (dBls / periodA)
    main + smaller = 63792502 ∧ main + smaller < dBls + 1 := by
  decide

/-- Excess ceiling for shared period `t = b' = 242243` with `e = 500` is strictly below `D + 1`. -/
theorem period_b_ceiling :
    let main := (15 * nBls + 500 * dBls) / 1001 + 500 * (dBls / periodB)
    let smaller := 15 * periodA * (dBls / periodB)
    main + smaller = 59875182 ∧ main + smaller < dBls + 1 := by
  decide

/-- Pell quadratic parametrization: for `I^2 = -1` and `y ≠ 0`,
    `y^2 + 2*I*w*y - 1 = 0` iff `w = I * (y - y⁻¹) / 2`. -/
theorem pell_param_iff {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    {I w y : K} (hI : I ^ 2 = -1) (hy : y ≠ 0) :
    y ^ 2 + 2 * I * w * y - 1 = 0 ↔ w = I * (y - y⁻¹) / 2 := by
  constructor
  · intro h
    have hmul : I * (y ^ 2 + 2 * I * w * y - 1) = 0 := by rw [h, mul_zero]
    have hlin : I * (y ^ 2 - 1) - 2 * w * y = 0 := by
      calc I * (y ^ 2 - 1) - 2 * w * y
          = I * (y ^ 2 + 2 * I * w * y - 1) - 2 * w * y * (I ^ 2 + 1) := by ring
        _ = 0 := by rw [hmul, hI]; ring
    have hw : 2 * w * y = I * (y ^ 2 - 1) := by linear_combination -hlin
    field_simp [hchar, hy]
    linear_combination hw
  · intro h
    rw [h]
    field_simp [hchar, hy]
    linear_combination (y ^ 2 - 1) * hI

/-- Two roots `y` and `-y⁻¹` of `y^(2*t) = 1` are distinct whenever `t` is odd
    and `char K ≠ 2`. -/
theorem odd_order_roots_distinct {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    {y : K} {t : ℕ} (ht : Odd t) (hy : y ≠ 0) (hord : y ^ t = 1) :
    y ≠ -y⁻¹ := by
  intro heq
  have hsq : y ^ 2 = -1 := by
    have : y * y = -1 := by
      calc y * y = y * (-y⁻¹) := by rw [← heq]
        _ = -(y * y⁻¹) := by ring
        _ = -1 := by rw [mul_inv_cancel₀ hy]
    simpa [pow_two] using this
  have hneg : (-1 : K) ^ t = 1 := by
    calc (-1 : K) ^ t = (y ^ 2) ^ t := by rw [hsq]
      _ = (y ^ t) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 1 := by rw [hord]; norm_num
  rw [ht.neg_one_pow] at hneg
  have h2 : (2 : K) = 0 := by linear_combination -hneg
  exact hchar h2

end ArkLib.Research.ProximityGap.Frontier.ListSquareFifteen
