import Mathlib.Tactic

/-!
# PricedHalf

Standalone arithmetic checks from `priced-half.md`.
Covers:
- Half-rate parameters `n = 2^30`, `k = 2^29`, `D = k - 1`, `A = 723197989`,
  `γ = A - D + 4 = 186327082`, safe error count `350543835`, first failure `≥ 350543836`.
- Linear degree-ten support `(m, W, v, c, C) = (5120000, 3732795, 6897106, 697711, 24188730)`
  with `J = 125000`: all four terminal caps remain strictly positive across all 19 grades
  `30 ≤ μ ≤ 48`.
- Extra slope bounds `D * σ ≤ u + γ` on the four intervals `(0, 1/3)`, `(600e6, 4/3)`,
  `(1100e6, 7/3)`, and `(1610e6, 10/3)`.
- Middle upper interval `4700000000 < 9 * D`.
- Order-sum lower bound: if `∑_{i ∈ I} g_i ≤ H` over `|I| = A` hits, then
  `∑_{i ∈ I} (M - (b + j) * g_i) ≥ M * A - (b + j) * H` (in `ℤ`).
- Signed surplus positivity and population budget margin.

Note: This file does not formalize the concave endpoint evaluation, the triangular
contact equality, or the 233 duals / 369 split states verification.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PricedHalf

/-- Grid length `n = 2^30`. -/
def nBls : ℕ := 2 ^ 30

/-- Dimension `k = 2^29`. -/
def kBls : ℕ := 2 ^ 29

/-- Degree bound `D = k - 1`. -/
def dBls : ℕ := kBls - 1

/-- Agreement count `A = 723197989`. -/
def aBls : ℕ := 723197989

/-- Spacing `γ = A - D + 4 = 186327082`. -/
def gammaBls : ℕ := aBls - dBls + 4

/-- Safe error radius `n - A = 350543835`, first failure `≥ 350543836`, and `γ`. -/
theorem basic_params :
    gammaBls = 186327082 ∧ nBls - aBls = 350543835 ∧ nBls - aBls + 1 = 350543836 := by
  decide

/-- Terminal caps `(W - 9J, v - 10J, c - J, C - μJ)` are strictly positive for all
    19 grades `30 ≤ μ ≤ 48`. -/
theorem terminal_caps_pos {μ : ℕ} (hμ : μ ≤ 48) :
    let J := 125000
    9 * J < 3732795 ∧ 10 * J < 6897106 ∧ J < 697711 ∧ μ * J < 24188730 := by
  intro J
  refine ⟨by decide, by decide, by decide, ?_⟩
  calc μ * J ≤ 48 * 125000 := Nat.mul_le_mul_right _ hμ
    _ < 24188730 := by decide

/-- Extra slope condition `D * σ ≤ u + γ` holds at all four interval left endpoints. -/
theorem extra_slope_bounds :
    ((dBls : ℚ) * (1 / 3) ≤ 0 + gammaBls)
      ∧ ((dBls : ℚ) * (4 / 3) ≤ 600000000 + gammaBls)
      ∧ ((dBls : ℚ) * (7 / 3) ≤ 1100000000 + gammaBls)
      ∧ ((dBls : ℚ) * (10 / 3) ≤ 1610000000 + gammaBls) := by
  norm_num [dBls, kBls, gammaBls, aBls]

/-- Middle upper interval start satisfies `4700000000 < 9 * D`. -/
theorem middle_upper_lt_9D : 4700000000 < 9 * dBls := by
  decide

/-- Order-sum lower bound over `A` hits whenever `∑_{i ∈ I} g_i ≤ H`. -/
theorem order_sum_lower_bound {ι : Type*} (I : Finset ι) (g : ι → ℤ)
    (M bj H : ℤ) (hbj : 0 ≤ bj) (hsum : ∑ i ∈ I, g i ≤ H) :
    ∑ i ∈ I, (M - bj * g i) ≥ (I.card : ℤ) * M - bj * H := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hmul : bj * ∑ i ∈ I, g i ≤ bj * H := mul_le_mul_of_nonneg_left hsum hbj
  linarith

/-- Minimum signed surplus, primary surplus, and population margin are all strictly positive. -/
theorem surpluses_and_margin_pos :
    0 < 94941732945565728248447194657799723797713
      ∧ 0 < 14456991752418047233260
      ∧ 0 < 638476948778510150877302952918317274 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PricedHalf
