/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Vanishing of the 1539th derivative along a polynomial-section component
(`quarter-list-jet-derivation.md`)

Standalone Mathlib-only formalization of the quotient-rule numerator recurrence, degree growth
bound, odd-factorial nonvanishing mod `p > 2 q`, and exact Bezout/threshold parameter checks from
`docs/research/proximity-gap/quarter-list-jet-derivation.md`
(`scripts/probes/probe_quarter_list_jet_derivation.py`):

1. **`jet_derivation_quotient_rule`:** over any field `K` with `T != 0`, proves the chain-rule
   step `gX + V * gZ + U'' * T = 0 -> U'' = -(gX + V * gZ) / T` and the exact numerator update
   for `d/dX (P / T^a) = (T^2 (PX + V PZ) + T B PV - a P (T (TX + V TZ) + B TV)) / T^(a + 2)`
   when `dP = PX + V PZ + (B/T) PV` and `dT = TX + V TZ + (B/T) TV`.
2. **`jet_derivation_degree_step`:** induction proving `deg P_j <= 1 + 2 b (j - 1)` for all
   `j >= 1` (hence `deg P_{u + 1} <= 1 + 2 b u`) when `deg P_1 = 1` and each step adds at most
   `2 b`.
3. **`jet_half_power_coeff_ne_zero`:** for every prime `p > 2 q` (`q >= 1`), the cleared
   half-integer falling factorial `prod_{j < q} (1 - 2 j)` is nonzero in `ZMod p` (since each
   factor is odd with absolute value `< p`).
4. **`quarter_jet_derivation_params`:** verifies `s = 30`, `v = 8`, `b <= 38`, `u = 1538`,
   `q = 1539`, `M = 1,072,766,345`, `b (b - 1) + b (1 + 2 b u) <= 38^2 (1 + 2 * 1538) = 4,443,188
   < ceil(M / 38) = 28,230,694`, `2 q = 3078`, `2 v - 1 = 15`, and `2 (n - 3080) - (n - 4) =
   n - 6156 > 0` for `n = 2^30`.

This file does NOT formalize Gauss's lemma, projective Bezout over `K^bar`, resultant degree
bounds, formal Laurent-series extraction at a simple root of `N`, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterListJetDerivation

open Finset

/-! ### 1. Chain-rule step and quotient-rule numerator update -/

theorem jet_derivation_quotient_rule {K : Type*} [Field K]
    (gX gZ V T U'' PX PZ PV TX TZ TV P : K) (a : ℕ) (hT : T ≠ 0) :
    let B := -(gX + V * gZ)
    let dP := PX + V * PZ + (B / T) * PV
    let dT := TX + V * TZ + (B / T) * TV
    (gX + V * gZ + U'' * T = 0 → U'' = B / T) ∧
    (dP * T ^ a - (a : K) * P * T ^ (a - 1) * dT) / T ^ (2 * a) =
      (T ^ 2 * (PX + V * PZ) + T * B * PV -
        (a : K) * P * (T * (TX + V * TZ) + B * TV)) / T ^ (a + 2) := by
  dsimp only
  constructor
  · intro h
    rw [eq_div_iff hT]
    linear_combination h
  · cases a with
    | zero =>
      simp only [mul_zero, pow_zero, mul_one, Nat.cast_zero, zero_mul, sub_zero, zero_add]
      field_simp [hT]
    | succ k =>
      have hpow : T ^ (2 * (k + 1)) = T ^ k * T ^ (k + 2) := by
        rw [← pow_add]; congr 1; omega
      have hpow1 : T ^ (k + 1) = T ^ k * T := by rw [pow_succ]
      rw [Nat.add_sub_cancel, hpow, hpow1]
      field_simp [hT]
      ring

/-! ### 2. Degree growth bound `deg P_j <= 1 + 2 b (j - 1)` -/

theorem jet_derivation_degree_step (degP : ℕ → ℕ) (b u : ℕ)
    (h1 : degP 1 ≤ 1)
    (hstep : ∀ j, 1 ≤ j → degP (j + 1) ≤ degP j + 2 * b) :
    (∀ j, 1 ≤ j → degP j ≤ 1 + 2 * b * (j - 1)) ∧
    degP (u + 1) ≤ 1 + 2 * b * u := by
  have hall : ∀ j, 1 ≤ j → degP j ≤ 1 + 2 * b * (j - 1) := by
    intro j hj
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simpa using h1
      · have hk1 : 1 ≤ k := by omega
        have hprev := ih hk1
        have hst := hstep k hk1
        calc degP (k + 1) ≤ degP k + 2 * b := hst
          _ ≤ (1 + 2 * b * (k - 1)) + 2 * b := by omega
          _ = 1 + 2 * b * ((k + 1) - 1) := by
                have : (k + 1) - 1 = (k - 1) + 1 := by omega
                rw [this]; ring
  exact ⟨hall, by simpa using hall (u + 1) (by omega)⟩

/-! ### 3. Nonvanishing of `prod_{j < q} (1 - 2 j)` mod `p > 2 q` -/

theorem jet_half_power_coeff_ne_zero (p q : ℕ) [Fact (Nat.Prime p)]
    (hq : 1 ≤ q) (hp : 2 * q < p) :
    (∏ j ∈ range q, ((1 - 2 * (j : ℤ)) : ZMod p)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hjq : j < q := mem_range.mp hj
  intro hzero
  have hzero' : ((1 - 2 * (j : ℤ) : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_ofNat]
    exact hzero
  have hdvd : (p : ℤ) ∣ (1 - 2 * (j : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (1 - 2 * (j : ℤ)) p).mp hzero'
  have hne : (1 - 2 * (j : ℤ)) ≠ 0 := by omega
  have hle : p ≤ (1 - 2 * (j : ℤ)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hdvd)
  omega

/-! ### 4. Exact Bezout, threshold, and root-count parameters -/

theorem quarter_jet_derivation_params :
    let n : ℕ := 2 ^ 30
    let s : ℕ := 30
    let v : ℕ := 8
    let B : ℕ := s + v
    let u : ℕ := 1538
    let q : ℕ := u + 1
    let M : ℕ := 1072766345
    B = 38 ∧
    q = 1539 ∧
    2 * q = 3078 ∧
    2 * v - 1 = 15 ∧
    B * (B - 1) + B * (1 + 2 * B * u) ≤ B ^ 2 * (1 + 2 * u) ∧
    B ^ 2 * (1 + 2 * u) = 4443188 ∧
    (M + B - 1) / B = 28230694 ∧
    B ^ 2 * (1 + 2 * u) < (M + B - 1) / B ∧
    (∀ b ≤ 38, b * (b - 1) + b * (1 + 2 * b * u) ≤ 4443188) ∧
    2 * (n - 3080) - (n - 4) = n - 6156 ∧
    6156 < n := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  intro b hb
  cases b with
  | zero => simp
  | succ k =>
    have : k + 1 - 1 = k := rfl
    rw [this]; nlinarith

end ArkLib.Research.ProximityGap.Frontier.QuarterListJetDerivation
