/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Active Products

Arithmetic and degree-filtration bounds from the half-rate active-product
critical-factor analysis (`docs/research/proximity-gap/active-products.md`).

Main results:
- `ap_params`: exact parameter relations for `n = 2^30`, `D = 2^29 - 1`,
  `A = 722000000`, `gamma = A - D + 4`, `m = 240000`, and `L = m * A`.
- `ap_test_row_bounds`: each contained test row (`Q`, `T`, `W`) lies within the
  Source row caps `(W, v, c, C) = (180048, 322758, 33030, 1131402)`.
- `ap_surplus_lower_bound`: summation-by-parts bound
  `S <= sum_{i} i * eta * (Z_i - Z_{i+1}) <= eta * sum_{i} Z_i` for any
  antitone finite sequence `Z : Fin (k + 1) -> Nat` with `Z k = 0`.
- `ap_grade_bound`: the critical-factor grade `max (3 * d) (5 * ((w + 3) / 4))`
  dominates both `3 * d` and `w` (up to integer rounding) for `d <= 56`, `w <= 17`.
- `ap_deficit_degree_cap`: from `D * t <= L + W - b - i * (dg + wg)` and
  `b > (i - 1) * eta` with `dg + wg + eta >= h * D / k`, we deduce
  `k * t + h * i <= (k * (L + W + eta)) / D`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact arithmetic parameters for the half-rate active-product setting. -/
theorem ap_params :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722000000
    let gamma : ℕ := A - D + 4
    let m : ℕ := 240000
    let L : ℕ := m * A
    n = 1073741824 ∧ D = 536870911 ∧ gamma = 185129093 ∧ L = 173280000000000 := by
  norm_num

/-- Each contained test row (Q, T, W) is bounded componentwise by the Source row caps. -/
theorem ap_test_row_bounds :
    (175488 ≤ 180048 ∧ 322758 ≤ 322758 ∧ 26439 ≤ 33030 ∧ 1131303 ≤ 1131402) ∧
    (180048 ≤ 180048 ∧ 321345 ≤ 322758 ∧ 32679 ≤ 33030 ∧ 1129083 ≤ 1131402) ∧
    (176511 ≤ 180048 ∧ 322023 ≤ 322758 ∧ 33030 ≤ 33030 ∧ 1131402 ≤ 1131402) := by
  decide

/-- Summation-by-parts bound for a decreasing sequence of quotient counts. -/
theorem ap_surplus_lower_bound (k : ℕ) (eta : ℕ) (Z : ℕ → ℕ)
    (hanti : ∀ i, i < k → Z (i + 1) ≤ Z i) (hend : Z k = 0) :
    (∑ i ∈ Finset.range k, (i + 1) * eta * (Z i - Z (i + 1))) ≤
      eta * ∑ i ∈ Finset.range k, Z i := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hZ : ∀ i, i < m → Z (i + 1) ≤ Z i := fun i hi => hanti i (Nat.lt_succ_of_lt hi)
    have hsum :
        (∑ i ∈ Finset.range (m + 1), (i + 1) * (Z i - Z (i + 1))) =
          ∑ i ∈ Finset.range (m + 1), Z i := by
      clear ih eta hZ
      induction m generalizing Z with
      | zero => simp [hend]
      | succ r ihr =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hstep := ihr (fun j => Z j) (fun i hi => hanti i (by omega))
        have hlast : Z (r + 1 + 1) = 0 := hend
        rw [hlast, Nat.sub_zero]
        have hprev :
            (∑ i ∈ Finset.range (r + 1), (i + 1) * (Z i - Z (i + 1))) + (r + 2) * Z (r + 1) =
              (∑ i ∈ Finset.range (r + 1), Z i) + Z (r + 1) := by
          have :
              ∀ (n : ℕ) (f : ℕ → ℕ),
                (∀ i, i < n → f (i + 1) ≤ f i) →
                  (∑ i ∈ Finset.range n, (i + 1) * (f i - f (i + 1))) + n * f n =
                    ∑ i ∈ Finset.range n, f i := by
            intro n f hf
            induction n with
            | zero => simp
            | succ t iht =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ]
              have hft := iht (fun i hi => hf i (Nat.lt_succ_of_lt hi))
              have hle : f (t + 1) ≤ f t := hf t (Nat.lt_succ_self t)
              zify [hle] at hft ⊢
              linarith
          have hmain := this (r + 1) Z (fun i hi => hanti i (by omega))
          have hadd : (r + 2) * Z (r + 1) = (r + 1) * Z (r + 1) + Z (r + 1) := by ring
          omega
        simpa [Finset.sum_range_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hprev
    have hmul :
        (∑ i ∈ Finset.range (m + 1), (i + 1) * eta * (Z i - Z (i + 1))) =
          eta * ∑ i ∈ Finset.range (m + 1), (i + 1) * (Z i - Z (i + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hmul, hsum]

/-- Grade bound `max (3 * d) (5 * ((w + 3) / 4))` covers `3 * d` and `w` for capped factors. -/
theorem ap_grade_bound (d w : ℕ) (hd : d ≤ 56) (hw : w ≤ 17) :
    3 * d ≤ max (3 * d) (5 * ((w + 3) / 4)) ∧
      max (3 * d) (5 * ((w + 3) / 4)) ≤ 168 := by
  omega

/-- Weighted degree-filtration inequality (1) yielding the capped quotient degree. -/
theorem ap_deficit_degree_cap (k h D L W eta b i t dg wg : ℕ)
    (hD : 0 < D)
    (hfilt : D * t + b + i * (dg + wg) ≤ L + W)
    (hb : (i - 1) * eta ≤ b)
    (hslope : h * D ≤ k * (dg + wg + eta))
    (hi : 1 ≤ i) :
    k * t + h * i ≤ (k * (L + W + eta)) / D := by
  refine Nat.le_div_iff_mul_le hD |>.mpr ?_
  have h1 : k * (D * t) + k * b + k * (i * (dg + wg)) ≤ k * (L + W) := by
    have := Nat.mul_le_mul_left k hfilt
    linarith
  have h2 : k * ((i - 1) * eta) ≤ k * b := Nat.mul_le_mul_left k hb
  have h3 : i * (h * D) ≤ i * (k * (dg + wg + eta)) := Nat.mul_le_mul_left i hslope
  have h4 : (i - 1) * eta + eta = i * eta := by
    calc (i - 1) * eta + eta = ((i - 1) + 1) * eta := by ring
      _ = i * eta := by rw [Nat.sub_add_cancel hi]
  calc (k * t + h * i) * D
      = k * (D * t) + i * (h * D) := by ring
    _ ≤ k * (D * t) + i * (k * (dg + wg + eta)) := by omega
    _ = k * (D * t) + k * (i * (dg + wg)) + k * (i * eta) := by ring
    _ = k * (D * t) + k * (i * (dg + wg)) + k * ((i - 1) * eta) + k * eta := by
        rw [← h4]; ring
    _ ≤ k * (D * t) + k * (i * (dg + wg)) + k * b + k * eta := by omega
    _ ≤ k * (L + W) + k * eta := by omega
    _ = k * (L + W + eta) := by ring

end ArkLib.Research.ProximityGap.Frontier
