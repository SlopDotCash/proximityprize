/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Quarter-rate list safety through 536,870,919 errors (`quarter-list-reverse-contacts.md`)

Standalone Mathlib-only formalization of the contact-order parity and pole-order bounds, the
odd-contact pair-excess inequality, the exact `76`-monomial interpolation count, and the reverse
contact inequalities from `docs/research/proximity-gap/quarter-list-reverse-contacts.md`
(`scripts/probes/probe_quarter_list_reverse_contacts.py`):

1. **`contact_order_parity_and_pole`:** proves `(a - 1_{a odd}) / 2 <= a - 1` for every `a >= 1`
   and `k0 + 1 <= 3 k0 / 2` for every `k0 >= 2`.
2. **`odd_contact_pair_excess`:** proves `2 * (k - 1) <= k * (k - 1)` for all `k : ℕ`, i.e. the
   excess `k - 1` of `k` odd contacts at one site is bounded by the number of unordered pairs
   `k (k - 1) / 2` (each contributing `min(a_i, a_j) >= 1`).
3. **`reverse_contact_monomials`:** sums over `(k, l)` with `k + l <= 17`, `2 k + 3 l <= 35`,
   `l <= 4` at `e = 74,000,000`, `u = 1,256,596`, `c = 14 u`, verifying exact count **`76`**,
   unknowns **`5,600,124,752`**, and equations **`61 (e + c + 1) = 5,587,133,045 < 5,600,124,752`**.
4. **`reverse_contact_bounds_and_params`:** verifies `n = 2^30`, `d = n/4 - 1`, `t = 2 d - 5`,
   `E = 2,513,196`, `u = 1,256,596`, `b0 = 2,513,192`, `D0 = 534,357,718`, `O = 273,461,839`,
   `M = 1,056,336,697`, both matching overlap inequalities (`h = 736,083` and `h = 50,000,000`),
   bounds (1) and (2) uniformly for all `D >= D0`, `7 e < D0`, and `17^2 (1 + 2 u) < M - 16`.

This file does NOT formalize the spectral deficit matrix, the pencil construction, the integer
check from `2,513,197` to `2,944,380`, the double-cover curve `Y^2 = N`, the resultant, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterListReverseContacts

/-! ### 1. Contact-order parity and unramified pole-order inequalities -/

theorem contact_order_parity_and_pole (a k0 : ℕ) (ha : 1 ≤ a) (hk : 2 ≤ k0) :
    ((a : ℚ) - (if a % 2 = 1 then 1 else 0)) / 2 ≤ (a : ℚ) - 1 ∧
    (k0 : ℚ) + 1 ≤ 3 * (k0 : ℚ) / 2 := by
  constructor
  · split_ifs with hodd
    · have : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      linarith
    · have h2 : 2 ≤ a := by omega
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast h2
      linarith
  · have : (2 : ℚ) ≤ (k0 : ℚ) := by exact_mod_cast hk
    linarith

/-! ### 2. Odd-contact excess vs unordered pair count -/

theorem odd_contact_pair_excess (k : ℕ) :
    2 * (k - 1) ≤ k * (k - 1) ∧
    (k - 1 ≤ k * (k - 1) / 2) := by
  have h : 2 * (k - 1) ≤ k * (k - 1) := by
    cases k with
    | zero => norm_num
    | succ k =>
      cases k with
      | zero => norm_num
      | succ k =>
        exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨h, by omega⟩

/-! ### 3. Exact `76`-monomial count, unknowns, and equations -/

private def monoCount : ℕ :=
  (List.range 5).foldl (fun acc l =>
    acc + (List.range 18).foldl (fun a k =>
      a + if k + l ≤ 17 && 2 * k + 3 * l ≤ 35 then 1 else 0) 0) 0

private def unkCount (e u : ℕ) : ℕ :=
  let c := 14 * u
  (List.range 5).foldl (fun acc l =>
    acc + (List.range 18).foldl (fun a k =>
      a + if k + l ≤ 17 && 2 * k + 3 * l ≤ 35 then
        min e (e + c - (k + l) * u) + 1
      else 0) 0) 0

theorem reverse_contact_monomials :
    let e : ℕ := 74000000
    let u : ℕ := 1256596
    let c : ℕ := 14 * u
    let eqs : ℕ := 61 * (e + c + 1)
    monoCount = 76 ∧
    unkCount e u = 5600124752 ∧
    eqs = 5587133045 ∧
    eqs < unkCount e u := by
  refine ⟨by decide, by decide, by norm_num, by decide⟩

/-! ### 4. Reverse-contact inequalities uniformly for all `D >= D0` -/

theorem reverse_contact_bounds_and_params (D : ℕ)
    (hD : 534357718 ≤ D) :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 4 - 1
    let t : ℕ := 2 * d - 5
    let E : ℕ := 2513196
    let u : ℕ := (E - 4) / 2
    let b0 : ℕ := E - 4
    let D0 : ℕ := (n - 2 * E + 4) / 2
    let O : ℕ := d + 2 * b0
    let e : ℕ := 74000000
    let M : ℕ := 1056336697
    let J61 : ℚ := (u * 61 * 60 : ℕ)
    let J15 : ℚ := (u * 15 * 14 : ℕ)
    u = 1256596 ∧ b0 = 2513192 ∧ D0 = 534357718 ∧ O = 273461839 ∧
    d < 3 * t - n - 2 * (736083 - 1) ∧
    d < 3 * t - n - 2 * (50000000 - 1) ∧
    2 * (e : ℚ) + (35 / 2 + 8) * (D : ℚ) <
      (61 * ((D : ℚ) - 2 * u) - J61 - O) / 2 - b0 ∧
    2 * 15 * ((e : ℚ) + 17 * u) <
      (15 * ((D : ℚ) - 2 * u) - J15 - O) / 2 - 15 * b0 ∧
    7 * e < D0 ∧
    17 ^ 2 * (1 + 2 * u) = 726312777 ∧
    17 ^ 2 * (1 + 2 * u) < M - 16 := by
  have hDq : (534357718 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num⟩ <;>
    (norm_num; linarith)

end ArkLib.Research.ProximityGap.Frontier.QuarterListReverseContacts
