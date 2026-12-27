/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Exact first-prime quarter MCA threshold on the 32-site quotient
(`quarter-four-heads-32-fibers.md`)

Standalone Mathlib-only formalization of the four-head site-partition charge bounds, the
`42`-pair-root forcing inequalities, the exact thirteen-unit contradiction ruling out four
collinear quotient heads at `e = 480,946,858`, and the arbitrary-population extraction checks
from `docs/research/proximity-gap/quarter-four-heads-32-fibers.md`
(`scripts/probes/probe_quarter_four_heads_mu32.py`):

1. **`site_partition_charge_bounds`:** exhausts all four-head site partitions (`1111`, `211`,
   `22`, `31` with block-size caps `1, 2, 2, 3`, hole block counts `4, 3, 2, 2`, and unordered
   pair counts `p = 0, 1, 2, 3`), proving:
   - nonlocator `2 M + I <= 4 + p`,
   - double-double (`22`, `p = 2`) nonlocator `2 M + I <= 5 < 4 + p`,
   - locator (`M <= 4, I = 0`) `2 M + I <= 4 + p + 4`, and `<= 4 + p + 3` whenever `p >= 1`.
2. **`forty_two_pair_roots_and_thirteen_units`:** over `ℤ`, for any `s >= 1` with `n = 32 s`,
   `3 (t - 1) = 53 s - 1`, `l <= 8 s - 2 - m s`, proves:
   - `m <= 6 → 4 n + 6 m s + 4 l < 8 (t - 1) + n + 1`,
   - `m = 7, r <= 41 → 4 n + r s + 4 l < 8 (t - 1) + n + 1`,
   - `m = 7, b <= 5 → 4 n + 42 s + 3 l < 8 (t - 1) + n + 1`,
   - `m = 7, b >= 6`: `y + 3 u` upper bound `3 (y + 3 u) <= 2 s - 19` and core lower bound
     `2 s + 20 <= 3 (y + u)` yield the exact 13-unit contradiction (`u >= 0`).
3. **`mu32_four_heads_params`:** verifies at `s = 2^25`, `n = 32 s = 2^30`, `d = n / 4 - 1`,
   `e = 480,946,858`, `t = n - e`, `3 (t - 1) = 53 s - 1`,
   `3 n + 42 s - 6 - 6 (t - 1) = n - 4`, `2 (e + 1) + 1 <= n - 4`, `1 + 4 h0 < n`, and
   `32 + 4 h1 + 2047 < n`.

This file does NOT formalize the finite order-32 septic census, the quartic surface
classification, the outsider class packing theorem, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterFourHeads32Fibers

/-! ### 1. Exhaustive four-head site-partition charge bounds -/

private def maxBlock : Fin 4 → ℕ
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3

private def holeCap : Fin 4 → ℕ
  | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 2

private def pairCount : Fin 4 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3

theorem site_partition_charge_bounds (pt : Fin 4) (M I : ℕ)
    (hM : M ≤ maxBlock pt)
    (hI : (M = 0 → I ≤ holeCap pt) ∧ (1 ≤ M → M ≤ 3 → I ≤ 1) ∧ (M = 4 → I = 0)) :
    2 * M + I ≤ 4 + pairCount pt ∧
    (pt = 2 → 2 * M + I ≤ 5) ∧
    (∀ Ml : ℕ, Ml ≤ 4 → 2 * Ml ≤ 4 + pairCount pt + 4) ∧
    (1 ≤ pairCount pt → ∀ Ml : ℕ, Ml ≤ 4 → 2 * Ml ≤ 4 + pairCount pt + 3) := by
  fin_cases pt <;> dsimp [maxBlock, holeCap, pairCount] at hM hI ⊢ <;>
    rcases hI with ⟨h0, h1, _⟩
  · refine ⟨?_, by omega, by omega, by omega⟩
    by_cases hm : M = 0 <;> [have := h0 hm; have := h1 (by omega) (by omega)] <;> omega
  · refine ⟨?_, by omega, by omega, by omega⟩
    by_cases hm : M = 0 <;> [have := h0 hm; have := h1 (by omega) (by omega)] <;> omega
  · refine ⟨?_, ?_, by omega, by omega⟩ <;>
    (by_cases hm : M = 0 <;> [have := h0 hm; have := h1 (by omega) (by omega)] <;> omega)
  · refine ⟨?_, by omega, by omega, by omega⟩
    by_cases hm : M = 0 <;> [have := h0 hm; have := h1 (by omega) (by omega)] <;> omega

/-! ### 2. `42`-pair-root forcing and exact thirteen-unit contradiction -/

theorem forty_two_pair_roots_and_thirteen_units (s n t m l r b y u E : ℤ)
    (hs : 1 ≤ s) (hn : n = 32 * s) (ht : 3 * (t - 1) = 53 * s - 1)
    (hl : l ≤ 8 * s - 2 - m * s) :
    (m ≤ 6 → 4 * n + 6 * m * s + 4 * l < 8 * (t - 1) + n + 1) ∧
    (m = 7 → r ≤ 41 → 4 * n + r * s + 4 * l < 8 * (t - 1) + n + 1) ∧
    (m = 7 → b ≤ 5 → 4 * n + 42 * s + 3 * l < 8 * (t - 1) + n + 1) ∧
    (m = 7 → 6 ≤ b → 0 ≤ u →
      8 * (t - 1) + n + 1 + 3 * u + y ≤ 4 * n + 42 * s + 4 * l →
      4 * (t - 1) - u ≤ E →
      E ≤ (2 * (42 - 3 * b) + 3 * b) * s + 4 * l + y →
      False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm; nlinarith
  · intro hm hr; subst hm; nlinarith
  · intro hm hb; subst hm; nlinarith
  · intro hm hb hu hK hE1 hE2; subst hm
    have hlow_y : 3 * (y + 3 * u) ≤ 2 * s - 19 := by linarith
    have hhi_y : 2 * s + 20 ≤ 3 * (y + u) := by nlinarith
    linarith

/-! ### 3. Exact `n = 2^30` parameters on the 32-site quotient -/

theorem mu32_four_heads_params :
    let s : ℕ := 2 ^ 25
    let n : ℕ := 32 * s
    let d : ℕ := n / 4 - 1
    let e : ℕ := 480946858
    let t : ℕ := n - e
    let lMin : ℕ := (n + 1 - 2 * (e + 1) + 1) / 2
    let C : ℕ := t - e / (lMin - 1)
    let h0 : ℕ := n + 3 * d - 3 * C
    let C0 : ℕ := t - e / 2047
    let h1 : ℕ := n + 3 * d - 3 * C0
    n = 2 ^ 30 ∧
    3 * (t - 1) = 53 * s - 1 ∧
    3 * n + 42 * s - 6 - 6 * (t - 1) = n - 4 ∧
    2 * (e + 1) + 1 ≤ n - 4 ∧
    1 + 4 * h0 < n ∧
    32 + 4 * h1 + 2047 < n := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterFourHeads32Fibers
