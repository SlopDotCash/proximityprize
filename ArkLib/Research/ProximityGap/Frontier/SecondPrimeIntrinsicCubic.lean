/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A cubic incidence bound at 396013787 agreements (`second-prime-intrinsic-cubic.md`)

Standalone Mathlib-only verification of the resultant degree bound, local intersection and jet
inequalities, and exact section-space / jet-multiplier counts from
`docs/research/proximity-gap/second-prime-intrinsic-cubic.md`:

1. **`cubic_resultant_degree_bound`:** over `ℤ`, for `W ≤ 230335609` and `d = 2^26 - 1`, proves
   `7 * W + 3 * (3 * W - 2 * d) - 21 * d = 16 * W - 27 * d` and `16 * W - 27 * d ≤ 1873430443`.
2. **`cubic_local_and_jet_bounds`:**
   - `∀ r : ℕ, 1 ≤ r → 7 * r - 6 ≤ r * (3 * r - 2)`,
   - `∀ r : ℕ, r - 1 ≤ Nat.choose r 2`,
   - `∀ μ r : ℕ, 1 ≤ μ → μ * r - Nat.choose r 2 ≤ (μ - 1) * r + 1`.
3. **`second_prime_intrinsic_cubic_counts`:** defines
   `D d h v T = ∑ j ∈ Finset.range (v + 1), (h + 1 - j) * (T - j * d)` and verifies at
   `n = 2^30`, `d = 2^26 - 1`, `t = 396013787`, `e = 677728037`, `M = 2 * n + 1 - 13`,
   `H = 1873430443`, `R = (H + 6 * n) / 7`, `μ = 3000`, `s = 715000000`, `A = Nat.choose (μ + 1) 2`:
   - `t + e = n`, `D d 13 3 t - 14 * n = 70683404`, `4128 < e + 1`, `3 * (e + 1) + 13 < 2 * n`,
   - `M = 2147483636`, `t ≥ 357913943`,
   - `D d (2^27) 5 t - (2^27 + 1) * n = 39689247649679397`,
   - `D d (2^27 - 3) 2 (t - 230335609) = 39689247776542851`,
   - `D d (2^27 - 3) 2 (t - 230335610) = 39689247373889676`,
   - `R = 1187983055`, `A = 4501500`, `D d s 2 (μ * t) = 2548204770833999217726`,
   - `(μ - 1) * R + n = 3563834923769`,
   - `(s + 1 - 13) * 3563834923769 + 13 * n * A = 2548204762563485482772`,
   - `2548204770833999217726 - 2548204762563485482772 = 8270513734954`,
   - `3 * s + 2 * (13 - 3) = 2145000020 < M`.

This file does NOT formalize the low-degree factor bounds (`184` and `4128`), the `F ∣ N` inverse
derivative splitting argument, Fulton's intersection multiplicity bound, polynomial jet-ideal
specialization, or `scripts/probes/probe_second_prime_intrinsic_cubic.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SecondPrimeIntrinsicCubic

/-! ### 1. Resultant degree bound -/

theorem cubic_resultant_degree_bound (W : ℤ) (hW : W ≤ 230335609) :
    let d : ℤ := 2 ^ 26 - 1
    7 * W + 3 * (3 * W - 2 * d) - 21 * d = 16 * W - 27 * d ∧
    16 * W - 27 * d ≤ 1873430443 := by
  dsimp only
  constructor <;> linarith

/-! ### 2. Local intersection and jet-codimension bounds -/

theorem cubic_local_and_jet_bounds :
    (∀ r : ℕ, 1 ≤ r → 7 * r - 6 ≤ r * (3 * r - 2)) ∧
    (∀ r : ℕ, r - 1 ≤ Nat.choose r 2) ∧
    (∀ μ r : ℕ, 1 ≤ μ → μ * r - Nat.choose r 2 ≤ (μ - 1) * r + 1) := by
  have hch : ∀ r : ℕ, r - 1 ≤ Nat.choose r 2 := by
    intro r
    cases r with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ m =>
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by nlinarith)
  refine ⟨fun r hr => ?_, hch, fun μ r hμ => ?_⟩
  · rcases r with _ | k
    · omega
    · rcases k with _ | m
      · norm_num
      · have h1 : 3 * (m + 2) - 2 = 3 * m + 4 := by omega
        have h2 : 7 * (m + 2) - 6 = 7 * m + 8 := by omega
        rw [h1, h2]
        nlinarith
  · have hc := hch r
    have hmul : μ * r = (μ - 1) * r + r := by
      have := Nat.sub_add_cancel hμ
      nlinarith
    omega

/-! ### 3. Exact section-space and jet-multiplier counts -/

private def D (d h v T : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (v + 1), (h + 1 - j) * (T - j * d)

theorem second_prime_intrinsic_cubic_counts :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    let t : ℕ := 396013787
    let e : ℕ := 677728037
    let M : ℕ := 2 * n + 1 - 13
    let H : ℕ := 1873430443
    let R : ℕ := (H + 6 * n) / 7
    let μ : ℕ := 3000
    let s : ℕ := 715000000
    let A : ℕ := Nat.choose (μ + 1) 2
    let Wsum : ℕ := (μ - 1) * R + n
    let C : ℕ := D d s 2 (μ * t)
    let cost : ℕ := (s + 1 - 13) * Wsum + 13 * n * A
    t + e = n ∧
    D d 13 3 t - 14 * n = 70683404 ∧
    4128 < e + 1 ∧
    3 * (e + 1) + 13 < 2 * n ∧
    357913943 ≤ t ∧
    M = 2147483636 ∧
    D d (2 ^ 27) 5 t - (2 ^ 27 + 1) * n = 39689247649679397 ∧
    D d (2 ^ 27 - 3) 2 (t - 230335609) = 39689247776542851 ∧
    D d (2 ^ 27 - 3) 2 (t - 230335610) = 39689247373889676 ∧
    R = 1187983055 ∧
    A = 4501500 ∧
    C = 2548204770833999217726 ∧
    Wsum = 3563834923769 ∧
    cost = 2548204762563485482772 ∧
    C - cost = 8270513734954 ∧
    3 * s + 2 * (13 - 3) = 2145000020 ∧
    2145000020 < M := by
  dsimp only [D]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_two_right]
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SecondPrimeIntrinsicCubic
