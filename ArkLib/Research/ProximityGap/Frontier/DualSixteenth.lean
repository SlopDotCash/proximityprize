/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Dual Sixteenth

Exact rate-1/16 dual-comparison parameters, global width identities, and
stopped-chain cap inequalities from `docs/research/proximity-gap/dual-sixteenth.md`.

Main results:
- `ds16_params`: exact constants `n = 2^30`, `k = 2^26`, `D = k - 1`,
  `A = 204297571`, `gamma = A - D + 4`, and `D < A < n`.
- `ds16_global_width_step`: from `L_j = b * A - (alpha + j) * (B + e)`,
  `Delta = d * D - w + e`, and `B = d * D - w + gamma`, we have
  `L_j - Delta = L_{j+1} + gamma` (proved in `ℤ` to avoid underflow).
- `ds16_order_step`: exact truncated-subtraction step
  `((b - (alpha + j) * g) - g) = b - (alpha + j + 1) * g`.
- `ds16_dual_contradiction`: if `sum_i lambda_i * F_i > n * M` while each term
  satisfies `F_i <= C_i` and `sum_i lambda_i * C_i <= n * M` with `lambda_i >= 0`,
  then we reach a contradiction.
- `ds16_step_caps_antitone`: `W - (j + 1) * w <= W - j * w` for all `j, w`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact rate-1/16 dual-comparison parameters. -/
theorem ds16_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 26
    let D : ℕ := k - 1
    let A : ℕ := 204297571
    let gamma : ℕ := A - D + 4
    n = 16 * k ∧ D = 67108863 ∧ gamma = 137188712 ∧ D < A ∧ A < n := by
  norm_num

/-- Exact global width identity `L_j - Delta = L_{j+1} + gamma` over `ℤ`. -/
theorem ds16_global_width_step (b A alpha j d D w e gamma : ℤ) :
    let B : ℤ := d * D - w + gamma
    let Delta : ℤ := d * D - w + e
    let Lj : ℤ := b * A - (alpha + j) * (B + e)
    let Lj1 : ℤ := b * A - (alpha + (j + 1)) * (B + e)
    Lj - Delta = Lj1 + gamma := by
  dsimp only
  ring

/-- Exact local order step under division by `G`. -/
theorem ds16_order_step (b alpha j g : ℕ) :
    (b - (alpha + j) * g) - g = b - (alpha + j + 1) * g := by
  rw [Nat.sub_sub]
  congr 1
  ring

/-- Contradiction principle for the weighted dual comparison. -/
theorem ds16_dual_contradiction {ι : Type*} (s : Finset ι)
    (lam F C : ι → ℕ) (nM : ℕ)
    (hstrict : nM < ∑ i ∈ s, lam i * F i)
    (hfail : ∀ i ∈ s, F i ≤ C i)
    (hcap : ∑ i ∈ s, lam i * C i ≤ nM) :
    False := by
  have hsum : ∑ i ∈ s, lam i * F i ≤ ∑ i ∈ s, lam i * C i := by
    refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left (lam i) (hfail i hi)
  omega

/-- Step caps `W - j * w` are antitone in `j`. -/
theorem ds16_step_caps_antitone (W j w : ℕ) :
    W - (j + 1) * w ≤ W - j * w := by
  have hle : j * w ≤ (j + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ j)
  exact Nat.sub_le_sub_left hle W

end ArkLib.Research.ProximityGap.Frontier
