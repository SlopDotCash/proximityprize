/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Dyadic Gradient

Exact cyclotomic dimension, parameter, and ratio-cap inequalities from the
stretched-exponential saving at two extra agreements
(`docs/research/proximity-gap/dyadic-gradient.md`).

Main results:
- `dg_cyclotomic_degree`: for `M = 2^v >= 4` (`v >= 2`), the cyclotomic degree
  `D = M / 2 = 2^(v - 1)` satisfies `2 * D = M` and `2 <= D`.
- `dg_ratio_cap_bound`: for subspace dimensions `u, w >= 0`, the ratio cap `2 * u * w`
  is symmetric in `(u, w)` and satisfies `2 * u * w <= 2 * umax * wmax` whenever
  `u <= umax` and `w <= wmax`.
- `dg_ratio_cap_zero`: if either subspace has dimension `0`, then `2 * u * w = 0`.
- `dg_rates_valid`: every rate denominator `d in {2, 4, 8, 16}` divides `n = 2^l`
  whenever `4 <= l`.
- `dg_effective_J_bound`: `J = min n log2p` satisfies `J <= n` and `J <= log2p`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Cyclotomic degree identity `2 * 2^(v - 1) = 2^v` and `2 <= 2^(v - 1)` for `v >= 2`. -/
theorem dg_cyclotomic_degree (v : ℕ) (hv : 2 ≤ v) :
    2 * 2 ^ (v - 1) = 2 ^ v ∧ 2 ≤ 2 ^ (v - 1) := by
  constructor
  · rw [← pow_succ']
    congr 1
    omega
  · calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Symmetry and monotonicity of the rational-space ratio bound `2 * u * w`. -/
theorem dg_ratio_cap_bound (u w umax wmax : ℕ) (hu : u ≤ umax) (hw : w ≤ wmax) :
    2 * u * w = 2 * w * u ∧ 2 * u * w ≤ 2 * umax * wmax := by
  constructor
  · ring
  · have h1 : u * w ≤ umax * wmax := Nat.mul_le_mul hu hw
    linarith

/-- If either rational subspace is zero-dimensional, `2 * u * w = 0`. -/
theorem dg_ratio_cap_zero (u w : ℕ) (h : u = 0 ∨ w = 0) :
    2 * u * w = 0 := by
  rcases h with rfl | rfl <;> ring

/-- Every rate denominator `d in {2, 4, 8, 16}` divides `2^l` for all `l >= 4`. -/
theorem dg_rates_valid (l d : ℕ) (hl : 4 ≤ l) (hd : d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16) :
    d ∣ 2 ^ l := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨2 ^ (l - 1), by rw [← pow_succ']; congr 1; omega⟩
  · have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this]
    exact ⟨2 ^ (l - 2), by rw [← pow_add]; congr 1; omega⟩
  · have : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [this]
    exact ⟨2 ^ (l - 3), by rw [← pow_add]; congr 1; omega⟩
  · have : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [this]
    exact ⟨2 ^ (l - 4), by rw [← pow_add]; congr 1; omega⟩

/-- Effective parameter `J = min n log2p` is bounded above by both arguments. -/
theorem dg_effective_J_bound (n log2p : ℕ) :
    min n log2p ≤ n ∧ min n log2p ≤ log2p := by
  omega

end ArkLib.Research.ProximityGap.Frontier
