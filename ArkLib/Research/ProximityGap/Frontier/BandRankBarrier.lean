/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Band Rank Barrier

Exact order-three rank-barrier constants, agreement floors, and general-order
obstruction inequalities from `docs/research/proximity-gap/band-rank-barrier.md`.

Main results:
- `brb_barrier_table`: exact verification of `3125 * A^5 > 3888 * n * D^4` at
  the four reported agreement thresholds for `n = 2^30` and rates `1/2..1/16`,
  together with failure at `A - 1`.
- `brb_error_ceilings`: exact error ceilings `n - A` at all four rates.
- `brb_monotone_barrier`: if `3125 * A^5 > 3888 * n * D^4` and `A <= A'`, then
  `3125 * A'^5 > 3888 * n * D^4`.
- `brb_general_order_step`: from `L <= m * A` and `L^(s+2) > n * D^(s+1) * m^(s+2)`,
  we deduce `A^(s+2) > n * D^(s+1)`.
- `brb_degree_cutoff`: `D * v < L <= m * A` implies `D * v < m * A`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact sharpness of `3125 * A^5 > 3888 * n * D^4` across rates `1/2..1/16` at `n = 2^30`. -/
theorem brb_barrier_table :
    let n : ℕ := 2 ^ 30
    (3125 * (644245094 : ℕ) ^ 5 > 3888 * n * (n / 2 - 1) ^ 4 ∧
     3125 * (644245093 : ℕ) ^ 5 ≤ 3888 * n * (n / 2 - 1) ^ 4) ∧
    (3125 * (370021639 : ℕ) ^ 5 > 3888 * n * (n / 4 - 1) ^ 4 ∧
     3125 * (370021638 : ℕ) ^ 5 ≤ 3888 * n * (n / 4 - 1) ^ 4) ∧
    (3125 * (212521624 : ℕ) ^ 5 > 3888 * n * (n / 8 - 1) ^ 4 ∧
     3125 * (212521623 : ℕ) ^ 5 ≤ 3888 * n * (n / 8 - 1) ^ 4) ∧
    (3125 * (122061619 : ℕ) ^ 5 > 3888 * n * (n / 16 - 1) ^ 4 ∧
     3125 * (122061618 : ℕ) ^ 5 ≤ 3888 * n * (n / 16 - 1) ^ 4) := by
  norm_num

/-- Exact error ceilings `n - A` at `n = 2^30` for rates `1/2, 1/4, 1/8, 1/16`. -/
theorem brb_error_ceilings :
    let n : ℕ := 2 ^ 30
    n - 644245094 = 429496730 ∧
    n - 370021639 = 703720185 ∧
    n - 212521624 = 861220200 ∧
    n - 122061619 = 951680205 := by
  norm_num

/-- Monotonicity of the order-three barrier inequality in the agreement count `A`. -/
theorem brb_monotone_barrier (n D A A' : ℕ)
    (h : 3125 * A ^ 5 > 3888 * n * D ^ 4) (hle : A ≤ A') :
    3125 * A' ^ 5 > 3888 * n * D ^ 4 := by
  have hp : A ^ 5 ≤ A' ^ 5 := Nat.pow_le_pow_left hle 5
  have hm : 3125 * A ^ 5 ≤ 3125 * A' ^ 5 := Nat.mul_le_mul_left 3125 hp
  omega

/-- General-order obstruction (3): `L <= m * A` and `L^(s+2) > n * D^(s+1) * m^(s+2)`
imply `A^(s+2) > n * D^(s+1)` when `m > 0`. -/
theorem brb_general_order_step (s L m A n D : ℕ)
    (hm : 0 < m) (hL : L ≤ m * A)
    (hobs : n * D ^ (s + 1) * m ^ (s + 2) < L ^ (s + 2)) :
    n * D ^ (s + 1) < A ^ (s + 2) := by
  have h1 : L ^ (s + 2) ≤ (m * A) ^ (s + 2) := Nat.pow_le_pow_left hL (s + 2)
  have h2 : (m * A) ^ (s + 2) = A ^ (s + 2) * m ^ (s + 2) := by rw [mul_pow]; ring
  have h3 : n * D ^ (s + 1) * m ^ (s + 2) < A ^ (s + 2) * m ^ (s + 2) := by
    calc n * D ^ (s + 1) * m ^ (s + 2) < L ^ (s + 2) := hobs
      _ ≤ (m * A) ^ (s + 2) := h1
      _ = A ^ (s + 2) * m ^ (s + 2) := h2
  have hmpos : 0 < m ^ (s + 2) := Nat.pow_pos hm
  exact Nat.lt_of_mul_lt_mul_right h3

/-- Transitivity of the degree cutoff `D * v < L <= m * A`. -/
theorem brb_degree_cutoff (D v L m A : ℕ) (h1 : D * v < L) (h2 : L ≤ m * A) :
    D * v < m * A :=
  lt_of_lt_of_le h1 h2

end ArkLib.Research.ProximityGap.Frontier
