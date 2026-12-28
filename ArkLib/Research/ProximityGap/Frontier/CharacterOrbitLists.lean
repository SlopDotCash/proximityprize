/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Full Rotation Orbits in Production Monomial Centers

Exact template-size, power-sum, and Hadamard inequality checks from
`character-orbit-lists.md` at `n = 2^30`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.CharacterOrbitLists

/-- Product template cardinalities: `|A| = |B| = 2049` gives
`2049^2 = 4198401` distinct eighth-root cosets and `4 * 2049^2 = 16793604`
selected points. -/
theorem template_coset_and_site_counts :
    (2049 : ℕ) ^ 2 = 4198401 ∧ 4 * (2049 : ℕ) ^ 2 = 16793604 := by
  norm_num

/-- For any primitive eighth root of unity `v` (`v^4 = -1`), the four-site
power sums vanish for `j = 2` and `j = 4`. -/
theorem eighth_root_quadruple_power_sums {R : Type*} [CommRing R] {v : R}
    (hv4 : v ^ 4 = -1) :
    1 + v ^ 2 + v ^ 4 + v ^ 6 = 0 ∧ 1 + v ^ 4 + v ^ 8 + v ^ 12 = 0 := by
  constructor
  · calc
      1 + v ^ 2 + v ^ 4 + v ^ 6 = (1 + v ^ 2) * (1 + v ^ 4) := by ring
      _ = (1 + v ^ 2) * (1 + -1) := by rw [hv4]
      _ = 0 := by ring
  · have hv8 : v ^ 8 = 1 := by
      calc
        v ^ 8 = (v ^ 4) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hv4]
        _ = 1 := by ring
    have hv12 : v ^ 12 = -1 := by
      calc
        v ^ 12 = v ^ 8 * v ^ 4 := by ring
        _ = 1 * (-1) := by rw [hv8, hv4]
        _ = -1 := by ring
    rw [hv4, hv8, hv12]
    ring

/-- The degree-bound strict inequality `2 * b * (d - K) > N * (a - 1)` is
preserved under halving `(N, K, d) -> (N / 2, K / 2, d / 2)` and `a -> a - 1`
whenever `K` and `d` are even. -/
theorem descent_preserves_bound {a b N K d : ℕ}
    (hN : Even N) (hK : Even K) (hd : Even d)
    (h : N * (a - 1) < 2 * b * (d - K)) :
    (N / 2) * (a - 1 - 1) < 2 * b * (d / 2 - K / 2) := by
  rcases hN with ⟨n2, rfl⟩
  rcases hK with ⟨k2, rfl⟩
  rcases hd with ⟨d2, rfl⟩
  have h1 : (n2 + n2) / 2 = n2 := by omega
  have h2 : (k2 + k2) / 2 = k2 := by omega
  have h3 : (d2 + d2) / 2 = d2 := by omega
  rw [h1, h2, h3]
  have hd_sub : d2 + d2 - (k2 + k2) = 2 * (d2 - k2) := by omega
  rw [hd_sub] at h
  have h' : n2 * (a - 1) < 2 * b * (d2 - k2) := by linarith
  have hle : n2 * (a - 1 - 1) ≤ n2 * (a - 1) :=
    Nat.mul_le_mul_left n2 (Nat.sub_le (a - 1) 1)
  omega

/-- Number of unused eighth-root cosets across all four rates at `n = 2^30`:
`130019327` unused cosets at `d = k + 4` when `k = 2^29`. -/
theorem unused_coset_count_check :
    let n := (2 : ℕ) ^ 30
    n / 8 - 4198401 = 130019327 := by
  norm_num

/-- At the first prime's first unresolved half-rate radius `t = 759250124`,
the residual degree interval `[759250125, 805306367]` is strictly bounded
above by `n / 2 + n / 4 = 805306368`. -/
theorem residual_degree_window :
    (759250125 : ℕ) ≤ 805306367 ∧ 805306367 < (2 : ℕ) ^ 29 + 2 ^ 28 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.CharacterOrbitLists
