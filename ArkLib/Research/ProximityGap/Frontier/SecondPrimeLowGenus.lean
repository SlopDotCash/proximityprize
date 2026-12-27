/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Low geometric genus at the last second-prime predecessor (`second-prime-low-genus.md`)

Standalone Mathlib-only verification of the local pole-divisor bounds, Riemann-Hurwitz arithmetic,
section-space and jet-multiplier counts, and polar gcd cutoff from
`docs/research/proximity-gap/second-prime-low-genus.md`:

1. **`pole_divisor_ramification_bound`:**
   - for `2 ≤ e`, `2 * e - 1 ≤ 3 * (e - 1)`;
   - for `aP : ℕ` and `1 ≤ e`, `aP + 2 * e ≤ aP + 2 + 3 * (e - 1)`;
   - for `W d g c : ℕ` with `1 ≤ c` and `3 * d ≤ W`,
     `2 * g + 6 - 2 * c ≤ 2 * g + 4` and
     `W + 2 * (W - 3 * d) + 3 * (2 * g + 4) = 3 * W - 6 * d + 6 * g + 12`.
2. **`second_prime_low_genus_counts`:** defines
   `D d h v T = ∑ j ∈ Finset.range (v + 1), (h + 1 - j) * (T - j * d)` and verifies at
   `n = 2^30`, `d = 2^26 - 1`, `t = 357913943`, `M = 2 * n + 1 - (n - t + 1) - 34`,
   `Wmax = 290805098`, `Rmax = 1073564022`, `μ = 2048`, `s = 470000000`, `A = Nat.choose (μ + 1) 2`:
   - `M = n + t - 34`, `M = 1431655733`, and `34 * 2^25 < M`,
   - `D d (2^25) 5 t - (2^25 + 1) * n = 2251799041933257`,
   - `D d (2^25 - 3) 0 (t - Wmax) = 2251799041933350`,
   - `D d (2^25 - 3) 0 (t - (Wmax + 1)) = 2251799008378920`,
   - `3 * Wmax - 6 * d + 12 = 469762128` and `469762128 + 6 * 100633649 = Rmax`,
   - `D d s 2 (μ * t) = 1033446311425544217726`,
   - `(s + 1 - 34) * μ * Rmax + 34 * n * A = 1033446311037629779968`,
   - surplus `= 387914437758 > 0`,
   - `3 * s + 2 * (34 - 3) = 1410000062 < M`.
3. **`polar_gcd_cutoff_bound`:** for every `W : ℕ` with `3 * d ≤ W ≤ 290805098` (`n = 2^30`,
   `d = 2^26 - 1`), setting `J = W - d` and
   `G = (2 * n + 47 * W - 78 * d - 5 * 1073564022 + 7) / 8`,
   proves `19462226 ≤ 3 * J - G` (and equality at `W = 290805098`).

This file does NOT formalize the tame Puiseux parameter calculations, the Riemann-Hurwitz
theorem, polynomial jet-ideal specialization, the persistent-singularities inequality
`5 * R ≤ 2 * n + 47 * W - 78 * d - 8 * g_pol`, or `scripts/probes/probe_second_prime_low_genus.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SecondPrimeLowGenus

/-! ### 1. Pole-divisor and Riemann-Hurwitz bounds -/

theorem pole_divisor_ramification_bound :
    (∀ e : ℕ, 2 ≤ e → 2 * e - 1 ≤ 3 * (e - 1)) ∧
    (∀ aP e : ℕ, 1 ≤ e → aP + 2 * e ≤ aP + 2 + 3 * (e - 1)) ∧
    (∀ W d g c : ℕ, 1 ≤ c → 3 * d ≤ W →
      2 * g + 6 - 2 * c ≤ 2 * g + 4 ∧
      W + 2 * (W - 3 * d) + 3 * (2 * g + 4) = 3 * W - 6 * d + 6 * g + 12) := by
  refine ⟨fun e he => by omega, fun aP e he => by omega, fun W d g c hc hWd => by omega⟩

/-! ### 2. Exact terminal section-space and jet-multiplier counts -/

private def D (d h v T : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (v + 1), (h + 1 - j) * (T - j * d)

theorem second_prime_low_genus_counts :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    let t : ℕ := 357913943
    let M : ℕ := 2 * n + 1 - (n - t + 1) - 34
    let Wmax : ℕ := 290805098
    let Rmax : ℕ := 1073564022
    let μ : ℕ := 2048
    let s : ℕ := 470000000
    let A : ℕ := Nat.choose (μ + 1) 2
    let C : ℕ := D d s 2 (μ * t)
    let cost : ℕ := (s + 1 - 34) * μ * Rmax + 34 * n * A
    M = n + t - 34 ∧
    M = 1431655733 ∧
    34 * 2 ^ 25 < M ∧
    D d (2 ^ 25) 5 t - (2 ^ 25 + 1) * n = 2251799041933257 ∧
    D d (2 ^ 25 - 3) 0 (t - Wmax) = 2251799041933350 ∧
    D d (2 ^ 25 - 3) 0 (t - (Wmax + 1)) = 2251799008378920 ∧
    3 * Wmax - 6 * d + 12 = 469762128 ∧
    469762128 + 6 * 100633649 = Rmax ∧
    C = 1033446311425544217726 ∧
    cost = 1033446311037629779968 ∧
    C - cost = 387914437758 ∧
    3 * s + 2 * (34 - 3) = 1410000062 ∧
    1410000062 < M := by
  dsimp only [D]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_two_right]
  norm_num

/-! ### 3. Polar gcd cutoff minimized at `W = 290805098` -/

theorem polar_gcd_cutoff_bound (W : ℕ)
    (hlo : 3 * (2 ^ 26 - 1) ≤ W) (hhi : W ≤ 290805098) :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    let J : ℕ := W - d
    let G : ℕ := (2 * n + 47 * W - 78 * d - 5 * 1073564022 + 7) / 8
    19462226 ≤ 3 * J - G ∧
    (W = 290805098 → 3 * J - G = 19462226) := by
  dsimp only
  constructor
  · omega
  · intro hW
    subst hW
    norm_num

end ArkLib.Research.ProximityGap.Frontier.SecondPrimeLowGenus
