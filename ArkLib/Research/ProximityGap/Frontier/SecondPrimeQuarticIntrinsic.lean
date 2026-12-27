/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# No irreducible quartic at the last second-prime predecessor (`second-prime-quartic-intrinsic.md`)

Standalone Mathlib-only verification of the resultant degree bound, local multiplicity sum,
polynomial-jet auxiliary surplus, and final resultant contradiction from
`docs/research/proximity-gap/second-prime-quartic-intrinsic.md`:

1. **`quartic_resultant_degree_bound`:** for `b', W, d : ℕ` with `b' ≤ 10` and `4 * d ≤ W`, proves
   over `ℤ` that `b' * W + 4 * (3 * W - 2 * d) - 4 * b' * d ≤ 22 * W - 48 * d`.
2. **`quartic_local_multiplicity_bound`:** for every `r : ℕ` with `1 ≤ r`, proves
   `7 * r - 6 ≤ r * (3 * r - 2)`.
3. **`second_prime_quartic_intrinsic_counts`:** defines
   `C d μ t E s = ∑ j ∈ Finset.range 4, (s - j + 1) * (μ * (t - E) - j * d)` and verifies at
   `n = 2^30`, `d = 2^26 - 1`, `t = 357913943`, `M = 2 * n + 1 - 34`, `H = 3443764160`,
   `R = (6 * n + H) / 7`, `μ = 64`, `s = 67108864`, `E = 524288`, `A = Nat.choose (μ + 1) 2`:
   - `t = (n - 1) / 3 + 2` and `M = 2147483615`,
   - `R = 1412316443`, `A = 2080`,
   - `C d μ t E s = 6112885878044316792`,
   - `μ * R * (s + 34 * A + 1) = 6072245281882633920 < C`,
   - `34 * (A + 1) * n / (E + 1) = 144903915`,
   - `M - 144903915 = 2002579700 > 4 * s + 3 * (34 - 4) = 268435546`.

This file does NOT formalize the `F ∣ N` line-splitting proof, the upper bound
`22 * W - 48 * d ≤ 3443764160` (so `H = 3443764160` is a quoted literal here), Fulton's
intersection-multiplicity inequality, the jet-ideal specialization lemma, or
`scripts/probes/probe_second_prime_intrinsic_quartic.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SecondPrimeQuarticIntrinsic

/-! ### 1. Resultant degree bound -/

theorem quartic_resultant_degree_bound (b' W d : ℤ) (hb : b' ≤ 10) (hW : 4 * d ≤ W) :
    b' * W + 4 * (3 * W - 2 * d) - 4 * b' * d ≤ 22 * W - 48 * d := by
  nlinarith

/-! ### 2. Local multiplicity lower bound -/

theorem quartic_local_multiplicity_bound (r : ℕ) (hr : 1 ≤ r) :
    7 * r - 6 ≤ r * (3 * r - 2) := by
  rcases r with _ | k
  · omega
  · rcases k with _ | q
    · norm_num
    · have h1 : 3 * (q + 2) - 2 = 3 * q + 4 := by omega
      have h2 : 7 * (q + 2) - 6 = 7 * q + 8 := by omega
      rw [h1, h2]
      nlinarith

/-! ### 3. Exact jet-multiplier and final resultant counts -/

private def C (d μ t E s : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 4, (s - j + 1) * (μ * (t - E) - j * d)

theorem second_prime_quartic_intrinsic_counts :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    let t : ℕ := 357913943
    let M : ℕ := 2 * n + 1 - 34
    let H : ℕ := 3443764160
    let R : ℕ := (6 * n + H) / 7
    let μ : ℕ := 64
    let s : ℕ := 67108864
    let E : ℕ := 524288
    let A : ℕ := Nat.choose (μ + 1) 2
    t = (n - 1) / 3 + 2 ∧
    M = 2147483615 ∧
    R = 1412316443 ∧
    A = 2080 ∧
    C d μ t E s = 6112885878044316792 ∧
    μ * R * (s + 34 * A + 1) = 6072245281882633920 ∧
    6072245281882633920 < 6112885878044316792 ∧
    34 * (A + 1) * n / (E + 1) = 144903915 ∧
    M - 144903915 = 2002579700 ∧
    4 * s + 3 * (34 - 4) = 268435546 ∧
    268435546 < 2002579700 := by
  dsimp only [C]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_two_right]
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SecondPrimeQuarticIntrinsic
