/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Moving Cubic Bound at the Second Prime

Exact interpolation surplus, resultant degree, and dimension-comparison
checks from `second-prime-moving-cubic.md` at `n = 2^30`, `d = 2^26 - 1`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.SecondPrimeMovingCubic

/-- Interpolation surpluses at `e = 655110340`, `t = n - e = 418631484`:
`21 * t - 35 * d - 6 * n = 15` and `26 * t - 34 * d - 8 * n = 12782650`. -/
theorem interpolation_surpluses :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    let t : ℕ := n - 655110340
    21 * t - 35 * d - 6 * n = 15 ∧
      26 * t - 34 * d - 8 * n = 12782650 := by
  norm_num

/-- Resultant degree formula `H(m, b) = 2*m*b - b^2 + 2*d*(2*m*b - m - b^2)`:
at `(5, 3)` we get `21 + 32 * d = 2147483637`, eleven below `2^31`. -/
theorem resultant_degree_five_three :
    let d : ℕ := 2 ^ 26 - 1
    (2 * 5 * 3 - 3 ^ 2) + 2 * d * (2 * 5 * 3 - 5 - 3 ^ 2) = 2147483637 ∧
      2147483637 + 11 = (2 : ℕ) ^ 31 := by
  norm_num

/-- Stronger dimension bound at `e = 664797186`, `t = 408944638`:
`34 * t - 46 * d - 10 * n = 79691754`. -/
theorem stronger_interpolant_surplus :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    let t : ℕ := 408944638
    n - t = 664797186 ∧ 34 * t - 46 * d - 10 * n = 79691754 := by
  norm_num

/-- Decisive dimension gap: `35 * t - 77 * d - 8 * n = 555745287`, while
the degree-six quotient bound `2 * (t - 3 * d) + (t - 4 * d) = 555745284`
is strictly smaller by 3. -/
theorem degree_six_dimension_contradiction :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    let t : ℕ := 408944638
    35 * t - 77 * d - 8 * n = 555745287 ∧
      2 * (t - 3 * d) + (t - 4 * d) = 555745284 ∧
      555745284 + 3 = 555745287 := by
  norm_num

/-- The decisive inequality `32 * t > 8 * n + 67 * d` holds at `t = 408944638`
and fails at `t = 408944637`. -/
theorem decisive_threshold_exact :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    32 * 408944637 ≤ 8 * n + 67 * d ∧ 8 * n + 67 * d < 32 * 408944638 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SecondPrimeMovingCubic
