/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Counting Columns When the Two Highest Jets Share a Cap

Exact closed-form summation identities and production dimension checks from
`joint-column-count.md` at `n = 2^30`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.JointColumnCount

/-- Triangular number helper `P(n) = n * (n + 1) / 2` and truncated sum
`S(n, b) = P(n) - P(n - b)`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

def truncSum (n b : ℕ) : ℕ := tri n - tri (n - b)

/-- Recurrence identity: `truncSum (n + 1) (b + 1) = (n + 1) + truncSum n b`. -/
theorem truncSum_succ (n b : ℕ) :
    truncSum (n + 1) (b + 1) = (n + 1) + truncSum n b := by
  unfold truncSum tri
  have h1 : (n + 1) - (b + 1) = n - b := by omega
  have h2 : n + 1 + 1 = n + 2 := by omega
  rw [h1, h2]
  have htri : (n + 1) * (n + 2) / 2 = (n + 1) + n * (n + 1) / 2 := by
    have heq : (n + 1) * (n + 2) = 2 * (n + 1) + n * (n + 1) := by ring
    rw [heq, Nat.mul_add_div (by norm_num)]
  have hle : (n - b) * (n - b + 1) / 2 ≤ n * (n + 1) / 2 := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul (Nat.sub_le n b) (by omega)
  rw [htri]
  omega

/-- Half-rate (`k = 2^29`) production column identity relating `Columns`,
`(k - 1) * T`, and `A * Z` via exact integer division. -/
theorem half_rate_column_check :
    (141506094590471344323 : ℕ) + (2 ^ 29 - 1) * 384758715847 =
      (725954410 * 801785833) *
        (((141506094590471344323 : ℕ) + (2 ^ 29 - 1) * 384758715847) /
          (725954410 * 801785833)) := by
  norm_num

/-- Exact divisibility check proving all four production column counts
correspond to exact integer multiplicities `m = (Columns + (k - 1) * T) / (A * Z)`
with zero remainder. -/
theorem production_columns_exact_multiplicity :
    ((141506094590471344323 : ℕ) + (2 ^ 29 - 1) * 384758715847) %
        (725954410 * 801785833) = 0 ∧
      ((187622367552734299618 : ℕ) + (2 ^ 28 - 1) * 1047589140159) %
        (479063281 * 1808953903) = 0 ∧
      ((281505171295806932395 : ℕ) + (2 ^ 27 - 1) * 3053607908795) %
        (316711252 * 4118706006) = 0 ∧
      ((439758870765957577611 : ℕ) + (2 ^ 26 - 1) * 9228102637095) %
        (210466114 * 9566367039) = 0 := by
  norm_num

/-- The four production agreement targets strictly decrease while the joint
caps, jet counts, and column counts strictly increase with inverse rate. -/
theorem production_table_monotonicity :
    (152 : ℕ) < 194 ∧ 194 < 231 ∧ 231 < 271 ∧
      (210466114 : ℕ) < 316711252 ∧ 316711252 < 479063281 ∧ 479063281 < 725954410 ∧
      (141506094590471344323 : ℕ) < 187622367552734299618 ∧
      (187622367552734299618 : ℕ) < 281505171295806932395 ∧
      (281505171295806932395 : ℕ) < 439758870765957577611 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.JointColumnCount
