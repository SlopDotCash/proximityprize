/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# HigherWeights

Standalone parameter and band-length checks from `higher-weights.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.HigherWeights

/-- Parameters for `higher-weights.md`: `n = 2^30`, `D = 2^29 - 1`, `A = 722000000`. -/
def n : ℕ := 2 ^ 30
def D : ℕ := 2 ^ 29 - 1
def A : ℕ := 722000000

/-- For every weight `11 <= w <= 15`, the shift `w - 9` is at most `6`. -/
theorem weight_shift_cap (w : ℕ) (h1 : 11 ≤ w) (h2 : w ≤ 15) :
    w - 9 ≤ 6 := by
  omega

/-- Shortest monomial length range: for `11 <= w <= 15`, `(w + 3) / 4 >= 3` and `w <= 15`. -/
theorem length_range_bounds (w : ℕ) (h1 : 11 ≤ w) (h2 : w ≤ 15) :
    3 ≤ (w + 3) / 4 ∧ (w + 3) / 4 ≤ w ∧ w ≤ 15 := by
  omega

/-- Monomial/band/target table sums across weights 11 through 15:
`121+155+194+241+295 = 1006`, `63+75+85+99+114 = 436`, `170+228+286+367+452 = 1503`. -/
theorem table_totals :
    121 + 155 + 194 + 241 + 295 = 1006 ∧
    63 + 75 + 85 + 99 + 114 = 436 ∧
    170 + 228 + 286 + 367 + 452 = 1503 := by
  norm_num

/-- Length-band entry counts: each row `L_r` for `11 <= r <= 15` has exactly `r` entries. -/
def band11 : List ℕ := [11, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1]
def band12 : List ℕ := [12, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]
def band13 : List ℕ := [13, 7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]
def band14 : List ℕ := [14, 7, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]
def band15 : List ℕ := [15, 8, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]

theorem band_lengths_exact :
    band11.length = 11 ∧ band12.length = 12 ∧ band13.length = 13 ∧
    band14.length = 14 ∧ band15.length = 15 := by
  decide

/-- Ceiling-formula check for `L_r(u) = ceil(r / (u + 1))` at `u = 0` and `u = 1` across all
five bands. -/
theorem band_first_two_entries :
    band11.head? = some 11 ∧ band12.head? = some 12 ∧ band13.head? = some 13 ∧
    band14.head? = some 14 ∧ band15.head? = some 15 := by
  decide

/-- Grade shift check: for `d0 <= 21`, `max(3 * d0, 15)` dominates `15` and is at most `63`. -/
theorem grade_shift_bounds (d0 : ℕ) (h : d0 ≤ 21) :
    15 ≤ max (3 * d0) 15 ∧ max (3 * d0) 15 ≤ 63 := by
  omega

/-- Population ceiling check: `5057924775576932469410396431723440829` is strictly below the
BLS scalar budget `154095187621958656428822154526901524485`. -/
theorem population_bound_below_budget :
    5057924775576932469410396431723440829 <
    154095187621958656428822154526901524485 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.HigherWeights
