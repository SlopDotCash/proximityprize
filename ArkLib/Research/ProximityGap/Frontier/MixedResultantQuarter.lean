/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Mixed Resultant Elimination and Quarter-Rate BLS Floor

Formalizes the mixed jet-degree bound properties and the exact BLS-band
quarter-rate floor checks at `n = 2^30`, `e = 593,377,011`, and
`A = 480,364,814`.

Main results:
- `mixed_res_degree_bounds`: for `bQ ≤ nuQ` and `bR ≤ nuR`, the mixed
  resultant degree `bR * nuQ + bQ * nuR - bQ * bR` is symmetric and dominates
  both `bQ * nuR` and `bR * nuQ`.
- `mixed_res_quarter_gain`: `593377011 - 593120906 = 256105`,
  `593377011 + 480364814 = 2^30 + 1`, and `593377011 < 594841563`.
- `mixed_res_bls_budget`: exact integer comparison
  `150927865424543030515865119686180957374 <
   154095187621958656428822154526901524485`.
- `mixed_res_source_checks`: `1313168454 < 1410003893493556991`,
  `0 < 2476336895`, and `0 < 4813732409`.
- `mixed_res_profile_sums`: `202 + 162 = 364` and `360 + 54 = 414`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Symmetry and lower bounds for the mixed resultant jet degree
`bR * nuQ + bQ * nuR - bQ * bR`. -/
theorem mixed_res_degree_bounds (bQ nuQ bR nuR : ℤ)
    (hQ : bQ ≤ nuQ) (hR : bR ≤ nuR) (hbQ : 0 ≤ bQ) (hbR : 0 ≤ bR) :
    bR * nuQ + bQ * nuR - bQ * bR = bQ * nuR + bR * nuQ - bR * bQ ∧
    bQ * nuR ≤ bR * nuQ + bQ * nuR - bQ * bR ∧
    bR * nuQ ≤ bR * nuQ + bQ * nuR - bQ * bR := by
  refine ⟨by ring, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Improvement of `256,105` errors over `593,120,906`, agreement identity, and
comparison against the written quarter-rate safe bound `594,841,563`. -/
theorem mixed_res_quarter_gain :
    let n : ℕ := 2 ^ 30
    593377011 - 593120906 = 256105 ∧
    593377011 + 480364814 = n + 1 ∧
    593377011 < 594841563 := by
  norm_num

/-- Exact BLS-band integer budget comparison for `SaturatedBlsQuarter`. -/
theorem mixed_res_bls_budget :
    150927865424543030515865119686180957374 <
      154095187621958656428822154526901524485 := by
  norm_num

/-- Rank vs source dimension and surplus/predecessor-gap positivity checks. -/
theorem mixed_res_source_checks :
    1313168454 < 1410003893493556991 ∧
    0 < 2476336895 ∧
    0 < 4813732409 := by
  norm_num

/-- Parameter sums for the `(m, W, nu, c) = (202, 162, 360, 54)` profile. -/
theorem mixed_res_profile_sums :
    202 + 162 = 364 ∧ 360 + 54 = 414 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
