-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-quotients-transfer.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListQuotientsTransfer

/-!
# An Opposite Fibre for the Named Lists and a Limit on Mixed Powers

Standalone verification of the exact error-ceiling gains, budget lower bounds,
and the modular expansion identity from `list-quotients-transfer.md`.
-/

/-- First prime budget `⌊p1 / 2^128⌋ = 2^30`. -/
def p1Budget : ℕ := 365375409332725729550921208179070755120141565953 / 2 ^ 128

/-- Second prime budget `⌊p2 / 2^128⌋ = 2^31`. -/
def p2Budget : ℕ := 730750818665451459101842416358141509841924915201 / 2 ^ 128

/-- Exact budget checks for both named primes. -/
theorem lqt_named_budgets :
    p1Budget = 2 ^ 30 ∧ p2Budget = 2 ^ 31 := by
  norm_num [p1Budget, p2Budget]

/-- Exact error-ceiling gains across all four table rows. -/
theorem lqt_table_gains :
    494927873 - 494925585 = 2288 ∧
    494927873 - 494927059 = 814 ∧
    918552577 - 918552552 = 25 ∧
    918552577 - 918552569 = 8 := by
  norm_num

/-- Every exhibited list strictly exceeds the corresponding named prime budget. -/
theorem lqt_lists_exceed_budget :
    2 ^ 30 < (1074065429 : ℕ) ∧
    2 ^ 31 < (2147601682 : ℕ) ∧
    2 ^ 30 < (1073742660 : ℕ) ∧
    2 ^ 31 < (2147485673 : ℕ) := by
  norm_num

/-- Modular expansion identity: when `Y^3 = 1` and `z^j * z^{-j} = 1`,
`-Y * z^j * (Y^2 - z^{-j}) = Y - z^j`. -/
theorem lqt_mod_Y3_identity {R : Type*} [CommRing R] (Y zj zjn : R)
    (hY : Y ^ 3 = 1) (hz : zj * zjn = 1) :
    -Y * zj * (Y ^ 2 - zjn) = Y - zj := by
  calc
    -Y * zj * (Y ^ 2 - zjn) = -(Y ^ 3) * zj + Y * (zj * zjn) := by ring
    _ = -1 * zj + Y * 1 := by rw [hY, hz]
    _ = Y - zj := by ring

/-- Exact `2^30` modulus relation for both primes (`n ∣ p - 1`). -/
theorem lqt_n_divides_pm1 :
    (2 ^ 30 : ℕ) ∣ (365375409332725729550921208179070755120141565953 - 1) ∧
    (2 ^ 30 : ℕ) ∣ (730750818665451459101842416358141509841924915201 - 1) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ListQuotientsTransfer
