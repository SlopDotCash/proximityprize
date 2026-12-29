-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/kernel-slicing.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.KernelSlicing

/-!
# Whole-Kernel Obstruction to Slicing Discounted Jets

Standalone parameter and dimension checks from `kernel-slicing.md`
for `n = 2^30`, `D = 2^29 - 1`, `h = n / 64`, `B = D + 2h = 570,425,343`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℕ := 2 ^ 30

/-- Degree bound `D = 2^29 - 1`. -/
def degBound : ℕ := 2 ^ 29 - 1

/-- Subgroup step `h = n / 64 = 2^24`. -/
def stepH : ℕ := nLen / 64

/-- Exact value of `h` and `B = D + 2h = 570,425,343`. -/
theorem ks_params :
    stepH = 2 ^ 24 ∧ degBound + 2 * stepH = 570425343 := by
  norm_num [stepH, nLen, degBound]

/-- Exact agreement count per message in `V`: `33h + h - 1 = B`. -/
theorem ks_agreement_count :
    33 * stepH + stepH - 1 = degBound + 2 * stepH := by
  norm_num [stepH, nLen, degBound]

/-- Profile table: suitable-phase lower bound strictly exceeds explicit phase-1 bound. -/
theorem ks_phase_gap :
    (6971877779116 : ℕ) < 8280430227465 ∧
    (7058502737146 : ℕ) < 8383368126903 := by
  norm_num

/-- Profile monotonicity in highest slot `s` and multiplicity `m`. -/
theorem ks_profile_mono :
    (524200000 : ℕ) < 529000000 ∧
    (1790800000000000 : ℕ) < 1829200000000000 := by
  norm_num

/-- The space `V = H(X) * F[X^h]_{≤31}` has degree at most `(h - 1) + 31h = D`. -/
theorem ks_message_degree :
    (stepH - 1) + 31 * stepH = degBound := by
  norm_num [stepH, nLen, degBound]

end ArkLib.Research.ProximityGap.Frontier.KernelSlicing
