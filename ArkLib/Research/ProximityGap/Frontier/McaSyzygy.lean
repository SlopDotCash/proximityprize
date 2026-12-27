/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Multiplication relations and exact-budget transfer (`mca-syzygy.md`)

Standalone Mathlib-only formalization of the common-error kernel inequality, the Cauchy external
obstruction clearing identity, the polynomial remainder degree identity `(ℓ - 1) + e + d = n - 2`,
and the four BLS test-table checks from `docs/research/proximity-gap/mca-syzygy.md`:

1. **`syzygy_common_error_bound`:** for `n k e ℓ j r c : ℕ` with `k + ℓ ≤ n`,
   `e = n - (k + ℓ)`, and `(j + 1 : ℤ) * ℓ - r ≤ (n : ℤ) - k - c`, proves
   `(j : ℤ) * ℓ - r ≤ (e : ℤ) - c`.
2. **`syzygy_cauchy_external_bound`:** for `m d t n h : ℚ` with `n ≠ 0`, proves
   `((d - t ^ 2 / n) * m ^ 2 + h * m) * n = (d * n - t ^ 2) * m ^ 2 + n * h * m`.
3. **`syzygy_degree_sum_check`:** for `n k d e ℓ : ℕ` with `1 ≤ k`, `d = k - 1`,
   `1 ≤ ℓ`, `k + ℓ ≤ n`, and `e = n - (k + ℓ)`, proves `(ℓ - 1) + e + d = n - 2`.
4. **`syzygy_bls_table_checks`:** verifies at `n = 2 ^ 30` that all four reported rows
   `(1/2, 553650416, 221257129, 21)`, `(1/4, 281018368, 167491052, 23)`,
   `(1/8, 146800640, 286888644, 29)`, and `(1/16, 73400320, 121763804, 30)` satisfy
   `rate_k < t < n`, `r < t` (rates `1/2, 1/4`), `r < 2 * t` (rates `1/8, 1/16`), and
   `21 < 23 < 29 < 30`.

This file does NOT formalize the inductive recurrence for `C_j`, the dual check-vector realization
theorem, the projective-class partition argument, or `scripts/probes/probe_mca_syzygy.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaSyzygy

/-! ### 1. Kernel dimension cap implies `e - c ≥ j * ℓ - r` -/

theorem syzygy_common_error_bound (n k e ℓ j r c : ℕ)
    (hkn : k + ℓ ≤ n) (he : e = n - (k + ℓ))
    (hdim : ((j + 1 : ℕ) : ℤ) * ℓ - r ≤ (n : ℤ) - k - c) :
    (j : ℤ) * ℓ - r ≤ (e : ℤ) - c := by
  have hez : (e : ℤ) = (n : ℤ) - k - ℓ := by omega
  push_cast at hdim
  linarith

/-! ### 2. Clearing the denominator in the external-point Cauchy bound -/

theorem syzygy_cauchy_external_bound (m d t n h : ℚ) (hn : n ≠ 0) :
    ((d - t ^ 2 / n) * m ^ 2 + h * m) * n = (d * n - t ^ 2) * m ^ 2 + n * h * m := by
  field_simp [hn]

/-! ### 3. Remainder polynomial degree sum `(ℓ - 1) + e + d = n - 2` -/

theorem syzygy_degree_sum_check (n k d e ℓ : ℕ)
    (hk : 1 ≤ k) (hd : d = k - 1) (hℓ : 1 ≤ ℓ) (hkn : k + ℓ ≤ n) (he : e = n - (k + ℓ)) :
    (ℓ - 1) + e + d = n - 2 := by
  omega

/-! ### 4. Four BLS table rows at `n = 2 ^ 30` -/

theorem syzygy_bls_table_checks :
    let n : ℕ := 2 ^ 30
    (n / 2 < 553650416 ∧ 553650416 < n ∧ 221257129 < 553650416) ∧
    (n / 4 < 281018368 ∧ 281018368 < n ∧ 167491052 < 281018368) ∧
    (n / 8 < 146800640 ∧ 146800640 < n ∧ 286888644 < 2 * 146800640) ∧
    (n / 16 < 73400320 ∧ 73400320 < n ∧ 121763804 < 2 * 73400320) ∧
    21 < 23 ∧ 23 < 29 ∧ 29 < 30 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaSyzygy
