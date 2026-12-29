/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Order-256 Locator Counterexample Verification Constants

Formalizes the auxiliary-field cyclotomic evaluation `3^128 ≡ -1 (mod 257)`,
the ratio mismatches ruling out complex constancy for both named primes, the
inversion-symmetric center pairings in `Z / 256`, and the production pullback
degree and fiber-count checks at `m = 2^22`, `n = 2^30`.

Main results:
- `mu256_aux_prime_witness`: `3 ^ 128 % 257 = 256`, certifying that `3` is a
  root of `Φ_256(X) = X^128 + 1` modulo `257`.
- `mu256_first_prime_mismatch`: `137 % 257 ≠ 210 % 257` and the integer
  remainder constant `-3601468257152` is nonzero.
- `mu256_second_prime_mismatch`: `124 % 257 ≠ 36 % 257` and the integer
  remainder constant `-18117040` is nonzero.
- `mu256_production_pullback_degree`: at `m = 2^22`, `62 * m = 260046848 < 2^28 - 1`
  and `4 * m = 16777216`.
- `mu256_center_symmetry_pairs`: verifies the negation-paired centers
  `(2, 254)`, `(4, 252)`, and `(10, 246)` modulo `256`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- `3 ^ 128 ≡ -1 (mod 257)`, so `Φ_256(3) = 3^128 + 1 ≡ 0 (mod 257)`. -/
theorem mu256_aux_prime_witness :
    3 ^ 128 % 257 = 256 ∧ (3 ^ 128 + 1) % 257 = 0 := by
  norm_num

/-- Auxiliary-field ratio mismatch and nonzero remainder constant for the
first-prime degree-62 counterexample. -/
theorem mu256_first_prime_mismatch :
    137 % 257 ≠ 210 % 257 ∧ (-3601468257152 : ℤ) ≠ 0 := by
  norm_num

/-- Auxiliary-field ratio mismatch and nonzero remainder constant for the
second-prime degree-62 counterexample. -/
theorem mu256_second_prime_mismatch :
    124 % 257 ≠ 36 % 257 ∧ (-18117040 : ℤ) ≠ 0 := by
  norm_num

/-- Production pullback parameters at `m = 2^22` and `n = 256 * m = 2^30`:
lifted support degree `62 * m < 2^28 - 1` and four-fiber test set size `4 * m`. -/
theorem mu256_production_pullback_degree :
    let m : ℕ := 2 ^ 22
    256 * m = 2 ^ 30 ∧
    62 * m = 260046848 ∧
    62 * m < 2 ^ 28 - 1 ∧
    4 * m = 16777216 := by
  norm_num

/-- Inversion-symmetric center pairings `(a, 256 - a)` in `Z / 256` used in
both degree-62 counterexamples. -/
theorem mu256_center_symmetry_pairs :
    (2 + 254) % 256 = 0 ∧
    (4 + 252) % 256 = 0 ∧
    (10 + 246) % 256 = 0 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
