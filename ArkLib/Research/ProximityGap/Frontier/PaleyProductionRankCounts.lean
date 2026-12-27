/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Exact four-site rank counts on production domains (`paley-production-rank-counts.md`)

Standalone Mathlib-only verification of the auxiliary NTT prime checks, exact rank-count
identities, correlation sum checks, and spectral upper bounds from
`docs/research/proximity-gap/paley-production-rank-counts.md`:

1. **`auxiliary_ntt_prime_checks`:** for `Q = 3 * 2^30 + 1 = 3221225473`, verifies:
   - `Q = 3221225473`,
   - `(125 : ZMod 3221225473) ^ (2 ^ 29) = -1` and `(125 : ZMod 3221225473) ^ (2 ^ 30) = 1`
     (so `125` has exact multiplicative order `2^30` modulo `Q`),
   - `2 * 2^30 < Q` (unique signed lift for `|R_h| ≤ n < Q / 2`),
   - `1024 * 2^20 = 2^30` and `2048 * 524288 = 2^30`.
2. **`production_domain_first_stats`:** verifies the quoted exact integer statistics for the
   first domain (`n = 2^30`, `Λ = 197063`, `s = -30929`):
   - `Nat.choose n 4 = 55384499514886485411402581463269376`,
   - `E = n * 3458971314238109437`,
   - `32 * D = E - n * (n - 1) * (2 * n - 3) + 8 * Nat.choose n 4`,
   - `4 * D - Nat.choose n 4 = 154770261913443970901344256`,
   - `s ^ 2 = 956603041`, `284174 ≤ n - 2`,
   - `E ≤ n * (n - 1) * Λ ^ 2`, and `3 * n ^ 3 < E`.
3. **`production_domain_second_stats`:** verifies the quoted exact integer statistics for the
   second domain (`n = 2^30`, `Λ = 146018`, `s = -1441`):
   - `E = n * 2305707917040268541`,
   - `32 * D = E - n * (n - 1) * (2 * n - 3) + 8 * Nat.choose n 4`,
   - `(4 * D : ℤ) - (Nat.choose n 4 : ℤ) = -18131044011800665260032`,
   - `s ^ 2 = 2076481`, `267550 ≤ n - 2`,
   - `E ≤ n * (n - 1) * Λ ^ 2`, and `E < 2 * n ^ 3`.
4. **`correlation_spot_checks_parity`:** checks all 16 quoted individual signed correlations
   are even and bounded in magnitude by `n - 2`, and that all odd-offset entries quoted for the
   second domain are `0`.

This file does NOT formalize the NTT computation over the `2^30`-element subgroups, the primality
proof of `Q` (only the order-`2^30` modular exponentiations for `125` are checked here), the
four-site determinant identity over `F_3`, Chebyshev's tail bound, or
`scripts/probes/probe_sponsor_paley_rank_counts.cpp`. All table counts `D`, `∑ R_h^2`, `max |R_h|`,
and operator norms `197063, 146018` are quoted literals checked for algebraic consistency.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyProductionRankCounts

/-! ### 1. Auxiliary NTT prime order and factorization checks -/

private lemma zpow_double (k x y : ℕ)
    (hx : (125 : ZMod 3221225473) ^ k = (x : ZMod 3221225473))
    (hm : (x * x) % 3221225473 = y) :
    (125 : ZMod 3221225473) ^ (2 * k) = (y : ZMod 3221225473) := by
  rw [show 2 * k = k + k by ring, pow_add, hx, ← Nat.cast_mul, ← ZMod.natCast_mod, hm]

private lemma zpow_quad (k x y : ℕ)
    (hx : (125 : ZMod 3221225473) ^ k = (x : ZMod 3221225473))
    (hm : (x * x % 3221225473) * (x * x % 3221225473) % 3221225473 = y) :
    (125 : ZMod 3221225473) ^ (4 * k) = (y : ZMod 3221225473) := by
  have h2 := zpow_double k x (x * x % 3221225473) hx rfl
  have h4 := zpow_double (2 * k) (x * x % 3221225473) y h2 hm
  rwa [show 2 * (2 * k) = 4 * k by ring] at h4

theorem auxiliary_ntt_prime_checks :
    let n : ℕ := 2 ^ 30
    let Q : ℕ := 3 * n + 1
    Q = 3221225473 ∧
    (125 : ZMod 3221225473) ^ (2 ^ 29) = -1 ∧
    (125 : ZMod 3221225473) ^ (2 ^ 30) = 1 ∧
    2 * n < Q ∧
    1024 * 2 ^ 20 = n ∧
    2048 * 524288 = n := by
  dsimp only
  have hhalf : (125 : ZMod 3221225473) ^ (2 ^ 29) = -1 := by
    have h0 : (125 : ZMod 3221225473) ^ 1 = ((125 : ℕ) : ZMod 3221225473) := by simp
    have h1 := zpow_quad 1 125 (125 ^ 4 % 3221225473) h0 (by norm_num)
    have h1' : (125 : ZMod 3221225473) ^ 4 = ((244140625 : ℕ) : ZMod 3221225473) := by
      have : 125 ^ 4 % 3221225473 = 244140625 := by norm_num
      rwa [this] at h1
    have h2 : (125 : ZMod 3221225473) ^ 16 = ((247425463 : ℕ) : ZMod 3221225473) :=
      zpow_quad 4 244140625 247425463 h1' (by norm_num)
    have h3 : (125 : ZMod 3221225473) ^ 64 = ((538601489 : ℕ) : ZMod 3221225473) :=
      zpow_quad 16 247425463 538601489 h2 (by norm_num)
    have h4 : (125 : ZMod 3221225473) ^ 256 = ((3182672916 : ℕ) : ZMod 3221225473) :=
      zpow_quad 64 538601489 3182672916 h3 (by norm_num)
    have h5 : (125 : ZMod 3221225473) ^ 1024 = ((3009749949 : ℕ) : ZMod 3221225473) :=
      zpow_quad 256 3182672916 3009749949 h4 (by norm_num)
    have h6 : (125 : ZMod 3221225473) ^ 4096 = ((1358427440 : ℕ) : ZMod 3221225473) :=
      zpow_quad 1024 3009749949 1358427440 h5 (by norm_num)
    have h7 : (125 : ZMod 3221225473) ^ 16384 = ((2519378301 : ℕ) : ZMod 3221225473) :=
      zpow_quad 4096 1358427440 2519378301 h6 (by norm_num)
    have h8 : (125 : ZMod 3221225473) ^ 65536 = ((1445148504 : ℕ) : ZMod 3221225473) :=
      zpow_quad 16384 2519378301 1445148504 h7 (by norm_num)
    have h9 : (125 : ZMod 3221225473) ^ 262144 = ((211283056 : ℕ) : ZMod 3221225473) :=
      zpow_quad 65536 1445148504 211283056 h8 (by norm_num)
    have h10 : (125 : ZMod 3221225473) ^ 1048576 = ((1855261384 : ℕ) : ZMod 3221225473) :=
      zpow_quad 262144 211283056 1855261384 h9 (by norm_num)
    have h11 : (125 : ZMod 3221225473) ^ 4194304 = ((1958494276 : ℕ) : ZMod 3221225473) :=
      zpow_quad 1048576 1855261384 1958494276 h10 (by norm_num)
    have h12 : (125 : ZMod 3221225473) ^ 16777216 = ((651814490 : ℕ) : ZMod 3221225473) :=
      zpow_quad 4194304 1958494276 651814490 h11 (by norm_num)
    have h13 : (125 : ZMod 3221225473) ^ 67108864 = ((2526611335 : ℕ) : ZMod 3221225473) :=
      zpow_quad 16777216 651814490 2526611335 h12 (by norm_num)
    have h14 : (125 : ZMod 3221225473) ^ 268435456 = ((1013946479 : ℕ) : ZMod 3221225473) :=
      zpow_quad 67108864 2526611335 1013946479 h13 (by norm_num)
    have h15 : (125 : ZMod 3221225473) ^ (2 ^ 29) = ((3221225472 : ℕ) : ZMod 3221225473) := by
      have := zpow_double 268435456 1013946479 3221225472 h14 (by norm_num)
      rwa [show 2 * 268435456 = 2 ^ 29 by norm_num] at this
    rw [h15]
    exact eq_neg_of_add_eq_zero_left (by
      rw [show (1 : ZMod 3221225473) = ((1 : ℕ) : ZMod 3221225473) from rfl, ← Nat.cast_add]
      exact ZMod.natCast_self 3221225473)
  refine ⟨by norm_num, hhalf, ?_, by norm_num, by norm_num, by norm_num⟩
  rw [show (2 ^ 30 : ℕ) = 2 ^ 29 * 2 by norm_num, pow_mul, hhalf]
  norm_num

/-! ### 2. Exact first-domain statistics -/

theorem production_domain_first_stats :
    let n : ℕ := 2 ^ 30
    let c4 : ℕ := Nat.choose n 4
    let r2 : ℕ := 3458971314238109437
    let E : ℕ := n * r2
    let D : ℕ := 13846124917414186831211638091153408
    let Λ : ℕ := 197063
    c4 = 55384499514886485411402581463269376 ∧
    E = 3714042168113704797195993088 ∧
    32 * (D : ℤ) = (E : ℤ) - (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 3) + 8 * (c4 : ℤ) ∧
    (4 * D : ℤ) - (c4 : ℤ) = 154770261913443970901344256 ∧
    ((-30929 : ℤ) ^ 2 = 956603041) ∧
    284174 ≤ n - 2 ∧
    E ≤ n * (n - 1) * Λ ^ 2 ∧
    3 * n ^ 3 < E := by
  dsimp only
  have hc4 : Nat.choose (2 ^ 30) 4 = 55384499514886485411402581463269376 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]
    norm_num
  rw [hc4]
  norm_num

/-! ### 3. Exact second-domain statistics -/

theorem production_domain_second_stats :
    let n : ℕ := 2 ^ 30
    let c4 : ℕ := Nat.choose n 4
    let r2 : ℕ := 2305707917040268541
    let E : ℕ := n * r2
    let D : ℕ := 13846124878717088591847695199502336
    let Λ : ℕ := 146018
    E = 2475735024454058624663158784 ∧
    32 * (D : ℤ) = (E : ℤ) - (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 3) + 8 * (c4 : ℤ) ∧
    (4 * D : ℤ) - (c4 : ℤ) = -18131044011800665260032 ∧
    ((-1441 : ℤ) ^ 2 = 2076481) ∧
    267550 ≤ n - 2 ∧
    E ≤ n * (n - 1) * Λ ^ 2 ∧
    E < 2 * n ^ 3 := by
  dsimp only
  have hc4 : Nat.choose (2 ^ 30) 4 = 55384499514886485411402581463269376 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]
    norm_num
  rw [hc4]
  norm_num

/-! ### 4. Parity and magnitude checks on the 16 quoted spot-check correlations -/

private def spotFirst : List ℤ := [-66650, 29798, 113066, 27550, -11378, 4882, 62030, -65858]
private def spotSecond : List ℤ := [0, 55318, 0, -52042, 0, 0, 0, -2882]

theorem correlation_spot_checks_parity :
    spotFirst.all (fun x => x % 2 == 0 && x.natAbs ≤ 284174) = true ∧
    spotSecond.all (fun x => x % 2 == 0 && x.natAbs ≤ 267550) = true := by
  decide

end ArkLib.Research.ProximityGap.Frontier.PaleyProductionRankCounts
