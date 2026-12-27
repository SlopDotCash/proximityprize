/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Septic pencils on the 128-site subgroup (`mu128-septic-six-site-fibers.md`)

Standalone Mathlib-only formalization of the `K_4` eligible-triple combinatorics, candidate
support verification on `Z/128Z`, and four-word / power-quotient parameter bounds from
`docs/research/proximity-gap/mu128-septic-six-site-fibers.md`:

1. **`eligible_triple_gt_W`:** for any six edge deficits `d01, d02, d03, d12, d13, d23 : ℕ` and
   `W : ℕ` with `d01 + d02 + d03 + d12 + d13 + d23 + W ≤ 2`, define a triple `(a, b, c)` of
   edges as eligible when two edges have deficit `0` and the third has deficit `≤ 1`. Proves
   that strictly more than `W` of the four vertex triples in `K_4` are eligible.
2. **`mu128_candidate_supports_valid`:** verifies on `Z/128Z` (via `List.Nodup`) that in each
   of the three quoted directed-pair representatives from the `48,446`-orbit search, the six
   test exponents, the seven first-support exponents, and the seven second-support exponents
   are pairwise distinct, lie in `[0, 127]`, and are mutually disjoint.
3. **`mu128_septic_params`:** verifies `4 * 42 > 128 + 39`, `3 * 42 ≤ 128`,
   `38494 + 9952 = 48446`, the radius-88 allocation (`18 + 22 = 40`, `14 + 26 = 40`,
   `16 + 24 = 40`, `16 + 24 = 40`, `16 * 2 + (22 + 26 + 24 + 24) = 128`), the quoted table
   maxima `4, 4, 1 < 6`, and the length-`2^30` power-quotient shortfall: for any `D ≤ 6` and
   `C ≤ 6 * D`, `C - 3 * D < 40 - 3 * 7` (and for `D = 7, C ≤ 39`, `C - 3 * 7 < 40 - 3 * 7`).

This file does NOT formalize the order-128 cyclotomic unit-ellipsoid transfer, the `48,446`-orbit
ternary kernel enumeration in `scripts/probes/probe_mu128_septic_kernel.cpp`, or the independent
field-specialization checks in `scripts/probes/probe_mu128_septic_kernel.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Mu128SepticSixSiteFibers

/-! ### 1. `K_4` eligible-triple counting lemma -/

private def elig (a b c : ℕ) : ℕ :=
  if (a == 0 && b == 0 && c ≤ 1) || (a == 0 && c == 0 && b ≤ 1) ||
     (b == 0 && c == 0 && a ≤ 1) then 1 else 0

theorem eligible_triple_gt_W (d01 d02 d03 d12 d13 d23 W : ℕ)
    (h : d01 + d02 + d03 + d12 + d13 + d23 + W ≤ 2) :
    W < elig d01 d02 d12 + elig d01 d03 d13 + elig d02 d03 d23 + elig d12 d13 d23 := by
  simp only [elig, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> omega

/-! ### 2. Candidate triples from the `48,446`-orbit search on `Z/128Z` -/

private def tripleOk (ts s1 s2 : List ℕ) : Bool :=
  ts.length == 6 && s1.length == 7 && s2.length == 7 &&
  let all := ts ++ s1 ++ s2
  all.all (· < 128) && all.Nodup

theorem mu128_candidate_supports_valid :
    tripleOk [0, 8, 16, 40, 48, 64] [6, 20, 38, 70, 84, 96, 102]
      [4, 12, 32, 36, 68, 76, 100] = true ∧
    tripleOk [0, 2, 28, 32, 60, 66] [34, 44, 58, 92, 98, 122, 124]
      [8, 12, 40, 52, 56, 88, 116] = true ∧
    tripleOk [0, 4, 8, 56, 68, 80] [24, 28, 40, 52, 64, 92, 116]
      [20, 44, 72, 84, 96, 108, 112] = true := by
  decide

/-! ### 3. Four-word radius and length-`2^30` power-quotient parameters -/

theorem mu128_septic_params :
    128 + 39 < 4 * 42 ∧
    3 * 42 ≤ 128 ∧
    38494 + 9952 = 48446 ∧
    (18 + 22 = 40 ∧ 14 + 26 = 40 ∧ 16 + 24 = 40 ∧ 16 + 24 = 40) ∧
    16 * 2 + (22 + 26 + 24 + 24) = 128 ∧
    (4 < 6 ∧ 4 < 6 ∧ 1 < 6) ∧
    (∀ D C : ℕ, D ≤ 6 → C ≤ 6 * D → C - 3 * D < 40 - 3 * 7) ∧
    (∀ C : ℕ, C ≤ 39 → C - 3 * 7 < 40 - 3 * 7) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun D C hD hC => by omega, fun C hC => by omega⟩

end ArkLib.Research.ProximityGap.Frontier.Mu128SepticSixSiteFibers
