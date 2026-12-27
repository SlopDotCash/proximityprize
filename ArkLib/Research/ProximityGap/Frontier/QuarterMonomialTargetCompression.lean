/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Arbitrary target triples on large primitive monomial quotients
(`quarter-monomial-target-compression.md`)

Standalone Mathlib-only formalization of the three-frequency parity-shift exponent reconstruction,
the compressed pair-sum span bound, the non-exceptional/exceptional total score inequality at
`K = 49`, and the `2^18 <= N <= 2^30` parameter checks from
`docs/research/proximity-gap/quarter-monomial-target-compression.md`
(`scripts/probes/probe_quarter_monomial_target_compression.py`):

1. **`frequency_compression_exponents`:** given `a0 a1 a2 a3 h N L1 L2 L3 eps : ℤ` with
   `L_k ≡ h * l_k (mod N)` (for `l1 = a0 + a1 - a2 - a3`, `l2 = a0 - a1 + a2 - a3`,
   `l3 = a0 - a1 - a2 + a3`) and `L1 ≡ L2 ≡ L3 ≡ eps (mod 2)`, defines the exact integer
   exponents `b0 = (L1 + L2 + L3 - eps) / 2`, `b1 = (L1 - L2 - L3 - eps) / 2`,
   `b2 = (-L1 + L2 - L3 - eps) / 2`, `b3 = (-L1 - L2 + L3 - eps) / 2`, proving:
   - exact divisibility by `2` for all four numerators,
   - all 6 pair sums equal `±L_k - eps`,
   - all 6 differences satisfy `b_i - b_j ≡ 2 h (a_i - a_j) (mod N)`.
2. **`compressed_pair_sum_span`:** if `|L_k| < B` for `k = 1, 2, 3`, then every pair sum
   `±L_k - eps` lies in `(-B - eps, B - eps)`, so every difference of two pair sums has absolute
   value strictly below `2 * B`.
3. **`compression_score_bound`:** proves that for every `N : ℚ` with `2753 <= N` (covering all
   `2^18 <= N <= 2^30`) and `C = N / 2 + 4`,
   `C + (N - C) * 6 / 49 < 9 * N / 16`, and also verifies `2 * 49^3 < 2^18` and
   `2 * r - 3 * m <= 9 * N / 16` from `r < 9 * N / 16` and `r <= 3 * m`.

This file does NOT formalize the coset classification of constant cross ratios, the exceptional
coset count `N/2 + 4` from `quarter-monomial-cross-ratio.md`, the finite `F_257` classification of
10,400 compressed tuples, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterMonomialTargetCompression

/-! ### 1. Exact parity-shift exponent reconstruction from compressed frequencies -/

theorem frequency_compression_exponents (a0 a1 a2 a3 h N L1 L2 L3 eps : ℤ)
    (h1 : N ∣ L1 - h * (a0 + a1 - a2 - a3))
    (h2 : N ∣ L2 - h * (a0 - a1 + a2 - a3))
    (h3 : N ∣ L3 - h * (a0 - a1 - a2 + a3))
    (hp1 : 2 ∣ L1 - eps) (hp2 : 2 ∣ L2 - eps) (hp3 : 2 ∣ L3 - eps) :
    let b0 := (L1 + L2 + L3 - eps) / 2
    let b1 := (L1 - L2 - L3 - eps) / 2
    let b2 := (-L1 + L2 - L3 - eps) / 2
    let b3 := (-L1 - L2 + L3 - eps) / 2
    (2 * b0 = L1 + L2 + L3 - eps ∧
     2 * b1 = L1 - L2 - L3 - eps ∧
     2 * b2 = -L1 + L2 - L3 - eps ∧
     2 * b3 = -L1 - L2 + L3 - eps) ∧
    (b0 + b1 = L1 - eps ∧ b2 + b3 = -L1 - eps ∧
     b0 + b2 = L2 - eps ∧ b1 + b3 = -L2 - eps ∧
     b0 + b3 = L3 - eps ∧ b1 + b2 = -L3 - eps) ∧
    (N ∣ (b0 - b1) - 2 * h * (a0 - a1) ∧
     N ∣ (b0 - b2) - 2 * h * (a0 - a2) ∧
     N ∣ (b0 - b3) - 2 * h * (a0 - a3) ∧
     N ∣ (b1 - b2) - 2 * h * (a1 - a2) ∧
     N ∣ (b1 - b3) - 2 * h * (a1 - a3) ∧
     N ∣ (b2 - b3) - 2 * h * (a2 - a3)) := by
  dsimp only
  rcases hp1 with ⟨k1, hk1⟩
  rcases hp2 with ⟨k2, hk2⟩
  rcases hp3 with ⟨k3, hk3⟩
  have hb0 : 2 * ((L1 + L2 + L3 - eps) / 2) = L1 + L2 + L3 - eps := by omega
  have hb1 : 2 * ((L1 - L2 - L3 - eps) / 2) = L1 - L2 - L3 - eps := by omega
  have hb2 : 2 * ((-L1 + L2 - L3 - eps) / 2) = -L1 + L2 - L3 - eps := by omega
  have hb3 : 2 * ((-L1 - L2 + L3 - eps) / 2) = -L1 - L2 + L3 - eps := by omega
  refine ⟨⟨hb0, hb1, hb2, hb3⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  rcases h1 with ⟨m1, hm1⟩
  rcases h2 with ⟨m2, hm2⟩
  rcases h3 with ⟨m3, hm3⟩
  refine ⟨⟨m2 + m3, by linarith⟩, ⟨m1 + m3, by linarith⟩, ⟨m1 + m2, by linarith⟩,
    ⟨m1 - m2, by linarith⟩, ⟨m1 - m3, by linarith⟩, ⟨m2 - m3, by linarith⟩⟩

/-! ### 2. Compressed pair-sum span bound -/

theorem compressed_pair_sum_span (L1 L2 L3 B eps : ℤ)
    (h1 : |L1| < B) (h2 : |L2| < B) (h3 : |L3| < B) :
    let sums : List ℤ := [L1 - eps, -L1 - eps, L2 - eps, -L2 - eps, L3 - eps, -L3 - eps]
    ∀ s ∈ sums, ∀ t ∈ sums, |s - t| < 2 * B := by
  dsimp only
  have ha1 := abs_lt.mp h1
  have ha2 := abs_lt.mp h2
  have ha3 := abs_lt.mp h3
  intro s hs t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ht
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### 3. Score inequality at `K = 49` and `2^18 <= N <= 2^30` parameters -/

theorem compression_score_bound (N r m : ℚ) (hN : 2753 ≤ N)
    (hr : r < 9 * N / 16) (hrm : r ≤ 3 * m) :
    let C := N / 2 + 4
    C + (N - C) * 6 / 49 < 9 * N / 16 ∧
    2 * r - 3 * m < 9 * N / 16 ∧
    2 * (49 : ℕ) ^ 3 < 2 ^ 18 ∧
    (2753 : ℕ) ≤ 2 ^ 18 := by
  dsimp only
  refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩

end ArkLib.Research.ProximityGap.Frontier.QuarterMonomialTargetCompression
