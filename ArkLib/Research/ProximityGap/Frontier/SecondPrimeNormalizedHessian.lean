/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Removing the intersection at infinity from the cubic bound (`second-prime-normalized-hessian.md`)

Standalone Mathlib-only formalization of the formal-weight identity, local intersection bounds,
and exact section-space counts from
`docs/research/proximity-gap/second-prime-normalized-hessian.md`:

1. **`normalized_hessian_weight_identity`:** over `ℤ`, for `L = 3 * b - 2`, proves
   `L * W + 3 * b * W - (b * L + 2 * b) * d - (W - b * d) = (6 * b - 3) * W - (3 * b^2 - b) * d`.
2. **`local_hessian_and_jet_bounds`:**
   - for every `ℓ : ℕ` with `1 ≤ ℓ`, proves `7 * ℓ - 6 ≤ ℓ * (3 * ℓ - 2)`;
   - for every `ℓ : ℕ`, proves `ℓ - 1 ≤ Nat.choose ℓ 2`;
   - for every `μ, ℓ : ℕ` with `1 ≤ μ`, proves `μ * ℓ - Nat.choose ℓ 2 ≤ (μ - 1) * ℓ + 1`.
3. **`second_prime_normalized_hessian_counts`:** defines
   `C h v T = ∑ j ∈ Finset.range (v + 1), (h + 1 - j) * (T - j * d)` (with `ℕ` subtraction) and
   verifies at `n = 2^30`, `d = 2^26 - 1`, `t = 395205072`:
   - `C 13 3 t - 14 * n = 30247654`,
   - `3 * (n - t + 1) + 3 * 4128 + 13 < 2 * n`,
   - `C 7 5 t - 8 * n = 89756689` and `13 * 7 < 2 * n + 1 - 13`,
   - `C 300000000 5 t - 300000001 * n = 87256696953767048`,
   - `C 299999994 2 (t - 231144322) = 87256696689083760 < 87256696953767048`,
   - `(15 * 231144321 - 24 * d) = 1856552103` and `(6 * n + 1856552103) / 7 = 1185571863`,
   - with `μ = 4129`, `s = 715827875`, `A = Nat.choose (μ + 1) 2`:
     `(μ - 1) * 1185571863 + n = 4895114392288`,
     `C s 2 (μ * t) - ((s + 1 - 7) * 4895114392288 + 7 * n * A) = 15729676125399`,
     `3 * s + 2 * (7 - 3) = 2147483633 < 2 * n + 1 - 13`,
     and `n - t = 678536752`.

This file does NOT formalize the universal resultant divisibility `a ∣ R`, the reciprocal chart
congruence `T^L H(F)(1/T) ≡ ... (mod S)`, Fulton's intersection inequality, the low-degree factor
bounds, or `scripts/probes/probe_second_prime_normalized_hessian.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SecondPrimeNormalizedHessian

/-! ### 1. Formal-weight identity for `R / a` -/

theorem normalized_hessian_weight_identity (b W d : ℤ) :
    let L := 3 * b - 2
    L * W + 3 * b * W - (b * L + 2 * b) * d - (W - b * d) =
      (6 * b - 3) * W - (3 * b ^ 2 - b) * d := by
  dsimp only
  ring

/-! ### 2. Local intersection and jet-codimension inequalities -/

theorem local_hessian_and_jet_bounds :
    (∀ ℓ : ℕ, 1 ≤ ℓ → 7 * ℓ - 6 ≤ ℓ * (3 * ℓ - 2)) ∧
    (∀ ℓ : ℕ, ℓ - 1 ≤ Nat.choose ℓ 2) ∧
    (∀ μ ℓ : ℕ, 1 ≤ μ → μ * ℓ - Nat.choose ℓ 2 ≤ (μ - 1) * ℓ + 1) := by
  have hch : ∀ ℓ : ℕ, ℓ - 1 ≤ Nat.choose ℓ 2 := by
    intro ℓ
    cases ℓ with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ r =>
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by nlinarith)
  refine ⟨fun ℓ hℓ => ?_, hch, fun μ ℓ hμ => ?_⟩
  · rcases ℓ with _ | k
    · omega
    · rcases k with _ | r
      · norm_num
      · have h1 : 3 * (r + 2) - 2 = 3 * r + 4 := by omega
        have h2 : 7 * (r + 2) - 6 = 7 * r + 8 := by omega
        rw [h1, h2]
        nlinarith
  · have hc := hch ℓ
    have hmul : μ * ℓ = (μ - 1) * ℓ + ℓ := by
      have := Nat.sub_add_cancel hμ
      nlinarith
    omega

/-! ### 3. Exact section-space and jet-multiplier counts -/

private def C (d h v T : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (v + 1), (h + 1 - j) * (T - j * d)

theorem second_prime_normalized_hessian_counts :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    let t : ℕ := 395205072
    let M : ℕ := 2 * n + 1 - 13
    let μ : ℕ := 4129
    let s : ℕ := 715827875
    let A : ℕ := Nat.choose (μ + 1) 2
    let R0 : ℕ := (6 * n + 1856552103) / 7
    let Wsum : ℕ := (μ - 1) * R0 + n
    C d 13 3 t - 14 * n = 30247654 ∧
    3 * (n - t + 1) + 3 * 4128 + 13 < 2 * n ∧
    C d 7 5 t - 8 * n = 89756689 ∧
    13 * 7 < M ∧
    C d 300000000 5 t - 300000001 * n = 87256696953767048 ∧
    C d 299999994 2 (t - 231144322) = 87256696689083760 ∧
    87256696689083760 < 87256696953767048 ∧
    15 * 231144321 - 24 * d = 1856552103 ∧
    R0 = 1185571863 ∧
    Wsum = 4895114392288 ∧
    C d s 2 (μ * t) - ((s + 1 - 7) * Wsum + 7 * n * A) = 15729676125399 ∧
    3 * s + 2 * (7 - 3) = 2147483633 ∧
    2147483633 < M ∧
    n - t = 678536752 := by
  dsimp only [C]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_two_right]
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SecondPrimeNormalizedHessian
