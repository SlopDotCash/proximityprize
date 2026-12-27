import Mathlib.Tactic

/-!
# McaSplitBiclique

Standalone arithmetic and algebraic checks from `mca-split-biclique.md`.
Covers:
- BLS half-rate scalar pencil parameters (`n = 2^30`, `k = n/2`, `d = k - 1`,
  `t = 553650438`) and the minimum pairwise overlap `2 * t - n = 33559052`.
- The three column-frequency variance cutoffs `z = 0.864, 0.780, 0.650`
  (with `c = 1, 2, 37`) against the bound `0.120786`.
- Shifted-power family root formula: `(b - ζ * c) / (1 - ζ)` is a root of
  `(X - b)^m - (X - c)^m` whenever `ζ^m = 1` and `ζ ≠ 1`.
- Smooth-domain auxiliary polynomial condition count, total degree
  `2197413167103`, and cap below `4191233`.
- Fixed-radius (`t2 = 597500238`) Bernoulli and unanimity probability bounds.

Note: This file does not formalize the full MCA transfer theorem, the
spanning-forest cleaning step, or the Wronskian/falling-factorial Vandermonde
independence proof.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaSplitBiclique

/-- Domain size `n = 2^30`. -/
def nBls : ℕ := 2 ^ 30

/-- Dimension `k = n / 2`. -/
def kBls : ℕ := nBls / 2

/-- Polynomial degree bound `d = k - 1`. -/
def dBls : ℕ := kBls - 1

/-- Agreement threshold `t = 553650438`. -/
def tBls : ℕ := 553650438

/-- Minimum pairwise common hits `2 * t - n = 33559052`. -/
theorem min_pairwise_overlap : 2 * tBls - nBls = 33559052 := by
  decide

/-- The agreement ratio `s = t / n` is strictly greater than `1 / 2`. -/
theorem agreement_ratio_gt_half : (1 : ℚ) / 2 < (tBls : ℚ) / nBls := by
  norm_num [tBls, nBls]

/-- Constant term of the variance cutoff at `z = 0.864`, `c = 1` exceeds `0.120786`. -/
theorem variance_cutoff_864 :
    (1 : ℚ) * ((864 : ℚ) / 1000 - (tBls : ℚ) / nBls) ^ 2 > (120786 : ℚ) / 1000000 := by
  norm_num [tBls, nBls]

/-- Linear `δ`-term at `z = 0.864`, `c = 1` is dominated by `2 * s`. -/
theorem variance_slope_864 :
    2 * (1 : ℚ) * ((864 : ℚ) / 1000) * ((864 : ℚ) / 1000 - (tBls : ℚ) / nBls)
      < 2 * ((tBls : ℚ) / nBls) := by
  norm_num [tBls, nBls]

/-- Constant term of the variance cutoff at `z = 0.780`, `c = 2` exceeds `0.120786`. -/
theorem variance_cutoff_780 :
    (2 : ℚ) * ((780 : ℚ) / 1000 - (tBls : ℚ) / nBls) ^ 2 > (120786 : ℚ) / 1000000 := by
  norm_num [tBls, nBls]

/-- Linear `δ`-term at `z = 0.780`, `c = 2` is dominated by `2 * s`. -/
theorem variance_slope_780 :
    2 * (2 : ℚ) * ((780 : ℚ) / 1000) * ((780 : ℚ) / 1000 - (tBls : ℚ) / nBls)
      < 2 * ((tBls : ℚ) / nBls) := by
  norm_num [tBls, nBls]

/-- Third variance cutoff at `z = 0.650`, `c = 37`, with `1 - δ ≥ 0.882`. -/
theorem variance_cutoff_650 :
    (37 : ℚ) * ((882 : ℚ) / 1000 * ((650 : ℚ) / 1000) - (tBls : ℚ) / nBls) ^ 2
      > (120786 : ℚ) / 1000000 := by
  norm_num [tBls, nBls]

/-- Affine root formula for the shifted-power difference `(X - b)^m - (X - c)^m`. -/
theorem shifted_power_root {K : Type*} [Field K] {m : ℕ} {b c ζ : K}
    (hζm : ζ ^ m = 1) (hζ1 : ζ ≠ 1) :
    let x := (b - ζ * c) / (1 - ζ)
    (x - b) ^ m = (x - c) ^ m := by
  intro x
  have h1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
  have hxb : x - b = ζ * (x - c) := by
    dsimp [x]
    field_simp [h1]
    ring
  rw [hxb, mul_pow, hζm, one_mul]

/-- Smooth-domain auxiliary polynomial parameters satisfy `r * (A + r - 1) < A * B0 * C`
    and `A * B0 ≤ m` with `m = 2^29`. -/
theorem shifted_power_aux_counts :
    let A := 2 ^ 19
    let B0 := 2 ^ 10
    let C := 2 ^ 11
    let r := 2 ^ 19
    let m := 2 ^ 29
    r * (A + r - 1) < A * B0 * C ∧ A * B0 ≤ m := by
  decide

/-- Smooth-domain auxiliary total degree equals `2197413167103` and gives a root cap
    below `4191233`. -/
theorem shifted_power_degree_cap :
    let A := 2 ^ 19
    let B0 := 2 ^ 10
    let C := 2 ^ 11
    let r := 2 ^ 19
    let m := 2 ^ 29
    let deg := A - 1 + nBls * (B0 - 1) + m * (C - 1)
    deg = 2197413167103 ∧ deg / r = 4191232 ∧ deg / r < 2 * tBls - nBls := by
  decide

/-- Fixed-radius Bernoulli lower bound: `(1 - 12e-9 * n / 64)^64 > 2^(-21)`. -/
theorem fixed_radius_bernoulli_lb :
    ((1 : ℚ) - (12 : ℚ) / 1000000000 * (nBls : ℚ) / 64) ^ 64 > ((1 : ℚ) / 2) ^ 21 := by
  norm_num [nBls]

/-- Fixed-radius unanimity bound: `n * (3/5)^256 < 2^(-100)`. -/
theorem fixed_radius_unanimity_ub :
    (nBls : ℚ) * ((3 : ℚ) / 5) ^ 256 < ((1 : ℚ) / 2) ^ 100 := by
  norm_num [nBls]

end ArkLib.Research.ProximityGap.Frontier.McaSplitBiclique
