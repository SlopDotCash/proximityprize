/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Exact four-frequency optimum for quarter-rate three-head MCA (`quarter-sparse-pencil-scores.md`)

Standalone Mathlib-only formalization of the translation root-count bounds `B(N)` and `U(N)`,
the norm/arc bounds, and the five-frequency production-scale bound at `N = 2^30` from
`docs/research/proximity-gap/quarter-sparse-pencil-scores.md`:

1. **`trinomial_root_cap_B`:** for any `N, s : ℕ` with `1 ≤ N`, `s * (s - 1) ≤ N - 1` implies
   `s ≤ (1 + Nat.sqrt (4 * N - 3)) / 2`.
2. **`four_term_root_cap_U`:** for any `N, B, s : ℕ`, `s * (s - 1) ≤ (N - 1) * B` implies
   `s ≤ min N ((1 + Nat.sqrt (1 + 4 * (N - 1) * B)) / 2)` when `s ≤ N`.
3. **`sparse_pencil_constants`:** verifies `9 * 2^30 / 16 = 603979776`,
   `5 * 2^30 / 32 = 167772160`, `142946455 < 167772160`, `3^96 < 2^153`, `16^32 = 2^128`,
   `2 * 64 / 11 = 11`, and the `N = 64` sharpness bound `9 < 11`.
4. **`five_freq_bound_n230`:** at `N = 2^30`, proves with `B = (1 + Nat.sqrt (4 * N - 3)) / 2` and
   `U = (1 + Nat.sqrt (1 + 4 * (N - 1) * B)) / 2`:
   - `4 + 1` parity pattern: any `s ≤ N` with `s * (s - 1) ≤ (N - 1) * U` satisfies
     `s ≤ 142946455 < 5 * N / 32`;
   - `3 + 2` parity pattern: for every power-of-two `t = 2^j` with `1 ≤ j ≤ 27`, proves that
     `min ((1 + Nat.sqrt (1 + 4 * ((N - t) * U + (t - 1) * (N / 4 - 1)))) / 2)`
     `(t + (N / t - 1) * uCap t) ≤ 142946455 < 5 * N / 32`.

This file does NOT formalize the characteristic-zero circle-intersection theorem, the Hadamard
norm transfer on `mu_128` / `mu_64`, the `N = 64` four-term rank-three census, or
`scripts/probes/probe_quarter_sparse_pencils.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterSparsePencilScores

/-! ### 1. Exact integer root-count bounds `B(N)` and `U(N)` -/

theorem trinomial_root_cap_B (N s : ℕ) (hN : 1 ≤ N) (h : s * (s - 1) ≤ N - 1) :
    s ≤ (1 + Nat.sqrt (4 * N - 3)) / 2 := by
  cases s with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hsq : (2 * k + 1) ^ 2 ≤ 4 * N - 3 := by
      simp only [Nat.add_sub_cancel] at h
      have h4 : 4 * ((k + 1) * k) ≤ 4 * (N - 1) := Nat.mul_le_mul_left 4 h
      have hsq' : (2 * k + 1) ^ 2 = 4 * ((k + 1) * k) + 1 := by ring
      omega
    have hrt : 2 * k + 1 ≤ Nat.sqrt (4 * N - 3) := (Nat.le_sqrt).mpr (by simpa [pow_two] using hsq)
    omega

theorem four_term_root_cap_U (N B s : ℕ) (hsN : s ≤ N) (h : s * (s - 1) ≤ (N - 1) * B) :
    s ≤ min N ((1 + Nat.sqrt (1 + 4 * (N - 1) * B)) / 2) := by
  refine le_min hsN ?_
  cases s with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hsq : (2 * k + 1) ^ 2 ≤ 1 + 4 * (N - 1) * B := by
      simp only [Nat.add_sub_cancel] at h
      nlinarith
    have hrt : 2 * k + 1 ≤ Nat.sqrt (1 + 4 * (N - 1) * B) :=
      (Nat.le_sqrt).mpr (by simpa [pow_two] using hsq)
    omega

/-! ### 2. Sparse-pencil numerical constants and norm bounds -/

theorem sparse_pencil_constants :
    9 * 2 ^ 30 / 16 = 603979776 ∧
    5 * 2 ^ 30 / 32 = 167772160 ∧
    142946455 < 167772160 ∧
    3 ^ 96 < 2 ^ 153 ∧
    16 ^ 32 = 2 ^ 128 ∧
    2 * 64 / 11 = 11 ∧
    9 < 11 := by
  norm_num

/-! ### 3. Five-frequency production-scale bound at `N = 2^30` -/

private def bCap (N : ℕ) : ℕ := (1 + Nat.sqrt (4 * N - 3)) / 2
private def uCap (N : ℕ) : ℕ := min N ((1 + Nat.sqrt (1 + 4 * (N - 1) * bCap N)) / 2)

private theorem sqrt_le_of_lt_sq {x k : ℕ} (h : x < (k + 1) ^ 2) : Nat.sqrt x ≤ k := by
  have : Nat.sqrt x < k + 1 := Nat.sqrt_lt.mpr (by simpa [pow_two] using h)
  omega

private theorem bCap_le_of_lt {N b : ℕ} (h : 4 * N - 3 < (2 * b + 1) ^ 2) : bCap N ≤ b := by
  unfold bCap
  have hs : Nat.sqrt (4 * N - 3) ≤ 2 * b := sqrt_le_of_lt_sq h
  omega

private theorem uCap_le_of_bounds {N b u : ℕ}
    (hb : 4 * N - 3 < (2 * b + 1) ^ 2)
    (hu : 1 + 4 * (N - 1) * b < (2 * u + 1) ^ 2) : uCap N ≤ u := by
  have hb' : bCap N ≤ b := bCap_le_of_lt hb
  unfold uCap
  refine (min_le_right _ _).trans ?_
  have h1 : 1 + 4 * (N - 1) * bCap N ≤ 1 + 4 * (N - 1) * b := by
    have := Nat.mul_le_mul_left (4 * (N - 1)) hb'
    omega
  have hs : Nat.sqrt (1 + 4 * (N - 1) * bCap N) ≤ 2 * u :=
    sqrt_le_of_lt_sq (lt_of_le_of_lt h1 hu)
  omega

theorem five_freq_bound_n230 :
    let N : ℕ := 2 ^ 30
    (∀ s : ℕ, s ≤ N → s * (s - 1) ≤ (N - 1) * uCap N → s ≤ 142946455) ∧
    (∀ j ∈ Finset.Icc 1 27,
      let t := 2 ^ j
      min ((1 + Nat.sqrt (1 + 4 * ((N - t) * uCap N + (t - 1) * (N / 4 - 1)))) / 2)
          (t + (N / t - 1) * uCap t) ≤ 142946455) := by
  have hUN : uCap (2 ^ 30) ≤ 5931642 :=
    uCap_le_of_bounds (b := 32768) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · intro s hsN hs
    have h1 := four_term_root_cap_U (2 ^ 30) (uCap (2 ^ 30)) s hsN hs
    have h2 : s ≤ (1 + Nat.sqrt (1 + 4 * (2 ^ 30 - 1) * uCap (2 ^ 30))) / 2 :=
      h1.trans (min_le_right _ _)
    have h3 : 1 + 4 * (2 ^ 30 - 1) * uCap (2 ^ 30) < (2 * 142946455 + 1) ^ 2 := by
      have hm := Nat.mul_le_mul_left (4 * (2 ^ 30 - 1)) hUN
      norm_num at hm ⊢
      omega
    have hrt := sqrt_le_of_lt_sq h3
    omega
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ 27 := (Finset.mem_Icc.mp hj).2
    by_cases hsmall : j ≤ 15
    · refine (min_le_left _ _).trans ?_
      have ht_le : 2 ^ j ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) hsmall
      have harg :
          1 + 4 * ((2 ^ 30 - 2 ^ j) * uCap (2 ^ 30) + (2 ^ j - 1) * (2 ^ 30 / 4 - 1)) <
            (2 * 142946455 + 1) ^ 2 := by
        have hm1 : (2 ^ 30 - 2 ^ j) * uCap (2 ^ 30) ≤ 2 ^ 30 * 5931642 := by
          calc
            (2 ^ 30 - 2 ^ j) * uCap (2 ^ 30)
                ≤ 2 ^ 30 * uCap (2 ^ 30) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
            _ ≤ 2 ^ 30 * 5931642 := Nat.mul_le_mul_left _ hUN
        have hm2 : (2 ^ j - 1) * (2 ^ 30 / 4 - 1) ≤ 2 ^ 15 * (2 ^ 30 / 4) := by
          calc
            (2 ^ j - 1) * (2 ^ 30 / 4 - 1)
                ≤ 2 ^ j * (2 ^ 30 / 4) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
            _ ≤ 2 ^ 15 * (2 ^ 30 / 4) := Nat.mul_le_mul_right _ ht_le
        norm_num at hm1 hm2 ⊢
        omega
      have hrt := sqrt_le_of_lt_sq harg
      omega
    · refine (min_le_right _ _).trans ?_
      interval_cases j
      · have h := uCap_le_of_bounds (N := 2 ^ 16) (b := 256) (u := 4096)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega
      · have h := uCap_le_of_bounds (N := 2 ^ 17) (b := 362) (u := 6888)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega
      · have h := uCap_le_of_bounds (N := 2 ^ 18) (b := 512) (u := 11585)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega
      · have h := uCap_le_of_bounds (N := 2 ^ 19) (b := 724) (u := 19483)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega
      · have h := uCap_le_of_bounds (N := 2 ^ 20) (b := 1024) (u := 32768)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega
      · have h := uCap_le_of_bounds (N := 2 ^ 21) (b := 1448) (u := 55106)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega
      · have h := uCap_le_of_bounds (N := 2 ^ 22) (b := 2048) (u := 92682)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega
      · have h := uCap_le_of_bounds (N := 2 ^ 23) (b := 2896) (u := 155863)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega
      · have h := uCap_le_of_bounds (N := 2 ^ 24) (b := 4096) (u := 262144)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega
      · have h := uCap_le_of_bounds (N := 2 ^ 25) (b := 5793) (u := 440886)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega
      · have h := uCap_le_of_bounds (N := 2 ^ 26) (b := 8192) (u := 741455)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega
      · have h := uCap_le_of_bounds (N := 2 ^ 27) (b := 11585) (u := 1246961)
          (by norm_num) (by norm_num)
        norm_num at h ⊢; omega

end ArkLib.Research.ProximityGap.Frontier.QuarterSparsePencilScores
