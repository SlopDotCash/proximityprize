/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Tilted trace for half-rate quadratics at 722,375,000 agreements (`half-tilted-trace.md`)

Standalone Mathlib-only formalization of the core algebraic identities, tilted-weight caps,
separant-divisor exclusion (`q0 <= 5`), Hankel level ratio, and exact tilted-volume ceiling from
`docs/research/proximity-gap/half-tilted-trace.md`
(`scripts/probes/fourth_order_lists/half_tilted_trace.py`):

1. **`separant_disc_identity`:** for `H = a z^2 + b z + c`, `S = 2 a z + b`, `T = b^2 - 4 a c`
   over any `CommRing R`, `T = S^2 - 4 a H`, and for any factorization `T = Q * R_div` with
   nonnegative deficits `dQ, dR >= 0`, `dQ <= dQ + dR`.
2. **`tilted_cap_and_recurrence`:** under the tilted weight `3 j - l` (weights `0, 2, 5, 8` on
   the four base slots), verifies the exact caps `(5, 16, 27)` for `(a, b, c)` from the length
   exclusions of section 5, and proves the Taylor recurrence cap bound `(1 + 30 i, 8 i)`.
3. **`separant_q0_exclusion`:** proves `b * (b - 1) >= (2 s - 1) * b - s^2` over `ℚ` and
   verifies that for every integer `6 <= q0 <= 52` and every `E >= 0` (at `n = 2^30`, `k = 2^29`,
   `D = k - 1`, `A = 722,375,000`, `alpha = A / n`, `s = 73 q0 / 100`),
   `(2 s - 1) (q0 D + E - 3600000 - n q0 / 200) / alpha - n s^2 > (q0 - 1) (q0 D + 2 E)`.
4. **`invariant_i2_and_hankel_ratio`:** verifies the `[u^2]` exponential-product identity
   `2 I_2 = 2 B_2 - B_1^2 - B_1'` over any `CommRing R`, and the Hankel level-to-order ratio
   `Lambda_j / (m_j - h_j) = 4 min(j, 3) U + 2 (j + 31) <= 12 U + 70` for `j in {2, 3, 4}`.
5. **`half_tilted_trace_params`:** exact checks at `n = 2^30`, `k = 2^29`, `A = 722,375,000`,
   `L = k + 4`, `E = 30 + 1 / L`, `G = 8`, including `2 * d - 2 <= 52` for `d <= 27`,
   `3 * (A - D + 4 - U) >= D`, `12 * U + 30 < k` for `U <= 1,800,000`, and the exact tilted
   volume ceiling `2 L^4 * (G^3 / (2 * 5 * 8)) * (4 E - G * (1/2 + 1/5 + 1/8)) <=
   120,587,567,379,319,876,229,106,044,239,889,152,082 < R`.

This file does NOT formalize the packed residual reduction, short-coefficient partition replay,
cubic-denominator Hankel determinant vanishing/ramification test, the separant-ladder degree
bound, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.HalfTiltedTrace

/-! ### 1. Separant-discriminant identity and divisor deficit monotonicity -/

theorem separant_disc_identity {R : Type*} [CommRing R] (a b c z : R) :
    let H := a * z ^ 2 + b * z + c
    let S := 2 * a * z + b
    let T := b ^ 2 - 4 * a * c
    T = S ^ 2 - 4 * a * H ∧
    ∀ (dQ dR : ℤ), 0 ≤ dQ → 0 ≤ dR → dQ ≤ dQ + dR := by
  refine ⟨by ring, fun _ _ _ hdR => by omega⟩

/-! ### 2. Tilted base-slot caps `(5, 16, 27)` and Taylor recurrence caps -/

def tiltedWeight (j l : ℕ) : ℕ := 3 * j - l

theorem tilted_cap_and_recurrence (j l : ℕ) :
    (j ≤ 2 → (j = 2 → 1 ≤ l) → tiltedWeight j l ≤ 5) ∧
    (j ≤ 7 → (j = 7 → 5 ≤ l) → (j = 6 → 2 ≤ l) → tiltedWeight j l ≤ 16) ∧
    (j ≤ 11 → (j = 11 → 6 ≤ l) → (j = 10 → 4 ≤ l) → tiltedWeight j l ≤ 27) ∧
    (∀ (capX capG : ℕ → ℕ),
      capX 0 ≤ 1 ∧ capG 0 = 0 ∧
      (∀ i, capX (i + 1) ≤ capX i + 30 ∧ capG (i + 1) ≤ capG i + 8) →
      ∀ i, capX i ≤ 1 + 30 * i ∧ capG i ≤ 8 * i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hj hl; unfold tiltedWeight; omega
  · intro hj h7 h6; unfold tiltedWeight; omega
  · intro hj h11 h10; unfold tiltedWeight; omega
  · intro capX capG ⟨h0x, h0g, hstep⟩ i
    induction i with
    | zero => omega
    | succ i ih =>
      obtain ⟨sx, sg⟩ := hstep i
      omega

/-! ### 3. Separant-divisor degree exclusion `q0 ∈ [6..52]` -/

theorem pair_quad_lower (b s : ℚ) : (2 * s - 1) * b - s ^ 2 ≤ b * (b - 1) := by
  nlinarith [sq_nonneg (b - s)]

private def q0Ok (q0 : ℕ) : Bool :=
  let n : ℤ := 2 ^ 30
  let D : ℤ := 2 ^ 29 - 1
  let A : ℤ := 722375000
  let sn : ℤ := 73 * (q0 : ℤ)
  -- Clear denominators: multiply intercept by 10000 * A, slope by 100 * A.
  let lhs0 : ℤ := 100 * n * (2 * sn - 100) * (200 * (q0 : ℤ) * D - 720000000 - n * (q0 : ℤ)) -
    200 * A * n * sn * sn
  let rhs0 : ℤ := 2000000 * A * ((q0 : ℤ) - 1) * (q0 : ℤ) * D
  let slL : ℤ := n * (2 * sn - 100)
  let slR : ℤ := 200 * A * ((q0 : ℤ) - 1)
  decide (rhs0 < lhs0 ∧ slR < slL)

private lemma all_q0_ok : (List.range' 6 47).all q0Ok = true := by
  decide

theorem separant_q0_exclusion (q0 : ℕ) (hqlo : 6 ≤ q0) (hqhi : q0 ≤ 52)
    (E : ℚ) (hE : 0 ≤ E) :
    let n : ℚ := (2 ^ 30 : ℚ)
    let D : ℚ := (2 ^ 29 - 1 : ℚ)
    let alpha : ℚ := (722375000 : ℚ) / n
    let s : ℚ := (73 * (q0 : ℚ)) / 100
    ((q0 : ℚ) - 1) * ((q0 : ℚ) * D + 2 * E) <
      (2 * s - 1) * ((q0 : ℚ) * D + E - 3600000 - n * (q0 : ℚ) / 200) / alpha -
        n * s ^ 2 := by
  have hmem : q0 ∈ List.range' 6 47 := by
    rw [List.mem_range']; exact ⟨q0 - 6, by omega, by omega⟩
  have hok : q0Ok q0 = true := (List.all_eq_true.mp all_q0_ok) q0 hmem
  simp only [q0Ok, decide_eq_true_eq] at hok
  obtain ⟨hint, hsl⟩ := hok
  have hintQ :
      (2000000 : ℚ) * 722375000 * ((q0 : ℚ) - 1) * (q0 : ℚ) * (2 ^ 29 - 1) <
      100 * (2 ^ 30) * (2 * (73 * (q0 : ℚ)) - 100) *
          (200 * (q0 : ℚ) * (2 ^ 29 - 1) - 720000000 - (2 ^ 30) * (q0 : ℚ)) -
        200 * 722375000 * (2 ^ 30) * (73 * (q0 : ℚ)) * (73 * (q0 : ℚ)) := by
    exact_mod_cast hint
  have hslQ :
      (200 : ℚ) * 722375000 * ((q0 : ℚ) - 1) <
      (2 ^ 30) * (2 * (73 * (q0 : ℚ)) - 100) := by
    exact_mod_cast hsl
  dsimp only
  have hApos : (0 : ℚ) < 722375000 := by norm_num
  have hint_sc :
      ((q0 : ℚ) - 1) * ((q0 : ℚ) * (2 ^ 29 - 1)) <
      (2 * (73 * (q0 : ℚ) / 100) - 1) *
          ((q0 : ℚ) * (2 ^ 29 - 1) - 3600000 - (2 ^ 30) * (q0 : ℚ) / 200) /
          ((722375000 : ℚ) / (2 ^ 30)) -
        (2 ^ 30) * (73 * (q0 : ℚ) / 100) ^ 2 := by
    field_simp
    linarith
  have hsl_sc :
      2 * ((q0 : ℚ) - 1) <
      (2 * (73 * (q0 : ℚ) / 100) - 1) / ((722375000 : ℚ) / (2 ^ 30)) := by
    field_simp
    linarith
  have hE_ineq :
      2 * ((q0 : ℚ) - 1) * E ≤
      (2 * (73 * (q0 : ℚ) / 100) - 1) / ((722375000 : ℚ) / (2 ^ 30)) * E := by
    nlinarith
  have hlhs_eq :
      ((q0 : ℚ) - 1) * ((q0 : ℚ) * (2 ^ 29 - 1) + 2 * E) =
      ((q0 : ℚ) - 1) * ((q0 : ℚ) * (2 ^ 29 - 1)) + 2 * ((q0 : ℚ) - 1) * E := by ring
  have hrhs_eq :
      (2 * (73 * (q0 : ℚ) / 100) - 1) *
          ((q0 : ℚ) * (2 ^ 29 - 1) + E - 3600000 - (2 ^ 30) * (q0 : ℚ) / 200) /
          ((722375000 : ℚ) / (2 ^ 30)) -
        (2 ^ 30) * (73 * (q0 : ℚ) / 100) ^ 2 =
      ((2 * (73 * (q0 : ℚ) / 100) - 1) *
          ((q0 : ℚ) * (2 ^ 29 - 1) - 3600000 - (2 ^ 30) * (q0 : ℚ) / 200) /
          ((722375000 : ℚ) / (2 ^ 30)) -
        (2 ^ 30) * (73 * (q0 : ℚ) / 100) ^ 2) +
      (2 * (73 * (q0 : ℚ) / 100) - 1) / ((722375000 : ℚ) / (2 ^ 30)) * E := by ring
  rw [hlhs_eq, hrhs_eq]
  linarith

/-! ### 4. Second invariant `2 I_2` and Hankel level-to-order ratio -/

theorem invariant_i2_and_hankel_ratio {R : Type*} [CommRing R] (B1 dB1 B2 : R)
    (j U : ℕ) (hj : j = 2 ∨ j = 3 ∨ j = 4) (hU : 0 < U) :
    -- 2 * [u^2] ((1 + B1 u + B2 u^2) * (1 - B1 u + (B1^2 - dB1) u^2 / 2))
    2 * B2 - 2 * B1 ^ 2 + (B1 ^ 2 - dB1) = 2 * B2 - B1 ^ 2 - dB1 ∧
    (let h := min j 3 * U
     let m := 2 * h
     let lam := m * (m - 1 + j + 32)
     lam = (m - h) * (4 * min j 3 * U + 2 * (j + 31)) ∧
     4 * min j 3 * U + 2 * (j + 31) ≤ 12 * U + 70) := by
  refine ⟨by ring, ?_⟩
  rcases hj with rfl | rfl | rfl <;> dsimp only
  · refine ⟨?_, by simp; omega⟩
    have h1 : 1 ≤ 4 * U := by omega
    have h2 : 2 * U ≤ 4 * U := by omega
    have hm : min 2 3 = 2 := by omega
    rw [hm]; rw [show 2 * (2 * U) = 4 * U by ring]
    zify [h1, h2]; ring
  · refine ⟨?_, by simp⟩
    have h1 : 1 ≤ 6 * U := by omega
    have h2 : 3 * U ≤ 6 * U := by omega
    have hm : min 3 3 = 3 := by omega
    rw [hm]; rw [show 2 * (3 * U) = 6 * U by ring]
    zify [h1, h2]; ring
  · refine ⟨?_, by simp⟩
    have h1 : 1 ≤ 6 * U := by omega
    have h2 : 3 * U ≤ 6 * U := by omega
    have hm : min 4 3 = 3 := by omega
    rw [hm]; rw [show 2 * (3 * U) = 6 * U by ring]
    zify [h1, h2]; ring

/-! ### 5. Exact tilted-volume ceiling and parameter checks -/

theorem half_tilted_trace_params :
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 722375000
    let gamma : ℕ := A - D + 4
    let Umax : ℕ := 1800000
    let L : ℚ := (k + 4 : ℚ)
    let E : ℚ := 30 + 1 / L
    let G : ℚ := 8
    let vol : ℚ := (G ^ 3 / (2 * 5 * 8)) * (4 * E - G * (1 / 2 + 1 / 5 + 1 / 8))
    let tightCap : ℚ := 120587567379319876229106044239889152082
    let Rpop : ℚ := 146759943553630590310599705471681762236
    2 * 27 - 2 = 52 ∧
    Umax < A - D ∧
    D ≤ 3 * (gamma - Umax) ∧
    12 * Umax + 30 < k ∧
    2 * L ^ 4 * vol ≤ tightCap ∧
    tightCap - 1 < 2 * L ^ 4 * vol ∧
    tightCap < Rpop := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.HalfTiltedTrace
