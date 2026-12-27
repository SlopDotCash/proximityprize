/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Contact orders at a singular point and eighth-rate list (`eighth-list-resonant-collisions.md`)

Standalone Mathlib-only formalization of the local Jacobian eigenvalue-resonance lemmas,
quadratic upper envelopes for low- and high-length collision classes, monotonicity at `μ = s`,
and exact rational parameter checks in
`docs/research/proximity-gap/eighth-list-resonant-collisions.md`:

1. **`eigen_resonance_unique_and_coprime`:** over a field `K` of characteristic `0` or `p > d^2`,
   if `m * λ = λ'` and `m' * λ' = λ` with `λ ≠ 0` and `2 ≤ m, m' ≤ d`, contradiction (so all
   tangent pairs lie on a single eigenline); moreover `m₁ * λ = λ' = m₂ * λ` forces `m₁ = m₂`.
2. **`length_two_no_tangent_pair`:** when `λ * λ' = 0` and `m * λ = λ'` with `2 ≤ m ≤ d` and
   `(m : K) ≠ 0`, both eigenvalues vanish (`λ = 0 ∧ λ' = 0`).
3. **`tangent_class_bounds_from_coeffs`:** for `r ≥ 1`, `c > 0`, `a ≥ 0`, `q ∈ [0, 1]`, if
   `a ≥ offset + slope^2 / (4 c)` and `12 a c ≥ r^2` (where `slope = r (1 - q)^(r - 1)` and
   `offset = 1 - (1 - q)^r - q * slope`), then for all `x ∈ [0, 1]`,
   `1 - (1 - x)^r ≤ a + c * x^2` and `r * x ≤ 3 * a + c * x^2`.
4. **`resonant_rank_maximized_at_s`:** for `0 ≤ s ≤ u ≤ 1`, `c > 0`, `r ≥ 1`, if
   `r * (1 - s)^(r - 1) ≤ 2 * c * s`, then `1 - (1 - u)^r - c * u^2 ≤ 1 - (1 - s)^r - c * s^2`.
5. **`eighth_resonant_collisions_params`:** exact rational checks for `n = 2^30`, `d = n/8 - 1`,
   `s = 273/800`, `t = 366,414,398`, `n - t = 707,327,426`, `d^2 < 2^157`, quintic alternatives,
   and both degree cases (`b = 5`: rank `1,071,251,124`, nullity `2,489,700`, `m = 431`;
   `b = 6`: rank `1,067,472,642`, nullity `6,268,182`, `m = 171`).

Note: Standalone algebraic and certificate checks only. They do not formalize scalarization,
the blow-up residual differential equations, the 96-subinterval adaptive/plane boards in
`probe_eighth_resonant_collisions.py`, the tame-cover good-reduction theorem, the Riccati bound
itself, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.EighthListResonantCollisions

open Finset
open scoped BigOperators

/-- Uniqueness and no-two-eigenlines resonance lemma over any field of char `0` or `p > d^2`. -/
theorem eigen_resonance_unique_and_coprime {K : Type*} [Field K] {d p : ℕ}
    (hchar : ringChar K = 0 ∨ (ringChar K = p ∧ d ^ 2 < p)) :
    (∀ (lam lam' : K) (m m' : ℕ),
      lam ≠ 0 → 2 ≤ m → m ≤ d → 2 ≤ m' → m' ≤ d →
      (m : K) * lam = lam' → (m' : K) * lam' = lam → False) ∧
    (∀ (lam lam' : K) (m1 m2 : ℕ),
      lam ≠ 0 → m1 ≤ d → m2 ≤ d →
      (m1 : K) * lam = lam' → (m2 : K) * lam = lam' → m1 = m2) := by
  have hne0 : ∀ k : ℕ, 0 < k → k ≤ d ^ 2 → (k : K) ≠ 0 := by
    intro k hk hkd hzero
    rcases hchar with h0 | ⟨hp, hdp⟩
    · have := (ringChar.spec K k).mp hzero
      rw [h0] at this; exact absurd (Nat.eq_zero_of_zero_dvd this) (by omega)
    · have hdvd := (ringChar.spec K k).mp hzero
      rw [hp] at hdvd
      have := Nat.le_of_dvd hk hdvd
      omega
  refine ⟨?_, ?_⟩
  · intro lam lam' m m' hlam hm2 hmd hm'2 hm'd h1 h2
    have hmul : ((m * m' - 1 : ℕ) : K) * lam = 0 := by
      have hge : 1 ≤ m * m' := by have := Nat.mul_le_mul hm2 hm'2; omega
      rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_one, sub_mul, one_mul,
          mul_comm (m : K) (m' : K), mul_assoc, h1, h2, sub_self]
    have hcoeff : ((m * m' - 1 : ℕ) : K) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hlam
    have hge4 : 4 ≤ m * m' := Nat.mul_le_mul hm2 hm'2
    have hle_sq : m * m' ≤ d * d := Nat.mul_le_mul hmd hm'd
    have hpos : 0 < m * m' - 1 := by omega
    have hle : m * m' - 1 ≤ d ^ 2 := by rw [sq]; omega
    exact hne0 _ hpos hle hcoeff
  · intro lam lam' m1 m2 hlam h1d h2d h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : ((m2 - m1 : ℕ) : K) * lam = 0 := by
        rw [Nat.cast_sub hlt.le, sub_mul, h2, h1, sub_self]
      have hcoeff : ((m2 - m1 : ℕ) : K) = 0 := (mul_eq_zero.mp hsub).resolve_right hlam
      have hd_le_sq : d ≤ d ^ 2 := Nat.le_self_pow (by omega) d
      exact hne0 _ (by omega) (by omega) hcoeff
    · have hsub : ((m1 - m2 : ℕ) : K) * lam = 0 := by
        rw [Nat.cast_sub hgt.le, sub_mul, h1, h2, sub_self]
      have hcoeff : ((m1 - m2 : ℕ) : K) = 0 := (mul_eq_zero.mp hsub).resolve_right hlam
      have hd_le_sq : d ≤ d ^ 2 := Nat.le_self_pow (by omega) d
      exact hne0 _ (by omega) (by omega) hcoeff

/-- When `det = lam * lam' = 0` and `m * lam = lam'` with `(m : K) ≠ 0`, both vanish. -/
theorem length_two_no_tangent_pair {K : Type*} [Field K]
    (lam lam' : K) (m : ℕ) (hm : (m : K) ≠ 0)
    (hdet : lam * lam' = 0) (hres : (m : K) * lam = lam') :
    lam = 0 ∧ lam' = 0 := by
  rw [← hres] at hdet
  rcases mul_eq_zero.mp hdet with h0 | h1
  · exact ⟨h0, by rw [← hres, h0, mul_zero]⟩
  · have h0 : lam = 0 := (mul_eq_zero.mp h1).resolve_left hm
    exact ⟨h0, by rw [← hres, h0, mul_zero]⟩

private lemma bernoulli_pow_tangent (r : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ r - a ^ r ≤ (r : ℝ) * b ^ (r - 1) * (b - a) := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hbp : 0 ≤ b ^ (r + 1) := pow_nonneg hb _
      have hap : 0 ≤ a ^ (r + 1) := pow_nonneg ha _
      have hterm : b ^ (r + 2) - a ^ (r + 2) =
          b * (b ^ (r + 1) - a ^ (r + 1)) + a ^ (r + 1) * (b - a) := by ring
      have hcmp : a ^ (r + 1) ≤ b ^ (r + 1) ∨ b ≤ a := by
        by_cases hba : a ≤ b
        · exact Or.inl (pow_le_pow_left₀ ha hba _)
        · exact Or.inr (le_of_not_ge hba)
      rw [Nat.add_sub_cancel, hterm]
      rcases hcmp with hab | hba
      · have h1 := mul_le_mul_of_nonneg_left ih hb
        have h2 : b * ((r + 1 : ℕ) * b ^ r * (b - a)) = (r + 1 : ℕ) * b ^ (r + 1) * (b - a) := by
          ring
        have h3 : (b - a) ≥ 0 ∨ a ^ (r + 1) * (b - a) ≤ b ^ (r + 1) * (b - a) := by
          by_cases hs : 0 ≤ b - a
          · exact Or.inl hs
          · exfalso
            -- impossible when a^k <= b^k and a >= 0, b >= 0 (unless b = a)
            have : b < a := by linarith
            have : b ^ (r + 1) < a ^ (r + 1) := pow_lt_pow_left₀ this hb (by omega)
            linarith
        rcases h3 with hs | hle
        · have h4 := mul_le_mul_of_nonneg_right hab hs
          push_cast at h1 h2 ⊢; linarith
        · push_cast at h1 h2 ⊢; linarith
      · have hba_le : b - a ≤ 0 := by linarith
        have h1 : b ^ (r + 1) ≤ a ^ (r + 1) := pow_le_pow_left₀ hb hba _
        -- Switch roles of a and b! Directly prove a^r - b^r >= r b^(r-1) (a - b) by induction.
        have hlow : ∀ k : ℕ, (k : ℝ) * b ^ (k - 1) * (a - b) ≤ a ^ k - b ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            cases k with
            | zero => simp
            | succ k =>
              have hstep : a ^ (k + 2) - b ^ (k + 2) =
                  b * (a ^ (k + 1) - b ^ (k + 1)) + a ^ (k + 1) * (a - b) := by ring
              rw [Nat.add_sub_cancel, hstep]
              have hbm := mul_le_mul_of_nonneg_left ihk hb
              have hpow : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb hba _
              have hm2 := mul_le_mul_of_nonneg_right hpow (show 0 ≤ a - b by linarith)
              have hrw : b * ((k + 1 : ℕ) * b ^ k * (a - b)) =
                  (k + 1 : ℕ) * b ^ (k + 1) * (a - b) := by ring
              push_cast at hbm hrw ⊢; linarith
        have h2 := hlow (r + 2)
        rw [show r + 2 - 1 = r + 1 by omega] at h2
        rw [show r + 1 + 1 = r + 2 by omega]
        linarith

/-- Quadratic upper envelopes for low- and high-length collision classes. -/
theorem tangent_class_bounds_from_coeffs {r : ℕ} {a c q x : ℝ}
    (hc : 0 < c) (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ha : (1 - (1 - q) ^ r - q * ((r : ℝ) * (1 - q) ^ (r - 1))) +
      ((r : ℝ) * (1 - q) ^ (r - 1)) ^ 2 / (4 * c) ≤ a)
    (h12 : (r : ℝ) ^ 2 ≤ 12 * a * c) :
    1 - (1 - x) ^ r ≤ a + c * x ^ 2 ∧ (r : ℝ) * x ≤ 3 * a + c * x ^ 2 := by
  set slope : ℝ := (r : ℝ) * (1 - q) ^ (r - 1)
  set offset : ℝ := 1 - (1 - q) ^ r - q * slope
  refine ⟨?_, ?_⟩
  · have htang := bernoulli_pow_tangent r (a := 1 - x) (b := 1 - q) (by linarith) (by linarith)
    have hlin : 1 - (1 - x) ^ r ≤ offset + slope * x := by
      have : (1 - q) - (1 - x) = x - q := by ring
      rw [this] at htang
      dsimp only [offset, slope]; linarith
    have hsq : 0 ≤ (2 * c * x - slope) ^ 2 := sq_nonneg _
    have hquad : offset + slope * x ≤ a + c * x ^ 2 := by
      have hmul : 4 * c * (a - offset) ≥ slope ^ 2 := by
        have hsub : slope ^ 2 / (4 * c) ≤ a - offset := by linarith
        have := (div_le_iff₀ (show 0 < 4 * c by positivity)).mp hsub
        linarith
      nlinarith
    exact hlin.trans hquad
  · have hsq : 0 ≤ (2 * c * x - (r : ℝ)) ^ 2 := sq_nonneg _
    nlinarith

/-- Monotonicity: `u ↦ 1 - (1 - u)^r - c * u^2` is maximized at `u = s` on `[s, 1]`
when `r * (1 - s)^(r - 1) ≤ 2 * c * s`. -/
theorem resonant_rank_maximized_at_s {r : ℕ} {c s u : ℝ}
    (hc : 0 < c) (_hs0 : 0 ≤ s) (hsu : s ≤ u) (hu1 : u ≤ 1)
    (hderiv : (r : ℝ) * (1 - s) ^ (r - 1) ≤ 2 * c * s) :
    1 - (1 - u) ^ r - c * u ^ 2 ≤ 1 - (1 - s) ^ r - c * s ^ 2 := by
  have htang := bernoulli_pow_tangent r (a := 1 - u) (b := 1 - s) (by linarith) (by linarith)
  have hdiff : (1 - s) - (1 - u) = u - s := by ring
  rw [hdiff] at htang
  have h1 : (r : ℝ) * (1 - s) ^ (r - 1) * (u - s) ≤ 2 * c * s * (u - s) := by nlinarith
  have h2 : 2 * c * s * (u - s) ≤ c * (u ^ 2 - s ^ 2) := by
    nlinarith [mul_nonneg hc.le (sq_nonneg (u - s))]
  linarith

/-- Exact rational parameters for `eighth-list-resonant-collisions.md` (`n = 2^30`,
`s = 273/800`). -/
theorem eighth_resonant_collisions_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 8 - 1
    let s : ℚ := 273 / 800
    let t : ℕ := 366414398
    let stock : ℕ := n / 40
    let M : ℕ := n - 1000
    let deg : ℕ := (9 * t - 1) / (d - 1)
    s * n ≤ t ∧ (t : ℚ) < s * n + 1 ∧ n - t = 707327426 ∧
    d * d < 2 ^ 157 ∧ 6 * d * M ^ 2 < 2 ^ 157 ∧
    5 + 8 * d ≤ n ∧ (n - d : ℚ) / (t - d) ≤ n ∧
    5 + 7 * d + 3 * stock + deg ≤ n ∧
    (n - d : ℚ) / (t - d) + 3 * stock + deg ≤ n ∧
    stock > (20000 * t - 1) / d + 6 * 20000 ∧
    (n : ℚ) / M + ((M - 1 : ℚ) / (M - 2)) * d < t ∧
    (let slope5 : ℚ := 4 * (1 - 147 / 1000) ^ 3
     let off5 : ℚ := 1 - (1 - 147 / 1000) ^ 4 - (147 / 1000) * slope5
     let eta5 : ℚ := (d : ℚ) / n - s ^ 2 + (1 + 395 / 1000) / M
     off5 + slope5 ^ 2 / (4 * (169 / 20)) ≤ 288 / 1000 ∧
     (4 : ℚ) ^ 2 ≤ 12 * (288 / 1000) * (169 / 20) ∧
     (4 : ℚ) * (1 - s) ^ 3 ≤ 2 * (169 / 20) * s ∧
     (n : ℚ) * (1 - (1 - s) ^ 4 + (288 / 1000) * (395 / 1000) + (169 / 20) * eta5 +
       (6 / M * (1 + 395 / 1000) + 4 * (395 / 1000) / M)) + 5 < (1071251124 + 1 : ℚ) ∧
     M - 1071251124 = 2489700 ∧
     (M - 1) / (2489700 - 1) = 431 ∧
     2 * 431 + 5 + 72 * 431 < 2489700 + 1) ∧
    (let slope6 : ℚ := 5 * (1 - 224 / 1000) ^ 4
     let off6 : ℚ := 1 - (1 - 224 / 1000) ^ 5 - (224 / 1000) * slope6
     let eta6 : ℚ := (d : ℚ) / n - s ^ 2 + (1 + 162 / 1000) / M
     off6 + slope6 ^ 2 / (4 * (81 / 20)) ≤ 516 / 1000 ∧
     (5 : ℚ) ^ 2 ≤ 12 * (516 / 1000) * (81 / 20) ∧
     (5 : ℚ) * (1 - s) ^ 4 ≤ 2 * (81 / 20) * s ∧
     (n : ℚ) * (1 - (1 - s) ^ 5 + (516 / 1000) * (162 / 1000) + (81 / 20) * eta6 +
       (10 / M * (1 + 162 / 1000) + 5 * (162 / 1000) / M)) + 6 < (1067472642 + 1 : ℚ) ∧
     M - 1067472642 = 6268182 ∧
     (M - 1) / (6268182 - 1) = 171 ∧
     2 * 171 + 5 + 72 * 171 < 6268182 + 1) := by
  norm_num

end ProximityGap.EighthListResonantCollisions
