/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Exact O(1) quasipolynomials for order-three Taylor-Hilbert partition counts

Defines the literal recursive partition counts `F` (`(1,2,3)`), `H` (`(1,1,2)`),
`G` (`(3,4,8)`), and prefix sum `P(n) = ∑_{k<n} F(k)`, together with their exact
O(1) pure-`ℕ` quasipolynomials and Faulhaber stride sums (`strideSum`).
-/
set_option autoImplicit false
namespace ProximityGap.TiltedHilbertQuasi
open Finset

/-- Faulhaber sums `∑_{k<m} k^d` for `d = 1, 2, 3` in pure `ℕ`. -/
def sumPow1 (m : ℕ) : ℕ := m * (m - 1) / 2
def sumPow2 (m : ℕ) : ℕ := m * (m - 1) * (2 * m - 1) / 6
def sumPow3 (m : ℕ) : ℕ := let t := m * (m - 1) / 2; t * t

theorem sumPow1_eq (m : ℕ) : sumPow1 m = ∑ k ∈ range m, k := by
  induction m with
  | zero => simp [sumPow1]
  | succ m ih =>
    rw [sum_range_succ, ← ih]; unfold sumPow1
    have h : (m + 1) * m = m * (m - 1) + 2 * m := by
      cases m with | zero => simp | succ k => simp; ring
    simp only [Nat.add_sub_cancel]; omega

theorem sumPow2_eq (m : ℕ) : 6 * sumPow2 m = 6 * ∑ k ∈ range m, k ^ 2 := by
  have h6 : ∀ n : ℕ, 6 * (n * (n - 1) * (2 * n - 1) / 6) = n * (n - 1) * (2 * n - 1) := by
    intro n
    have hd : 6 ∣ n * (n - 1) * (2 * n - 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have he : (n + 1) * n * (2 * n + 1) = n * (n - 1) * (2 * n - 1) + 6 * n ^ 2 := by
          cases n with
          | zero => simp
          | succ k =>
            have hs : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
            simp only [Nat.add_sub_cancel, hs]
            ring
        have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        simp only [Nat.add_sub_cancel, hsub, he]
        exact Nat.dvd_add ih (dvd_mul_right 6 _)
    exact Nat.mul_div_cancel' hd
  rw [sumPow2, h6]
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [sum_range_succ, Nat.mul_add]
    rw [show 2 * m + 2 * 1 - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel]
    have h1 : (m + 1) * m * (2 * m + 1) = m * (m - 1) * (2 * m - 1) + 6 * m ^ 2 := by
      cases m with
      | zero => simp
      | succ k =>
        have hs : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        simp only [Nat.add_sub_cancel, hs]
        ring
    linarith [ih, h1]

theorem sumPow3_eq (m : ℕ) : sumPow3 m = ∑ k ∈ range m, k ^ 3 := by
  have h2 : ∀ n : ℕ, 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    intro n
    apply Nat.mul_div_cancel'
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, Nat.mul_comm]
      exact (Nat.even_mul_succ_self k).two_dvd
  induction m with
  | zero => simp [sumPow3]
  | succ m ih =>
    rw [sum_range_succ, ← ih]; unfold sumPow3
    have he : 4 * (((m + 1) * m / 2) * ((m + 1) * m / 2)) =
        4 * ((m * (m - 1) / 2) * (m * (m - 1) / 2) + m ^ 3) := by
      have a := h2 (m + 1); simp only [Nat.add_sub_cancel] at a
      have b := h2 m
      have hsq : ∀ x : ℕ, 4 * (x * x) = (2 * x) * (2 * x) := fun x => by ring
      rw [Nat.mul_add, hsq, hsq, a, b]
      cases m with | zero => simp | succ k => simp; ring
    simp only [Nat.add_sub_cancel]; omega

/-- Evaluate a nonnegative degree-3 polynomial `c₀ + c₁ x + c₂ x² + c₃ x³`. -/
def poly3 (c0 c1 c2 c3 q : ℕ) : ℕ := c0 + q * (c1 + q * (c2 + q * c3))

/-- Evaluate `∑_{k < cnt} poly3(a + dq * k)` in pure `ℕ`. -/
def sumPoly3 (c0 c1 c2 c3 a dq cnt : ℕ) : ℕ :=
  let s1 := sumPow1 cnt
  let s2 := sumPow2 cnt
  let s3 := sumPow3 cnt
  c0 * cnt
    + c1 * (a * cnt + dq * s1)
    + c2 * (a * a * cnt + 2 * a * dq * s1 + dq * dq * s2)
    + c3 * (a * a * a * cnt + 3 * a * a * dq * s1 + 3 * a * dq * dq * s2 + dq * dq * dq * s3)

theorem sumPoly3_eq (c0 c1 c2 c3 a dq cnt : ℕ) :
    sumPoly3 c0 c1 c2 c3 a dq cnt = ∑ k ∈ range cnt, poly3 c0 c1 c2 c3 (a + dq * k) := by
  have hs1 := sumPow1_eq cnt
  have hs2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) (sumPow2_eq cnt)
  have hs3 := sumPow3_eq cnt
  unfold sumPoly3
  dsimp only
  rw [hs1, hs2, hs3]
  have hexp : ∀ k : ℕ, poly3 c0 c1 c2 c3 (a + dq * k) =
      c0 + (c1 * a + c2 * a ^ 2 + c3 * a ^ 3) +
        (c1 * dq + 2 * c2 * a * dq + 3 * c3 * a ^ 2 * dq) * k +
        (c2 * dq ^ 2 + 3 * c3 * a * dq ^ 2) * k ^ 2 +
        (c3 * dq ^ 3) * k ^ 3 := by
    intro k; unfold poly3; ring
  simp_rw [hexp]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum (range cnt) _ (c1 * dq + 2 * c2 * a * dq + 3 * c3 * a ^ 2 * dq),
    ← mul_sum (range cnt) _ (c2 * dq ^ 2 + 3 * c3 * a * dq ^ 2),
    ← mul_sum (range cnt) _ (c3 * dq ^ 3)]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
  ring

/-- `F(n) = #{(a,b,c) ≥ 0 : a + 2b + 3c < n}`, exact closed form (period 6, denom 2). -/
def Fnum (n : ℕ) : ℕ :=
  let q := n / 6
  match n % 6 with
  | 0 => poly3 0 5 15 12 q
  | 1 => poly3 2 11 21 12 q
  | 2 => poly3 4 19 27 12 q
  | 3 => poly3 8 29 33 12 q
  | 4 => poly3 14 41 39 12 q
  | _ => poly3 22 55 45 12 q
def F (n : ℕ) : ℕ := Fnum n / 2

/-- `P(n) = ∑_{k < n} F(k)`, exact closed form (period 6, denom 2). -/
def Pnum (n : ℕ) : ℕ :=
  let q := n / 6
  match n % 6 with
  | 0 => 0 + q * (0 + q * (8 + q * (24 + q * 18)))
  | 1 => 0 + q * (5 + q * (23 + q * (36 + q * 18)))
  | 2 => 2 + q * (16 + q * (44 + q * (48 + q * 18)))
  | 3 => 6 + q * (35 + q * (71 + q * (60 + q * 18)))
  | 4 => 14 + q * (64 + q * (104 + q * (72 + q * 18)))
  | _ => 28 + q * (105 + q * (143 + q * (84 + q * 18)))
def P (n : ℕ) : ℕ := Pnum n / 2

/-- `H(n) = #{(a,b,c) ≥ 0 : a + b + 2c < n}`, exact closed form (period 2, denom 6). -/
def Hnum (n : ℕ) : ℕ :=
  let q := n / 2
  match n % 2 with
  | 0 => poly3 0 5 9 4 q
  | _ => poly3 6 17 15 4 q
def H (n : ℕ) : ℕ := Hnum n / 6

/-- `G(n) = #{(a,b,c) ≥ 0 : 3a + 4b + 8c < n}`, exact closed form (period 24, denom 1). -/
def Gcoeffs : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 5, 21, 24)
  | 1 => (1, 8, 24, 24)
  | 2 => (1, 9, 27, 24)
  | 3 => (1, 11, 30, 24)
  | 4 => (2, 14, 33, 24)
  | 5 => (3, 18, 36, 24)
  | 6 => (3, 20, 39, 24)
  | 7 => (4, 23, 42, 24)
  | 8 => (5, 27, 45, 24)
  | 9 => (7, 32, 48, 24)
  | 10 => (8, 35, 51, 24)
  | 11 => (9, 39, 54, 24)
  | 12 => (11, 44, 57, 24)
  | 13 => (14, 50, 60, 24)
  | 14 => (15, 54, 63, 24)
  | 15 => (17, 59, 66, 24)
  | 16 => (20, 65, 69, 24)
  | 17 => (24, 72, 72, 24)
  | 18 => (26, 77, 75, 24)
  | 19 => (29, 83, 78, 24)
  | 20 => (33, 90, 81, 24)
  | 21 => (38, 98, 84, 24)
  | 22 => (41, 104, 87, 24)
  | _ => (45, 111, 90, 24)
def G (n : ℕ) : ℕ :=
  let c := Gcoeffs (n % 24)
  poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 (n / 24)

/-- Literal recursive partition counter `#{∑ w_i a_i < n}` adding one weight at a time. -/
def addWeight (f : ℕ → ℕ) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if w = 0 ∨ n + 1 < w then f (n + 1) else f (n + 1) + addWeight f w (n + 1 - w)
termination_by n => n

def Frec (n : ℕ) : ℕ := addWeight (addWeight id 2) 3 n
def Hrec (n : ℕ) : ℕ := addWeight (addWeight id 1) 2 n
def Grec (n : ℕ) : ℕ := addWeight (addWeight (fun k => (k + 2) / 3) 4) 8 n

/-- Verify `2 ∣ Fnum n` and `F n = Frec n` for all `n` (zero axioms beyond std 3). -/
theorem Fnum_even (n : ℕ) : 2 ∣ Fnum n := by
  unfold Fnum poly3
  have hq : 2 ∣ n / 6 * (n / 6 + 1) := (Nat.even_mul_succ_self (n / 6)).two_dvd
  have hm : n % 6 < 6 := Nat.mod_lt n (by decide)
  set q := n / 6
  interval_cases h : n % 6 <;> dsimp only
  · have hh : 0 + q * (5 + q * (15 + q * 12)) =
      2 * (0 + 0 * q + 5 * (q * q) + 6 * (q * q * q)) + 5 * (q * (q + 1)) := by ring
    rw [hh]; exact Nat.dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_right hq _)
  · have hh : 2 + q * (11 + q * (21 + q * 12)) =
      2 * (1 + 0 * q + 5 * (q * q) + 6 * (q * q * q)) + 11 * (q * (q + 1)) := by ring
    rw [hh]; exact Nat.dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_right hq _)
  · have hh : 4 + q * (19 + q * (27 + q * 12)) =
      2 * (2 + 0 * q + 4 * (q * q) + 6 * (q * q * q)) + 19 * (q * (q + 1)) := by ring
    rw [hh]; exact Nat.dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_right hq _)
  · have hh : 8 + q * (29 + q * (33 + q * 12)) =
      2 * (4 + 0 * q + 2 * (q * q) + 6 * (q * q * q)) + 29 * (q * (q + 1)) := by ring
    rw [hh]; exact Nat.dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_right hq _)
  · have hh : 14 + q * (41 + q * (39 + q * 12)) =
      2 * (7 + 1 * q + 0 * (q * q) + 6 * (q * q * q)) + 39 * (q * (q + 1)) := by ring
    rw [hh]; exact Nat.dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_right hq _)
  · have hh : 22 + q * (55 + q * (45 + q * 12)) =
      2 * (11 + 5 * q + 0 * (q * q) + 6 * (q * q * q)) + 45 * (q * (q + 1)) := by ring
    rw [hh]; exact Nat.dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_right hq _)
theorem Hnum_dvd (n : ℕ) : 6 ∣ Hnum n := by
  unfold Hnum poly3
  set q := n / 2
  have h6 : 6 ∣ q * (q + 1) * (2 * q + 1) := by
    have hmul : (q + 1) * q * (2 * q + 1) = 6 * ∑ k ∈ range (q + 1), k ^ 2 := by
      induction q with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, Nat.mul_add]; linarith [ih]
    exact ⟨∑ k ∈ range (q + 1), k ^ 2, by linarith⟩
  have h2 : 6 ∣ 3 * (q * (q + 1)) := by
    obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self q).two_dvd
    exact ⟨t, by rw [ht]; ring⟩
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  interval_cases h : n % 2 <;> dsimp only
  · have hh : 0 + q * (5 + q * (9 + q * 4)) =
      2 * (q * (q + 1) * (2 * q + 1)) + 3 * (q * (q + 1)) := by ring
    rw [hh]; exact Nat.dvd_add (dvd_mul_of_dvd_right h6 2) h2
  · have hh : 6 + q * (17 + q * (15 + q * 4)) =
      6 * (q + 1) + 2 * (q * (q + 1) * (2 * q + 1)) + 3 * (3 * (q * (q + 1))) := by ring
    rw [hh]
    exact Nat.dvd_add (Nat.dvd_add (dvd_mul_right 6 _) (dvd_mul_of_dvd_right h6 2))
      (dvd_mul_of_dvd_right h2 3)

theorem Pnum_even (n : ℕ) : 2 ∣ Pnum n := by
  unfold Pnum
  set q := n / 6
  have hq : 2 ∣ q * (q + 1) := (Nat.even_mul_succ_self q).two_dvd
  have hm : n % 6 < 6 := Nat.mod_lt n (by decide)
  interval_cases h : n % 6 <;> dsimp only
  · have hh : 0 + q * (0 + q * (8 + q * (24 + q * 18))) =
      2 * (4 * q ^ 2 + 12 * q ^ 3 + 9 * q ^ 4) := by ring
    rw [hh]; exact dvd_mul_right 2 _
  · have hh : 0 + q * (5 + q * (23 + q * (36 + q * 18))) =
      2 * (2 * q ^ 1 + 11 * q ^ 2 + 18 * q ^ 3 + 9 * q ^ 4) + q ^ 0 * (q * (q + 1)) := by ring
    rw [hh]; exact Nat.dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_right hq _)
  · have hh : 2 + q * (16 + q * (44 + q * (48 + q * 18))) =
      2 * (1 * q ^ 0 + 8 * q ^ 1 + 22 * q ^ 2 + 24 * q ^ 3 + 9 * q ^ 4) := by ring
    rw [hh]; exact dvd_mul_right 2 _
  · have hh : 6 + q * (35 + q * (71 + q * (60 + q * 18))) =
      2 * (3 * q ^ 0 + 17 * q ^ 1 + 35 * q ^ 2 + 30 * q ^ 3 + 9 * q ^ 4) +
      q ^ 0 * (q * (q + 1)) := by ring
    rw [hh]; exact Nat.dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_right hq _)
  · have hh : 14 + q * (64 + q * (104 + q * (72 + q * 18))) =
      2 * (7 * q ^ 0 + 32 * q ^ 1 + 52 * q ^ 2 + 36 * q ^ 3 + 9 * q ^ 4) := by ring
    rw [hh]; exact dvd_mul_right 2 _
  · have hh : 28 + q * (105 + q * (143 + q * (84 + q * 18))) =
      2 * (14 * q ^ 0 + 52 * q ^ 1 + 71 * q ^ 2 + 42 * q ^ 3 + 9 * q ^ 4) +
      q ^ 0 * (q * (q + 1)) := by ring
    rw [hh]; exact Nat.dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_right hq _)

/-- Universal exact Faulhaber stride sum for any period-`per` degree-3 `ℕ` quasipolynomial. -/
def strideSumNum (coeffs : ℕ → ℕ × ℕ × ℕ × ℕ) (per s n : ℕ) : ℕ :=
  let g := Nat.gcd per s
  let step := per / g
  let qmax := n / s
  let dq := (s * step) / per
  ∑ r ∈ range (min step (qmax + 1)),
    let cnt := (qmax - r) / step + 1
    let base := n - s * r
    let c := coeffs (base % per)
    let a := base / per - dq * (cnt - 1)
    sumPoly3 c.1 c.2.1 c.2.2.1 c.2.2.2 a dq cnt

def Fcoeffs : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 5, 15, 12)
  | 1 => (2, 11, 21, 12)
  | 2 => (4, 19, 27, 12)
  | 3 => (8, 29, 33, 12)
  | 4 => (14, 41, 39, 12)
  | _ => (22, 55, 45, 12)
def Hcoeffs : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 5, 9, 4)
  | _ => (6, 17, 15, 4)

def Fsum (s n : ℕ) : ℕ := strideSumNum Fcoeffs 6 s n / 2
def Hsum (s n : ℕ) : ℕ := strideSumNum Hcoeffs 2 s n / 6
def Gsum (s n : ℕ) : ℕ := strideSumNum Gcoeffs 24 s n

/-- Universal exactness theorem: `strideSumNum` equals `∑_{j ≤ n/s} fNum(n - s*j)`. -/
theorem strideSumNum_eq (coeffs : ℕ → ℕ × ℕ × ℕ × ℕ) (per s n : ℕ)
    (hper : 0 < per) (_hs : 0 < s) :
    strideSumNum coeffs per s n =
      ∑ j ∈ range (n / s + 1),
        let c := coeffs ((n - s * j) % per)
        poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 ((n - s * j) / per) := by
  unfold strideSumNum
  set g := Nat.gcd per s
  set step := per / g
  set qmax := n / s
  set dq := (s * step) / per
  have hstep : 0 < step :=
    Nat.div_pos (Nat.le_of_dvd hper (Nat.gcd_dvd_left per s)) (Nat.gcd_pos_of_pos_left s hper)
  have hdq_eq : s * step = dq * per := by
    have hg : g ∣ s := Nat.gcd_dvd_right per s
    have hdiv : per ∣ s * step := by
      rw [show per = g * step from (Nat.mul_div_cancel' (Nat.gcd_dvd_left per s)).symm]
      exact mul_dvd_mul_right hg step
    exact (Nat.div_mul_cancel hdiv).symm
  -- Reindex range (qmax + 1) by (r, k) with j = r + step * k, r < min step (qmax + 1)
  have hbij : ∑ j ∈ range (qmax + 1),
      (let c := coeffs ((n - s * j) % per); poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 ((n - s * j) / per)) =
      ∑ r ∈ range (min step (qmax + 1)), ∑ k ∈ range ((qmax - r) / step + 1),
        (let c := coeffs ((n - s * (r + step * k)) % per);
         poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 ((n - s * (r + step * k)) / per)) := by
    symm
    rw [← sum_sigma (range (min step (qmax + 1))) (fun r => range ((qmax - r) / step + 1))
      (fun x => let c := coeffs ((n - s * (x.1 + step * x.2)) % per);
        poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 ((n - s * (x.1 + step * x.2)) / per))]
    refine sum_bij (fun x _ => x.1 + step * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨r, k⟩ hx
      simp only [mem_sigma, mem_range] at hx ⊢
      have h1 : k ≤ (qmax - r) / step := by omega
      have h2 : step * k ≤ qmax - r := by
        have := Nat.mul_le_mul_left step h1; exact this.trans (Nat.mul_div_le _ _)
      omega
    · rintro ⟨r1, k1⟩ h1 ⟨r2, k2⟩ h2 heq
      simp only [mem_sigma, mem_range] at h1 h2
      have hr1 : r1 < step := lt_of_lt_of_le h1.1 (Nat.min_le_left _ _)
      have hr2 : r2 < step := lt_of_lt_of_le h2.1 (Nat.min_le_left _ _)
      have hm : r1 = r2 := by
        have := congrArg (· % step) heq
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] using this
      subst hm
      have hk : k1 = k2 := Nat.eq_of_mul_eq_mul_left hstep (Nat.add_left_cancel heq)
      subst hk; rfl
    · intro j hj
      rw [mem_range] at hj
      refine ⟨⟨j % step, j / step⟩, ?_, Nat.mod_add_div j step⟩
      simp only [mem_sigma, mem_range]
      refine ⟨lt_min (Nat.mod_lt j hstep) (lt_of_le_of_lt (Nat.mod_le j step) hj), ?_⟩
      have hdm : j % step + step * (j / step) = j := Nat.mod_add_div j step
      have hle : step * (j / step) ≤ qmax - j % step := by omega
      have hdiv : j / step ≤ (qmax - j % step) / step :=
        (Nat.le_div_iff_mul_le hstep).mpr (by rw [Nat.mul_comm]; exact hle)
      omega
  rw [hbij]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  set cnt := (qmax - r) / step + 1
  set base := n - s * r
  have hle_j : ∀ k < cnt, s * (r + step * k) ≤ n := by
    intro k hk
    have h1 : k ≤ (qmax - r) / step := by omega
    have h2 : r + step * k ≤ qmax := by
      have := Nat.mul_le_mul_left step h1; have := this.trans (Nat.mul_div_le _ _); omega
    exact (Nat.mul_le_mul_left s h2).trans (Nat.mul_div_le n s)
  have hmod_div : ∀ k < cnt,
      (n - s * (r + step * k)) % per = base % per ∧
      (n - s * (r + step * k)) / per = base / per - dq * k := by
    intro k hk
    have hle := hle_j k hk
    have hsub : n - s * (r + step * k) + (dq * k) * per = base := by
      have h1 : s * (r + step * k) = s * r + (dq * k) * per := by
        calc s * (r + step * k) = s * r + (s * step) * k := by ring
        _ = s * r + (dq * per) * k := by rw [hdq_eq]
        _ = s * r + (dq * k) * per := by ring
      omega
    have hdiv_ge : dq * k ≤ base / per := by
      apply (Nat.le_div_iff_mul_le hper).mpr
      omega
    constructor
    · have := congrArg (· % per) hsub
      simpa [Nat.add_mul_mod_self_right] using this
    · have := congrArg (· / per) hsub
      rw [Nat.add_mul_div_right _ _ hper] at this
      omega
  rw [sumPoly3_eq]
  have hrev : ∑ k ∈ range cnt, poly3 (coeffs (base % per)).1 (coeffs (base % per)).2.1
      (coeffs (base % per)).2.2.1 (coeffs (base % per)).2.2.2
        (base / per - dq * (cnt - 1) + dq * k) =
      ∑ k ∈ range cnt, poly3 (coeffs (base % per)).1 (coeffs (base % per)).2.1
      (coeffs (base % per)).2.2.1 (coeffs (base % per)).2.2.2 (base / per - dq * k) := by
    rw [← sum_range_reflect (fun k => poly3 _ _ _ _ (base / per - dq * k)) cnt]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    congr 1
    have hle := hle_j (cnt - 1) (by omega)
    have hdq_le : dq * (cnt - 1) ≤ base / per := by
      apply (Nat.le_div_iff_mul_le hper).mpr
      have h1 : s * (r + step * (cnt - 1)) = s * r + (dq * (cnt - 1)) * per := by
        calc s * (r + step * (cnt - 1)) = s * r + (s * step) * (cnt - 1) := by ring
        _ = s * r + (dq * per) * (cnt - 1) := by rw [hdq_eq]
        _ = s * r + (dq * (cnt - 1)) * per := by ring
      omega
    have hmul : dq * (cnt - 1 - k) + dq * k = dq * (cnt - 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    omega
  rw [hrev]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  obtain ⟨hm, hd⟩ := hmod_div k hk
  simp only [hm, hd]

/-- Fourth-power Faulhaber sum `∑_{k<m} k^4` in pure `ℕ`. -/
def sumPow4 (m : ℕ) : ℕ := m * (m - 1) * (2 * m - 1) * (3 * m * m - 3 * m - 1) / 30

theorem sumPow4_eq (m : ℕ) : sumPow4 m = ∑ k ∈ range m, k ^ 4 := by
  have haux : ∀ n : ℕ, 30 * (∑ k ∈ range n, k ^ 4) =
      n * (n - 1) * (2 * n - 1) * (3 * n * n - 3 * n - 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.mul_add, ih]
      cases n with
      | zero => simp
      | succ k =>
        have h1 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
        have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have h3 : 3 * (k + 1 + 1) * (k + 1 + 1) - 3 * (k + 1 + 1) - 1 =
            3 * k * k + 9 * k + 5 := by
          have : 3 * (k + 1 + 1) * (k + 1 + 1) = 3 * k * k + 12 * k + 12 := by ring
          omega
        have h4 : 3 * (k + 1) * (k + 1) - 3 * (k + 1) - 1 = 3 * k * k + 3 * k - 1 := by
          have : 3 * (k + 1) * (k + 1) = 3 * k * k + 6 * k + 3 := by ring
          omega
        cases k with
        | zero => norm_num
        | succ j =>
          have h5 : 3 * (j + 1) * (j + 1) + 3 * (j + 1) - 1 =
              3 * j * j + 9 * j + 5 := by
            have : 3 * (j + 1) * (j + 1) = 3 * j * j + 6 * j + 3 := by ring
            omega
          simp only [Nat.add_sub_cancel, h1, h2, h3, h4, h5]
          ring
  have h := haux m
  unfold sumPow4; omega

/-- Weighted degree-3 polynomial sum `∑_{k<cnt} (j0 - step * k) * poly3(a + dq * k)` over `ℤ`. -/
def sumPowZ (d : ℕ) (m : ℕ) : ℤ :=
  match d with
  | 0 => (m : ℤ)
  | 1 => (sumPow1 m : ℤ)
  | 2 => (sumPow2 m : ℤ)
  | 3 => (sumPow3 m : ℤ)
  | _ => (sumPow4 m : ℤ)

def wsumPoly3Z (c0 c1 c2 c3 a dq j0 step : ℤ) (cnt : ℕ) : ℤ :=
  let A0 := c0 + c1 * a + c2 * a ^ 2 + c3 * a ^ 3
  let A1 := c1 * dq + 2 * c2 * a * dq + 3 * c3 * a ^ 2 * dq
  let A2 := c2 * dq ^ 2 + 3 * c3 * a * dq ^ 2
  let A3 := c3 * dq ^ 3
  j0 * A0 * (cnt : ℤ)
    + (j0 * A1 - step * A0) * (sumPow1 cnt : ℤ)
    + (j0 * A2 - step * A1) * (sumPow2 cnt : ℤ)
    + (j0 * A3 - step * A2) * (sumPow3 cnt : ℤ)
    - step * A3 * (sumPow4 cnt : ℤ)

theorem wsumPoly3Z_eq (c0 c1 c2 c3 a dq j0 step : ℤ) (cnt : ℕ) :
    wsumPoly3Z c0 c1 c2 c3 a dq j0 step cnt =
      ∑ k ∈ range cnt, (j0 - step * (k : ℤ)) *
        (c0 + (a + dq * (k : ℤ)) * (c1 + (a + dq * (k : ℤ)) * (c2 + (a + dq * (k : ℤ)) * c3))) := by
  have hs1 : (sumPow1 cnt : ℤ) = ∑ k ∈ range cnt, (k : ℤ) := by
    rw [sumPow1_eq]; push_cast; rfl
  have hs2 : (sumPow2 cnt : ℤ) = ∑ k ∈ range cnt, (k : ℤ) ^ 2 := by
    rw [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) (sumPow2_eq cnt)]; push_cast; rfl
  have hs3 : (sumPow3 cnt : ℤ) = ∑ k ∈ range cnt, (k : ℤ) ^ 3 := by
    rw [sumPow3_eq]; push_cast; rfl
  have hs4 : (sumPow4 cnt : ℤ) = ∑ k ∈ range cnt, (k : ℤ) ^ 4 := by
    rw [sumPow4_eq]; push_cast; rfl
  unfold wsumPoly3Z; dsimp only; rw [hs1, hs2, hs3, hs4]
  have hexp : ∀ k : ℕ, (j0 - step * (k : ℤ)) *
      (c0 + (a + dq * (k : ℤ)) * (c1 + (a + dq * (k : ℤ)) * (c2 + (a + dq * (k : ℤ)) * c3))) =
      j0 * (c0 + c1 * a + c2 * a ^ 2 + c3 * a ^ 3) +
      (j0 * (c1 * dq + 2 * c2 * a * dq + 3 * c3 * a ^ 2 * dq) -
        step * (c0 + c1 * a + c2 * a ^ 2 + c3 * a ^ 3)) * (k : ℤ) +
      (j0 * (c2 * dq ^ 2 + 3 * c3 * a * dq ^ 2) -
        step * (c1 * dq + 2 * c2 * a * dq + 3 * c3 * a ^ 2 * dq)) * (k : ℤ) ^ 2 +
      (j0 * (c3 * dq ^ 3) - step * (c2 * dq ^ 2 + 3 * c3 * a * dq ^ 2)) * (k : ℤ) ^ 3 +
      (-(step * (c3 * dq ^ 3))) * (k : ℤ) ^ 4 := by intro k; ring
  simp_rw [hexp]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  ring

/-- Universal exact weighted Faulhaber stride sum `∑_{j ≤ n/s} j * fNum(n - s*j)` over `ℤ`. -/
def strideWsumNumZ (coeffs : ℕ → ℕ × ℕ × ℕ × ℕ) (per s n : ℕ) : ℤ :=
  let g := Nat.gcd per s
  let step := per / g
  let qmax := n / s
  let dq := (s * step) / per
  ∑ r ∈ range (min step (qmax + 1)),
    let cnt := (qmax - r) / step + 1
    let base := n - s * r
    let c := coeffs (base % per)
    let a := base / per - dq * (cnt - 1)
    let j0 := r + step * (cnt - 1)
    wsumPoly3Z c.1 c.2.1 c.2.2.1 c.2.2.2 a dq j0 step cnt

theorem strideWsumNumZ_eq (coeffs : ℕ → ℕ × ℕ × ℕ × ℕ) (per s n : ℕ)
    (hper : 0 < per) (_hs : 0 < s) :
    strideWsumNumZ coeffs per s n =
      ∑ j ∈ range (n / s + 1),
        let c := coeffs ((n - s * j) % per)
        (j : ℤ) * (poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 ((n - s * j) / per) : ℤ) := by
  unfold strideWsumNumZ
  set g := Nat.gcd per s
  set step := per / g
  set qmax := n / s
  set dq := (s * step) / per
  have hstep : 0 < step :=
    Nat.div_pos (Nat.le_of_dvd hper (Nat.gcd_dvd_left per s)) (Nat.gcd_pos_of_pos_left s hper)
  have hdq_eq : s * step = dq * per := by
    have hg : g ∣ s := Nat.gcd_dvd_right per s
    have hdiv : per ∣ s * step := by
      rw [show per = g * step from (Nat.mul_div_cancel' (Nat.gcd_dvd_left per s)).symm]
      exact mul_dvd_mul_right hg step
    exact (Nat.div_mul_cancel hdiv).symm
  have hbij : ∑ j ∈ range (qmax + 1),
      (let c := coeffs ((n - s * j) % per);
       (j : ℤ) * (poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 ((n - s * j) / per) : ℤ)) =
      ∑ r ∈ range (min step (qmax + 1)), ∑ k ∈ range ((qmax - r) / step + 1),
        (let c := coeffs ((n - s * (r + step * k)) % per);
         ((r + step * k : ℕ) : ℤ) *
           (poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 ((n - s * (r + step * k)) / per) : ℤ)) := by
    symm
    rw [← sum_sigma (range (min step (qmax + 1))) (fun r => range ((qmax - r) / step + 1))
      (fun x => let c := coeffs ((n - s * (x.1 + step * x.2)) % per);
        ((x.1 + step * x.2 : ℕ) : ℤ) *
          (poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 ((n - s * (x.1 + step * x.2)) / per) : ℤ))]
    refine sum_bij (fun x _ => x.1 + step * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨r, k⟩ hx
      simp only [mem_sigma, mem_range] at hx ⊢
      have h1 : k ≤ (qmax - r) / step := by omega
      have h2 : step * k ≤ qmax - r :=
        (Nat.mul_le_mul_left step h1).trans (Nat.mul_div_le _ _)
      omega
    · rintro ⟨r1, k1⟩ h1 ⟨r2, k2⟩ h2 heq
      simp only [mem_sigma, mem_range] at h1 h2
      have hr1 : r1 < step := lt_of_lt_of_le h1.1 (Nat.min_le_left _ _)
      have hr2 : r2 < step := lt_of_lt_of_le h2.1 (Nat.min_le_left _ _)
      have hm : r1 = r2 := by
        have := congrArg (· % step) heq
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] using this
      subst hm
      have hk : k1 = k2 := Nat.eq_of_mul_eq_mul_left hstep (Nat.add_left_cancel heq)
      subst hk; rfl
    · intro j hj
      rw [mem_range] at hj
      refine ⟨⟨j % step, j / step⟩, ?_, Nat.mod_add_div j step⟩
      simp only [mem_sigma, mem_range]
      refine ⟨lt_min (Nat.mod_lt j hstep) (lt_of_le_of_lt (Nat.mod_le j step) hj), ?_⟩
      have hdm : j % step + step * (j / step) = j := Nat.mod_add_div j step
      have hle : step * (j / step) ≤ qmax - j % step := by omega
      have hdiv : j / step ≤ (qmax - j % step) / step :=
        (Nat.le_div_iff_mul_le hstep).mpr (by rw [Nat.mul_comm]; exact hle)
      omega
  rw [hbij]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  set cnt := (qmax - r) / step + 1
  set base := n - s * r
  have hle_j : ∀ k < cnt, s * (r + step * k) ≤ n := by
    intro k hk
    have h1 : k ≤ (qmax - r) / step := by omega
    have h2 : r + step * k ≤ qmax := by
      have := (Nat.mul_le_mul_left step h1).trans (Nat.mul_div_le _ _); omega
    exact (Nat.mul_le_mul_left s h2).trans (Nat.mul_div_le n s)
  have hmod_div : ∀ k < cnt,
      (n - s * (r + step * k)) % per = base % per ∧
      (n - s * (r + step * k)) / per = base / per - dq * k := by
    intro k hk
    have hle := hle_j k hk
    have hsub : n - s * (r + step * k) + (dq * k) * per = base := by
      have h1 : s * (r + step * k) = s * r + (dq * k) * per := by
        calc s * (r + step * k) = s * r + (s * step) * k := by ring
        _ = s * r + (dq * per) * k := by rw [hdq_eq]
        _ = s * r + (dq * k) * per := by ring
      omega
    have hdiv_ge : dq * k ≤ base / per := (Nat.le_div_iff_mul_le hper).mpr (by omega)
    constructor
    · have := congrArg (· % per) hsub; simpa [Nat.add_mul_mod_self_right] using this
    · have := congrArg (· / per) hsub; rw [Nat.add_mul_div_right _ _ hper] at this; omega
  rw [wsumPoly3Z_eq]
  have hrev : ∑ k ∈ range cnt,
      (((r + step * (cnt - 1) : ℕ) : ℤ) - (step : ℤ) * (k : ℤ)) *
      ((coeffs (base % per)).1 + (((base / per - dq * (cnt - 1) : ℕ) : ℤ) + (dq : ℤ) * (k : ℤ)) *
        ((coeffs (base % per)).2.1 +
            (((base / per - dq * (cnt - 1) : ℕ) : ℤ) + (dq : ℤ) * (k : ℤ)) *
          ((coeffs (base % per)).2.2.1 +
            (((base / per - dq * (cnt - 1) : ℕ) : ℤ) + (dq : ℤ) * (k : ℤ)) *
            (coeffs (base % per)).2.2.2))) =
      ∑ k ∈ range cnt, ((r + step * k : ℕ) : ℤ) *
        (poly3 (coeffs (base % per)).1 (coeffs (base % per)).2.1
          (coeffs (base % per)).2.2.1 (coeffs (base % per)).2.2.2 (base / per - dq * k) : ℤ) := by
    rw [← sum_range_reflect (fun k => ((r + step * k : ℕ) : ℤ) *
      (poly3 (coeffs (base % per)).1 (coeffs (base % per)).2.1
        (coeffs (base % per)).2.2.1 (coeffs (base % per)).2.2.2 (base / per - dq * k) : ℤ)) cnt]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hle := hle_j (cnt - 1) (by omega)
    have hdq_le : dq * (cnt - 1) ≤ base / per := by
      apply (Nat.le_div_iff_mul_le hper).mpr
      have h1 : s * (r + step * (cnt - 1)) = s * r + (dq * (cnt - 1)) * per := by
        calc s * (r + step * (cnt - 1)) = s * r + (s * step) * (cnt - 1) := by ring
        _ = s * r + (dq * per) * (cnt - 1) := by rw [hdq_eq]
        _ = s * r + (dq * (cnt - 1)) * per := by ring
      omega
    have hj_eq : ((r + step * (cnt - 1) : ℕ) : ℤ) - (step : ℤ) * (k : ℤ) =
        ((r + step * (cnt - 1 - k) : ℕ) : ℤ) := by
      have : step * (cnt - 1 - k) + step * k = step * (cnt - 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega
    have hq_eq : ((base / per - dq * (cnt - 1) : ℕ) : ℤ) + (dq : ℤ) * (k : ℤ) =
        ((base / per - dq * (cnt - 1 - k) : ℕ) : ℤ) := by
      have : dq * (cnt - 1 - k) + dq * k = dq * (cnt - 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega
    rw [hj_eq, hq_eq]; unfold poly3; push_cast; rfl
  rw [hrev]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  obtain ⟨hm, hd⟩ := hmod_div k hk
  simp only [hm, hd]

/-- Division-commuted exact stride-sum identities for `Fsum`, `Hsum`, `Gsum`. -/
theorem Fnum_eq_Fcoeffs (n : ℕ) :
    Fnum n = let c := Fcoeffs (n % 6); poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 (n / 6) := by
  have hm : n % 6 < 6 := Nat.mod_lt n (by decide)
  unfold Fnum Fcoeffs; interval_cases n % 6 <;> rfl

theorem Hnum_eq_Hcoeffs (n : ℕ) :
    Hnum n = let c := Hcoeffs (n % 2); poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 (n / 2) := by
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  unfold Hnum Hcoeffs; interval_cases n % 2 <;> rfl

theorem Fsum_eq_sum (s n : ℕ) (hs : 0 < s) :
    Fsum s n = ∑ j ∈ range (n / s + 1), F (n - s * j) := by
  unfold Fsum
  have hsum : strideSumNum Fcoeffs 6 s n = 2 * ∑ j ∈ range (n / s + 1), F (n - s * j) := by
    rw [strideSumNum_eq Fcoeffs 6 s n (by decide) hs, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← Fnum_eq_Fcoeffs, F, Nat.mul_div_cancel' (Fnum_even _)]
  rw [hsum, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem Hsum_eq_sum (s n : ℕ) (hs : 0 < s) :
    Hsum s n = ∑ j ∈ range (n / s + 1), H (n - s * j) := by
  unfold Hsum
  have hsum : strideSumNum Hcoeffs 2 s n = 6 * ∑ j ∈ range (n / s + 1), H (n - s * j) := by
    rw [strideSumNum_eq Hcoeffs 2 s n (by decide) hs, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← Hnum_eq_Hcoeffs, H, Nat.mul_div_cancel' (Hnum_dvd _)]
  rw [hsum, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

theorem Gsum_eq_sum (s n : ℕ) (hs : 0 < s) :
    Gsum s n = ∑ j ∈ range (n / s + 1), G (n - s * j) := by
  unfold Gsum G
  exact strideSumNum_eq Gcoeffs 24 s n (by decide) hs

def FwsumZ (s n : ℕ) : ℤ := strideWsumNumZ Fcoeffs 6 s n / 2

theorem FwsumZ_eq_sum (s n : ℕ) (hs : 0 < s) :
    FwsumZ s n = ∑ j ∈ range (n / s + 1), (j : ℤ) * (F (n - s * j) : ℤ) := by
  unfold FwsumZ
  have hsum : strideWsumNumZ Fcoeffs 6 s n =
      2 * ∑ j ∈ range (n / s + 1), (j : ℤ) * (F (n - s * j) : ℤ) := by
    rw [strideWsumNumZ_eq Fcoeffs 6 s n (by decide) hs, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h1 : (Fnum (n - s * j) : ℤ) = 2 * (F (n - s * j) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Fnum_even (n - s * j))).symm
    dsimp only; rw [← Fnum_eq_Fcoeffs, h1]; ring
  omega

/-- Auxiliary exact 2-weight counts `f2(n) = ⌊(n+1)²/4⌋`, `h2(n) = n(n+1)/2`, `g2(n)`. -/
def f2 (n : ℕ) : ℕ := (n + 1) * (n + 1) / 4
def h2 (n : ℕ) : ℕ := n * (n + 1) / 2
def g2coeffs : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 3, 6)
  | 1 => (1, 4, 6)
  | 2 => (1, 5, 6)
  | 3 => (1, 6, 6)
  | 4 => (2, 7, 6)
  | 5 => (3, 8, 6)
  | 6 => (3, 9, 6)
  | 7 => (4, 10, 6)
  | 8 => (5, 11, 6)
  | 9 => (6, 12, 6)
  | 10 => (7, 13, 6)
  | _ => (8, 14, 6)
def g2 (n : ℕ) : ℕ := let c := g2coeffs (n % 12); let q := n / 12; c.1 + q * (c.2.1 + q * c.2.2)

theorem addWeight_succ (f : ℕ → ℕ) (w n : ℕ) (hw : 0 < w) :
    addWeight f w (n + 1) =
      if n + 1 < w then f (n + 1) else f (n + 1) + addWeight f w (n + 1 - w) := by
  rw [addWeight]; simp [hw.ne']

theorem f2_eq_addWeight (n : ℕ) : addWeight id 2 n = f2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [addWeight, f2]
    | succ k =>
      rw [addWeight_succ _ 2 k (by decide)]
      by_cases hlt : k + 1 < 2
      · rw [ite_eq_left hlt]; have : k = 0 := by omega
        subst this; simp [f2]
      · rw [ite_eq_right hlt, ih (k + 1 - 2) (by omega)]
        unfold f2 id
        have he : (k + 2) * (k + 2) = 4 * (k + 1) + k * k := by ring
        rw [show k + 1 - 2 + 1 = k by omega, show k + 1 + 1 = k + 2 by omega, he]; omega

theorem h2_eq_addWeight (n : ℕ) : addWeight id 1 n = h2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [addWeight, h2]
    | succ k =>
      rw [addWeight_succ _ 1 k (by decide), ite_eq_right (by omega), ih (k + 1 - 1) (by omega)]
      unfold h2 id
      have he : (k + 1) * (k + 2) = 2 * (k + 1) + k * (k + 1) := by ring
      simp only [Nat.add_sub_cancel]; rw [he]; omega

theorem g2_eq_addWeight (n : ℕ) : addWeight (fun k => (k + 2) / 3) 4 n = g2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [addWeight, g2, g2coeffs]
    | succ k =>
      rw [addWeight_succ _ 4 k (by decide)]
      by_cases hlt : k + 1 < 4
      · rw [ite_eq_left hlt]; have : k < 3 := by omega
        interval_cases k <;> simp [g2, g2coeffs]
      · rw [ite_eq_right hlt, ih (k + 1 - 4) (by omega)]
        set m := k + 1 - 4
        have hkm : k + 1 = m + 4 := by omega
        rw [hkm]; clear hkm hlt ih
        have hmod : m % 12 < 12 := Nat.mod_lt m (by decide)
        set q := m / 12
        have hm_eq : m = 12 * q + m % 12 := by omega
        rw [hm_eq]; unfold g2 g2coeffs
        interval_cases h : m % 12
        · rw [show 12 * q + 0 + 4 = 12 * (q + 0) + 4 by omega,
          show (12 * q + 0) / 12 = q by omega,
          show (12 * q + 0) % 12 = 0 by omega,
          show (12 * (q + 0) + 4) / 12 = q + 0 by omega,
          show (12 * (q + 0) + 4) % 12 = 4 by omega];
          rw [show (12 * (q + 0) + 4 + 2) / 3 = 4 * q + 2 by omega]
          simp only; ring
        · rw [show 12 * q + 1 + 4 = 12 * (q + 0) + 5 by omega,
          show (12 * q + 1) / 12 = q by omega,
          show (12 * q + 1) % 12 = 1 by omega,
          show (12 * (q + 0) + 5) / 12 = q + 0 by omega,
          show (12 * (q + 0) + 5) % 12 = 5 by omega];
          rw [show (12 * (q + 0) + 5 + 2) / 3 = 4 * q + 2 by omega]
          simp only; ring
        · rw [show 12 * q + 2 + 4 = 12 * (q + 0) + 6 by omega,
          show (12 * q + 2) / 12 = q by omega,
          show (12 * q + 2) % 12 = 2 by omega,
          show (12 * (q + 0) + 6) / 12 = q + 0 by omega,
          show (12 * (q + 0) + 6) % 12 = 6 by omega];
          rw [show (12 * (q + 0) + 6 + 2) / 3 = 4 * q + 2 by omega]
          simp only; ring
        · rw [show 12 * q + 3 + 4 = 12 * (q + 0) + 7 by omega,
          show (12 * q + 3) / 12 = q by omega,
          show (12 * q + 3) % 12 = 3 by omega,
          show (12 * (q + 0) + 7) / 12 = q + 0 by omega,
          show (12 * (q + 0) + 7) % 12 = 7 by omega];
          rw [show (12 * (q + 0) + 7 + 2) / 3 = 4 * q + 3 by omega]
          simp only; ring
        · rw [show 12 * q + 4 + 4 = 12 * (q + 0) + 8 by omega,
          show (12 * q + 4) / 12 = q by omega,
          show (12 * q + 4) % 12 = 4 by omega,
          show (12 * (q + 0) + 8) / 12 = q + 0 by omega,
          show (12 * (q + 0) + 8) % 12 = 8 by omega];
          rw [show (12 * (q + 0) + 8 + 2) / 3 = 4 * q + 3 by omega]
          simp only; ring
        · rw [show 12 * q + 5 + 4 = 12 * (q + 0) + 9 by omega,
          show (12 * q + 5) / 12 = q by omega,
          show (12 * q + 5) % 12 = 5 by omega,
          show (12 * (q + 0) + 9) / 12 = q + 0 by omega,
          show (12 * (q + 0) + 9) % 12 = 9 by omega];
          rw [show (12 * (q + 0) + 9 + 2) / 3 = 4 * q + 3 by omega]
          simp only; ring
        · rw [show 12 * q + 6 + 4 = 12 * (q + 0) + 10 by omega,
          show (12 * q + 6) / 12 = q by omega,
          show (12 * q + 6) % 12 = 6 by omega,
          show (12 * (q + 0) + 10) / 12 = q + 0 by omega,
          show (12 * (q + 0) + 10) % 12 = 10 by omega];
          rw [show (12 * (q + 0) + 10 + 2) / 3 = 4 * q + 4 by omega]
          simp only; ring
        · rw [show 12 * q + 7 + 4 = 12 * (q + 0) + 11 by omega,
          show (12 * q + 7) / 12 = q by omega,
          show (12 * q + 7) % 12 = 7 by omega,
          show (12 * (q + 0) + 11) / 12 = q + 0 by omega,
          show (12 * (q + 0) + 11) % 12 = 11 by omega];
          rw [show (12 * (q + 0) + 11 + 2) / 3 = 4 * q + 4 by omega]
          simp only; ring
        · rw [show 12 * q + 8 + 4 = 12 * (q + 1) + 0 by omega,
          show (12 * q + 8) / 12 = q by omega,
          show (12 * q + 8) % 12 = 8 by omega,
          show (12 * (q + 1) + 0) / 12 = q + 1 by omega,
          show (12 * (q + 1) + 0) % 12 = 0 by omega];
          rw [show (12 * (q + 1) + 0 + 2) / 3 = 4 * q + 4 by omega]
          simp only; ring
        · rw [show 12 * q + 9 + 4 = 12 * (q + 1) + 1 by omega,
          show (12 * q + 9) / 12 = q by omega,
          show (12 * q + 9) % 12 = 9 by omega,
          show (12 * (q + 1) + 1) / 12 = q + 1 by omega,
          show (12 * (q + 1) + 1) % 12 = 1 by omega];
          rw [show (12 * (q + 1) + 1 + 2) / 3 = 4 * q + 5 by omega]
          simp only; ring
        · rw [show 12 * q + 10 + 4 = 12 * (q + 1) + 2 by omega,
          show (12 * q + 10) / 12 = q by omega,
          show (12 * q + 10) % 12 = 10 by omega,
          show (12 * (q + 1) + 2) / 12 = q + 1 by omega,
          show (12 * (q + 1) + 2) % 12 = 2 by omega];
          rw [show (12 * (q + 1) + 2 + 2) / 3 = 4 * q + 5 by omega]
          simp only; ring
        · rw [show 12 * q + 11 + 4 = 12 * (q + 1) + 3 by omega,
          show (12 * q + 11) / 12 = q by omega,
          show (12 * q + 11) % 12 = 11 by omega,
          show (12 * (q + 1) + 3) / 12 = q + 1 by omega,
          show (12 * (q + 1) + 3) % 12 = 3 by omega];
          rw [show (12 * (q + 1) + 3 + 2) / 3 = 4 * q + 5 by omega]
          simp only; ring

theorem F_eq_Frec (n : ℕ) : F n = Frec n := by
  unfold Frec
  have hf : addWeight id 2 = f2 := funext f2_eq_addWeight
  rw [hf]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [addWeight, F, Fnum, poly3]
    | succ k =>
      rw [addWeight_succ _ 3 k (by decide)]
      by_cases hlt : k + 1 < 3
      · rw [ite_eq_left hlt]; have : k < 2 := by omega
        interval_cases k <;> simp [F, Fnum, f2, poly3]
      · rw [ite_eq_right hlt, ← ih (k + 1 - 3) (by omega)]
        set m := k + 1 - 3
        have hkm : k + 1 = m + 3 := by omega
        rw [hkm]; clear hkm hlt ih
        have h2f : 2 * F (m + 3) = 2 * (f2 (m + 3) + F m) := by
          rw [Nat.mul_add, F, F,
            Nat.mul_div_cancel' (Fnum_even _), Nat.mul_div_cancel' (Fnum_even _)]
          have hmod : m % 6 < 6 := Nat.mod_lt m (by decide)
          set q := m / 6
          have hm_eq : m = 6 * q + m % 6 := by omega
          rw [hm_eq]; unfold Fnum poly3 f2
          interval_cases h : m % 6
          · rw [show 6 * q + 0 + 3 = 6 * (q + 0) + 3 by omega,
            show (6 * q + 0) / 6 = q by omega,
            show (6 * q + 0) % 6 = 0 by omega,
            show (6 * (q + 0) + 3) / 6 = q + 0 by omega,
            show (6 * (q + 0) + 3) % 6 = 3 by omega];
            rw [show (6 * (q + 0) + 3 + 1) * (6 * (q + 0) + 3 + 1) / 4 = 9 * q * q + 12 * q + 4 by
            have hq_ := show (6 * (q + 0) + 3 + 1) * (6 * (q + 0) + 3 + 1) =
              4 * (9 * q * q + 12 * q + 4) + 0 by ring
            omega]; simp only; ring
          · rw [show 6 * q + 1 + 3 = 6 * (q + 0) + 4 by omega,
            show (6 * q + 1) / 6 = q by omega,
            show (6 * q + 1) % 6 = 1 by omega,
            show (6 * (q + 0) + 4) / 6 = q + 0 by omega,
            show (6 * (q + 0) + 4) % 6 = 4 by omega];
            rw [show (6 * (q + 0) + 4 + 1) * (6 * (q + 0) + 4 + 1) / 4 = 9 * q * q + 15 * q + 6 by
            have hq_ := show (6 * (q + 0) + 4 + 1) * (6 * (q + 0) + 4 + 1) =
              4 * (9 * q * q + 15 * q + 6) + 1 by ring
            omega]; simp only; ring
          · rw [show 6 * q + 2 + 3 = 6 * (q + 0) + 5 by omega,
            show (6 * q + 2) / 6 = q by omega,
            show (6 * q + 2) % 6 = 2 by omega,
            show (6 * (q + 0) + 5) / 6 = q + 0 by omega,
            show (6 * (q + 0) + 5) % 6 = 5 by omega];
            rw [show (6 * (q + 0) + 5 + 1) * (6 * (q + 0) + 5 + 1) / 4 = 9 * q * q + 18 * q + 9 by
            have hq_ := show (6 * (q + 0) + 5 + 1) * (6 * (q + 0) + 5 + 1) =
              4 * (9 * q * q + 18 * q + 9) + 0 by ring
            omega]; simp only; ring
          · rw [show 6 * q + 3 + 3 = 6 * (q + 1) + 0 by omega,
            show (6 * q + 3) / 6 = q by omega,
            show (6 * q + 3) % 6 = 3 by omega,
            show (6 * (q + 1) + 0) / 6 = q + 1 by omega,
            show (6 * (q + 1) + 0) % 6 = 0 by omega];
            rw [show (6 * (q + 1) + 0 + 1) * (6 * (q + 1) + 0 + 1) / 4 = 9 * q * q + 21 * q + 12 by
            have hq_ := show (6 * (q + 1) + 0 + 1) * (6 * (q + 1) + 0 + 1) =
              4 * (9 * q * q + 21 * q + 12) + 1 by ring
            omega]; simp only; ring
          · rw [show 6 * q + 4 + 3 = 6 * (q + 1) + 1 by omega,
            show (6 * q + 4) / 6 = q by omega,
            show (6 * q + 4) % 6 = 4 by omega,
            show (6 * (q + 1) + 1) / 6 = q + 1 by omega,
            show (6 * (q + 1) + 1) % 6 = 1 by omega];
            rw [show (6 * (q + 1) + 1 + 1) * (6 * (q + 1) + 1 + 1) / 4 = 9 * q * q + 24 * q + 16 by
            have hq_ := show (6 * (q + 1) + 1 + 1) * (6 * (q + 1) + 1 + 1) =
              4 * (9 * q * q + 24 * q + 16) + 0 by ring
            omega]; simp only; ring
          · rw [show 6 * q + 5 + 3 = 6 * (q + 1) + 2 by omega,
            show (6 * q + 5) / 6 = q by omega,
            show (6 * q + 5) % 6 = 5 by omega,
            show (6 * (q + 1) + 2) / 6 = q + 1 by omega,
            show (6 * (q + 1) + 2) % 6 = 2 by omega];
            rw [show (6 * (q + 1) + 2 + 1) * (6 * (q + 1) + 2 + 1) / 4 = 9 * q * q + 27 * q + 20 by
            have hq_ := show (6 * (q + 1) + 2 + 1) * (6 * (q + 1) + 2 + 1) =
              4 * (9 * q * q + 27 * q + 20) + 1 by ring
            omega]; simp only; ring
        omega

theorem H_eq_Hrec (n : ℕ) : H n = Hrec n := by
  unfold Hrec
  have hh : addWeight id 1 = h2 := funext h2_eq_addWeight
  rw [hh]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [addWeight, H, Hnum, poly3]
    | succ k =>
      rw [addWeight_succ _ 2 k (by decide)]
      by_cases hlt : k + 1 < 2
      · rw [ite_eq_left hlt]; have : k = 0 := by omega
        subst this; simp [H, Hnum, h2, poly3]
      · rw [ite_eq_right hlt, ← ih (k + 1 - 2) (by omega)]
        set m := k + 1 - 2
        have hkm : k + 1 = m + 2 := by omega
        rw [hkm]; clear hkm hlt ih
        have h6 : 6 * H (m + 2) = 6 * (h2 (m + 2) + H m) := by
          rw [Nat.mul_add, H, H, Nat.mul_div_cancel' (Hnum_dvd _), Nat.mul_div_cancel' (Hnum_dvd _)]
          have hmod : m % 2 < 2 := Nat.mod_lt m (by decide)
          set q := m / 2
          have hm_eq : m = 2 * q + m % 2 := by omega
          rw [hm_eq]; unfold Hnum poly3 h2
          interval_cases h : m % 2
          · rw [show 2 * q + 0 + 2 = 2 * (q + 1) + 0 by omega,
            show (2 * q + 0) / 2 = q by omega,
            show (2 * q + 0) % 2 = 0 by omega,
            show (2 * (q + 1) + 0) / 2 = q + 1 by omega,
            show (2 * (q + 1) + 0) % 2 = 0 by omega];
            rw [show (2 * (q + 1) + 0) * (2 * (q + 1) + 0 + 1) / 2 = 2 * q * q + 5 * q + 3 by
            have hq_ := show (2 * (q + 1) + 0) * (2 * (q + 1) + 0 + 1) =
              2 * (2 * q * q + 5 * q + 3) by ring
            omega]; simp only; ring
          · rw [show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega,
            show (2 * q + 1) / 2 = q by omega,
            show (2 * q + 1) % 2 = 1 by omega,
            show (2 * (q + 1) + 1) / 2 = q + 1 by omega,
            show (2 * (q + 1) + 1) % 2 = 1 by omega];
            rw [show (2 * (q + 1) + 1) * (2 * (q + 1) + 1 + 1) / 2 = 2 * q * q + 7 * q + 6 by
            have hq_ := show (2 * (q + 1) + 1) * (2 * (q + 1) + 1 + 1) =
              2 * (2 * q * q + 7 * q + 6) by ring
            omega]; simp only; ring
        omega

theorem G_eq_Grec (n : ℕ) : G n = Grec n := by
  unfold Grec
  have hg : addWeight (fun k => (k + 2) / 3) 4 = g2 := funext g2_eq_addWeight
  rw [hg]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [addWeight, G, Gcoeffs, poly3]
    | succ k =>
      rw [addWeight_succ _ 8 k (by decide)]
      by_cases hlt : k + 1 < 8
      · rw [ite_eq_left hlt]; have : k < 7 := by omega
        interval_cases k <;> simp [G, Gcoeffs, g2, g2coeffs, poly3]
      · rw [ite_eq_right hlt, ← ih (k + 1 - 8) (by omega)]
        set m := k + 1 - 8
        have hkm : k + 1 = m + 8 := by omega
        rw [hkm]; clear hkm hlt ih
        have hmod : m % 24 < 24 := Nat.mod_lt m (by decide)
        set q := m / 24
        have hm_eq : m = 24 * q + m % 24 := by omega
        rw [hm_eq]; unfold G Gcoeffs g2 g2coeffs poly3
        interval_cases h : m % 24
        · rw [show 24 * q + 0 + 8 = 24 * (q + 0) + 8 by omega,
          show (24 * q + 0) / 24 = q by omega,
          show (24 * q + 0) % 24 = 0 by omega,
          show (24 * (q + 0) + 8) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 8) % 24 = 8 by omega,
          show (24 * (q + 0) + 8) / 12 = 2 * q + 0 by omega,
          show (24 * (q + 0) + 8) % 12 = 8 by omega];
          simp only; ring
        · rw [show 24 * q + 1 + 8 = 24 * (q + 0) + 9 by omega,
          show (24 * q + 1) / 24 = q by omega,
          show (24 * q + 1) % 24 = 1 by omega,
          show (24 * (q + 0) + 9) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 9) % 24 = 9 by omega,
          show (24 * (q + 0) + 9) / 12 = 2 * q + 0 by omega,
          show (24 * (q + 0) + 9) % 12 = 9 by omega];
          simp only; ring
        · rw [show 24 * q + 2 + 8 = 24 * (q + 0) + 10 by omega,
          show (24 * q + 2) / 24 = q by omega,
          show (24 * q + 2) % 24 = 2 by omega,
          show (24 * (q + 0) + 10) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 10) % 24 = 10 by omega,
          show (24 * (q + 0) + 10) / 12 = 2 * q + 0 by omega,
          show (24 * (q + 0) + 10) % 12 = 10 by omega];
          simp only; ring
        · rw [show 24 * q + 3 + 8 = 24 * (q + 0) + 11 by omega,
          show (24 * q + 3) / 24 = q by omega,
          show (24 * q + 3) % 24 = 3 by omega,
          show (24 * (q + 0) + 11) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 11) % 24 = 11 by omega,
          show (24 * (q + 0) + 11) / 12 = 2 * q + 0 by omega,
          show (24 * (q + 0) + 11) % 12 = 11 by omega];
          simp only; ring
        · rw [show 24 * q + 4 + 8 = 24 * (q + 0) + 12 by omega,
          show (24 * q + 4) / 24 = q by omega,
          show (24 * q + 4) % 24 = 4 by omega,
          show (24 * (q + 0) + 12) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 12) % 24 = 12 by omega,
          show (24 * (q + 0) + 12) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 12) % 12 = 0 by omega];
          simp only; ring
        · rw [show 24 * q + 5 + 8 = 24 * (q + 0) + 13 by omega,
          show (24 * q + 5) / 24 = q by omega,
          show (24 * q + 5) % 24 = 5 by omega,
          show (24 * (q + 0) + 13) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 13) % 24 = 13 by omega,
          show (24 * (q + 0) + 13) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 13) % 12 = 1 by omega];
          simp only; ring
        · rw [show 24 * q + 6 + 8 = 24 * (q + 0) + 14 by omega,
          show (24 * q + 6) / 24 = q by omega,
          show (24 * q + 6) % 24 = 6 by omega,
          show (24 * (q + 0) + 14) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 14) % 24 = 14 by omega,
          show (24 * (q + 0) + 14) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 14) % 12 = 2 by omega];
          simp only; ring
        · rw [show 24 * q + 7 + 8 = 24 * (q + 0) + 15 by omega,
          show (24 * q + 7) / 24 = q by omega,
          show (24 * q + 7) % 24 = 7 by omega,
          show (24 * (q + 0) + 15) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 15) % 24 = 15 by omega,
          show (24 * (q + 0) + 15) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 15) % 12 = 3 by omega];
          simp only; ring
        · rw [show 24 * q + 8 + 8 = 24 * (q + 0) + 16 by omega,
          show (24 * q + 8) / 24 = q by omega,
          show (24 * q + 8) % 24 = 8 by omega,
          show (24 * (q + 0) + 16) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 16) % 24 = 16 by omega,
          show (24 * (q + 0) + 16) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 16) % 12 = 4 by omega];
          simp only; ring
        · rw [show 24 * q + 9 + 8 = 24 * (q + 0) + 17 by omega,
          show (24 * q + 9) / 24 = q by omega,
          show (24 * q + 9) % 24 = 9 by omega,
          show (24 * (q + 0) + 17) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 17) % 24 = 17 by omega,
          show (24 * (q + 0) + 17) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 17) % 12 = 5 by omega];
          simp only; ring
        · rw [show 24 * q + 10 + 8 = 24 * (q + 0) + 18 by omega,
          show (24 * q + 10) / 24 = q by omega,
          show (24 * q + 10) % 24 = 10 by omega,
          show (24 * (q + 0) + 18) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 18) % 24 = 18 by omega,
          show (24 * (q + 0) + 18) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 18) % 12 = 6 by omega];
          simp only; ring
        · rw [show 24 * q + 11 + 8 = 24 * (q + 0) + 19 by omega,
          show (24 * q + 11) / 24 = q by omega,
          show (24 * q + 11) % 24 = 11 by omega,
          show (24 * (q + 0) + 19) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 19) % 24 = 19 by omega,
          show (24 * (q + 0) + 19) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 19) % 12 = 7 by omega];
          simp only; ring
        · rw [show 24 * q + 12 + 8 = 24 * (q + 0) + 20 by omega,
          show (24 * q + 12) / 24 = q by omega,
          show (24 * q + 12) % 24 = 12 by omega,
          show (24 * (q + 0) + 20) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 20) % 24 = 20 by omega,
          show (24 * (q + 0) + 20) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 20) % 12 = 8 by omega];
          simp only; ring
        · rw [show 24 * q + 13 + 8 = 24 * (q + 0) + 21 by omega,
          show (24 * q + 13) / 24 = q by omega,
          show (24 * q + 13) % 24 = 13 by omega,
          show (24 * (q + 0) + 21) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 21) % 24 = 21 by omega,
          show (24 * (q + 0) + 21) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 21) % 12 = 9 by omega];
          simp only; ring
        · rw [show 24 * q + 14 + 8 = 24 * (q + 0) + 22 by omega,
          show (24 * q + 14) / 24 = q by omega,
          show (24 * q + 14) % 24 = 14 by omega,
          show (24 * (q + 0) + 22) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 22) % 24 = 22 by omega,
          show (24 * (q + 0) + 22) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 22) % 12 = 10 by omega];
          simp only; ring
        · rw [show 24 * q + 15 + 8 = 24 * (q + 0) + 23 by omega,
          show (24 * q + 15) / 24 = q by omega,
          show (24 * q + 15) % 24 = 15 by omega,
          show (24 * (q + 0) + 23) / 24 = q + 0 by omega,
          show (24 * (q + 0) + 23) % 24 = 23 by omega,
          show (24 * (q + 0) + 23) / 12 = 2 * q + 1 by omega,
          show (24 * (q + 0) + 23) % 12 = 11 by omega];
          simp only; ring
        · rw [show 24 * q + 16 + 8 = 24 * (q + 1) + 0 by omega,
          show (24 * q + 16) / 24 = q by omega,
          show (24 * q + 16) % 24 = 16 by omega,
          show (24 * (q + 1) + 0) / 24 = q + 1 by omega,
          show (24 * (q + 1) + 0) % 24 = 0 by omega,
          show (24 * (q + 1) + 0) / 12 = 2 * q + 2 by omega,
          show (24 * (q + 1) + 0) % 12 = 0 by omega];
          simp only; ring
        · rw [show 24 * q + 17 + 8 = 24 * (q + 1) + 1 by omega,
          show (24 * q + 17) / 24 = q by omega,
          show (24 * q + 17) % 24 = 17 by omega,
          show (24 * (q + 1) + 1) / 24 = q + 1 by omega,
          show (24 * (q + 1) + 1) % 24 = 1 by omega,
          show (24 * (q + 1) + 1) / 12 = 2 * q + 2 by omega,
          show (24 * (q + 1) + 1) % 12 = 1 by omega];
          simp only; ring
        · rw [show 24 * q + 18 + 8 = 24 * (q + 1) + 2 by omega,
          show (24 * q + 18) / 24 = q by omega,
          show (24 * q + 18) % 24 = 18 by omega,
          show (24 * (q + 1) + 2) / 24 = q + 1 by omega,
          show (24 * (q + 1) + 2) % 24 = 2 by omega,
          show (24 * (q + 1) + 2) / 12 = 2 * q + 2 by omega,
          show (24 * (q + 1) + 2) % 12 = 2 by omega];
          simp only; ring
        · rw [show 24 * q + 19 + 8 = 24 * (q + 1) + 3 by omega,
          show (24 * q + 19) / 24 = q by omega,
          show (24 * q + 19) % 24 = 19 by omega,
          show (24 * (q + 1) + 3) / 24 = q + 1 by omega,
          show (24 * (q + 1) + 3) % 24 = 3 by omega,
          show (24 * (q + 1) + 3) / 12 = 2 * q + 2 by omega,
          show (24 * (q + 1) + 3) % 12 = 3 by omega];
          simp only; ring
        · rw [show 24 * q + 20 + 8 = 24 * (q + 1) + 4 by omega,
          show (24 * q + 20) / 24 = q by omega,
          show (24 * q + 20) % 24 = 20 by omega,
          show (24 * (q + 1) + 4) / 24 = q + 1 by omega,
          show (24 * (q + 1) + 4) % 24 = 4 by omega,
          show (24 * (q + 1) + 4) / 12 = 2 * q + 2 by omega,
          show (24 * (q + 1) + 4) % 12 = 4 by omega];
          simp only; ring
        · rw [show 24 * q + 21 + 8 = 24 * (q + 1) + 5 by omega,
          show (24 * q + 21) / 24 = q by omega,
          show (24 * q + 21) % 24 = 21 by omega,
          show (24 * (q + 1) + 5) / 24 = q + 1 by omega,
          show (24 * (q + 1) + 5) % 24 = 5 by omega,
          show (24 * (q + 1) + 5) / 12 = 2 * q + 2 by omega,
          show (24 * (q + 1) + 5) % 12 = 5 by omega];
          simp only; ring
        · rw [show 24 * q + 22 + 8 = 24 * (q + 1) + 6 by omega,
          show (24 * q + 22) / 24 = q by omega,
          show (24 * q + 22) % 24 = 22 by omega,
          show (24 * (q + 1) + 6) / 24 = q + 1 by omega,
          show (24 * (q + 1) + 6) % 24 = 6 by omega,
          show (24 * (q + 1) + 6) / 12 = 2 * q + 2 by omega,
          show (24 * (q + 1) + 6) % 12 = 6 by omega];
          simp only; ring
        · rw [show 24 * q + 23 + 8 = 24 * (q + 1) + 7 by omega,
          show (24 * q + 23) / 24 = q by omega,
          show (24 * q + 23) % 24 = 23 by omega,
          show (24 * (q + 1) + 7) / 24 = q + 1 by omega,
          show (24 * (q + 1) + 7) % 24 = 7 by omega,
          show (24 * (q + 1) + 7) / 12 = 2 * q + 2 by omega,
          show (24 * (q + 1) + 7) % 12 = 7 by omega];
          simp only; ring

theorem P_eq_sum (n : ℕ) : P n = ∑ k ∈ range n, F k := by
  induction n with
  | zero => simp [P, Pnum]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    have h2 : 2 * P (n + 1) = 2 * (P n + F n) := by
      rw [Nat.mul_add, P, P, F, Nat.mul_div_cancel' (Pnum_even _),
        Nat.mul_div_cancel' (Pnum_even _), Nat.mul_div_cancel' (Fnum_even _)]
      have hmod : n % 6 < 6 := Nat.mod_lt n (by decide)
      set q := n / 6
      have hn_eq : n = 6 * q + n % 6 := by omega
      rw [hn_eq]; unfold Pnum Fnum poly3
      interval_cases h : n % 6
      · rw [show 6 * q + 0 + 1 = 6 * (q + 0) + 1 by omega,
        show (6 * q + 0) / 6 = q by omega,
        show (6 * q + 0) % 6 = 0 by omega,
        show (6 * (q + 0) + 1) / 6 = q + 0 by omega,
        show (6 * (q + 0) + 1) % 6 = 1 by omega];
        simp only; ring
      · rw [show 6 * q + 1 + 1 = 6 * (q + 0) + 2 by omega,
        show (6 * q + 1) / 6 = q by omega,
        show (6 * q + 1) % 6 = 1 by omega,
        show (6 * (q + 0) + 2) / 6 = q + 0 by omega,
        show (6 * (q + 0) + 2) % 6 = 2 by omega];
        simp only; ring
      · rw [show 6 * q + 2 + 1 = 6 * (q + 0) + 3 by omega,
        show (6 * q + 2) / 6 = q by omega,
        show (6 * q + 2) % 6 = 2 by omega,
        show (6 * (q + 0) + 3) / 6 = q + 0 by omega,
        show (6 * (q + 0) + 3) % 6 = 3 by omega];
        simp only; ring
      · rw [show 6 * q + 3 + 1 = 6 * (q + 0) + 4 by omega,
        show (6 * q + 3) / 6 = q by omega,
        show (6 * q + 3) % 6 = 3 by omega,
        show (6 * (q + 0) + 4) / 6 = q + 0 by omega,
        show (6 * (q + 0) + 4) % 6 = 4 by omega];
        simp only; ring
      · rw [show 6 * q + 4 + 1 = 6 * (q + 0) + 5 by omega,
        show (6 * q + 4) / 6 = q by omega,
        show (6 * q + 4) % 6 = 4 by omega,
        show (6 * (q + 0) + 5) / 6 = q + 0 by omega,
        show (6 * (q + 0) + 5) % 6 = 5 by omega];
        simp only; ring
      · rw [show 6 * q + 5 + 1 = 6 * (q + 1) + 0 by omega,
        show (6 * q + 5) / 6 = q by omega,
        show (6 * q + 5) % 6 = 5 by omega,
        show (6 * (q + 1) + 0) / 6 = q + 1 by omega,
        show (6 * (q + 1) + 0) % 6 = 0 by omega];
        simp only; ring
    omega

/-- Exact `Finset` cardinality interpretation of `addWeight`, hence `F`, `H`, `G`. -/
theorem addWeight_eq_sum (f : ℕ → ℕ) (hf0 : f 0 = 0) (w n : ℕ) (hw : 0 < w) :
    addWeight f w n = ∑ c ∈ range (n / w + 1), f (n - w * c) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [addWeight, hf0]
    | succ k =>
      rw [addWeight_succ _ w k hw]
      by_cases hlt : k + 1 < w
      · rw [ite_eq_left hlt, Nat.div_eq_of_lt hlt]; simp
      · rw [ite_eq_right hlt, ih (k + 1 - w) (by omega)]
        have hd : (k + 1) / w = (k + 1 - w) / w + 1 := by
          conv_lhs => rw [show k + 1 = (k + 1 - w) + w by omega]
          exact Nat.add_div_right _ hw
        rw [hd]
        conv_rhs => rw [sum_range_succ']
        rw [Nat.add_comm]
        simp only [Nat.mul_zero, Nat.sub_zero]
        congr 1
        exact sum_congr rfl fun c _ => congrArg f (by ring_nf; omega)

theorem F_eq_card (n : ℕ) :
    F n = ((range n ×ˢ range n ×ˢ range n).filter fun x =>
      x.1 + 2 * x.2.1 + 3 * x.2.2 < n).card := by
  rw [F_eq_Frec]; unfold Frec
  rw [addWeight_eq_sum (addWeight id 2) (by simp [addWeight]) 3 n (by decide)]
  have hinner : ∀ m : ℕ, m ≤ n → addWeight id 2 m =
      ((range n ×ˢ range n).filter fun y => y.1 + 2 * y.2 < m).card := by
    intro m hm; rw [addWeight_eq_sum id rfl 2 m (by decide)]
    have : ∀ b ∈ range (m / 2 + 1), id (m - 2 * b) =
        ((range n).filter fun a => a + 2 * b < m).card := by
      intro b _; have : ((range n).filter fun a => a + 2 * b < m) = range (m - 2 * b) := by
        ext a; simp only [mem_filter, mem_range]; omega
      rw [this, card_range]; rfl
    rw [sum_congr rfl this, ← card_sigma]
    refine card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · rintro ⟨b, a⟩ h; simp only [mem_sigma, mem_filter, mem_range, mem_product] at h ⊢; omega
    · rintro ⟨b1, a1⟩ _ ⟨b2, a2⟩ _ h; cases h; rfl
    · rintro ⟨a, b⟩ h; simp only [mem_filter, mem_product, mem_range] at h
      refine ⟨⟨b, a⟩, ?_, rfl⟩; simp only [mem_sigma, mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)),
        h.1.1, h.2⟩
  rw [sum_congr rfl (fun c _ => hinner (n - 3 * c) (Nat.sub_le _ _)), ← card_sigma]
  refine card_bij (fun x _ => (x.2.1, x.2.2, x.1)) ?_ ?_ ?_
  · rintro ⟨c, a, b⟩ h; simp only [mem_sigma, mem_filter, mem_range, mem_product] at h ⊢; omega
  · rintro ⟨c1, a1, b1⟩ _ ⟨c2, a2, b2⟩ _ h; cases h; rfl
  · rintro ⟨a, b, c⟩ h; simp only [mem_filter, mem_product, mem_range] at h
    refine ⟨⟨c, a, b⟩, ?_, rfl⟩; simp only [mem_sigma, mem_filter, mem_range, mem_product]
    exact ⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by omega)),
      ⟨h.1.1, h.1.2.1⟩, by omega⟩

theorem H_eq_card (n : ℕ) :
    H n = ((range n ×ˢ range n ×ˢ range n).filter fun x =>
      x.1 + x.2.1 + 2 * x.2.2 < n).card := by
  rw [H_eq_Hrec]; unfold Hrec
  rw [addWeight_eq_sum (addWeight id 1) (by simp [addWeight]) 2 n (by decide)]
  have hinner : ∀ m : ℕ, m ≤ n → addWeight id 1 m =
      ((range n ×ˢ range n).filter fun y => y.1 + y.2 < m).card := by
    intro m hm; rw [addWeight_eq_sum id rfl 1 m (by decide)]
    have : ∀ b ∈ range (m / 1 + 1), id (m - 1 * b) =
        ((range n).filter fun a => a + b < m).card := by
      intro b _; have : ((range n).filter fun a => a + b < m) = range (m - 1 * b) := by
        ext a; simp only [mem_filter, mem_range]; omega
      rw [this, card_range]; rfl
    rw [sum_congr rfl this, ← card_sigma]
    refine card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · rintro ⟨b, a⟩ h; simp only [mem_sigma, mem_filter, mem_range, mem_product] at h ⊢; omega
    · rintro ⟨b1, a1⟩ _ ⟨b2, a2⟩ _ h; cases h; rfl
    · rintro ⟨a, b⟩ h; simp only [mem_filter, mem_product, mem_range] at h
      refine ⟨⟨b, a⟩, ?_, rfl⟩; simp only [mem_sigma, mem_filter, mem_range]
      exact ⟨by simp; omega, h.1.1, h.2⟩
  rw [sum_congr rfl (fun c _ => hinner (n - 2 * c) (Nat.sub_le _ _)), ← card_sigma]
  refine card_bij (fun x _ => (x.2.1, x.2.2, x.1)) ?_ ?_ ?_
  · rintro ⟨c, a, b⟩ h; simp only [mem_sigma, mem_filter, mem_range, mem_product] at h ⊢; omega
  · rintro ⟨c1, a1, b1⟩ _ ⟨c2, a2, b2⟩ _ h; cases h; rfl
  · rintro ⟨a, b, c⟩ h; simp only [mem_filter, mem_product, mem_range] at h
    refine ⟨⟨c, a, b⟩, ?_, rfl⟩; simp only [mem_sigma, mem_filter, mem_range, mem_product]
    exact ⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)),
      ⟨h.1.1, h.1.2.1⟩, by omega⟩

theorem G_eq_card (n : ℕ) :
    G n = ((range n ×ˢ range n ×ˢ range n).filter fun x =>
      3 * x.1 + 4 * x.2.1 + 8 * x.2.2 < n).card := by
  rw [G_eq_Grec]; unfold Grec
  rw [addWeight_eq_sum (addWeight (fun k => (k + 2) / 3) 4) (by simp [addWeight]) 8 n (by decide)]
  have hinner : ∀ m : ℕ, m ≤ n → addWeight (fun k => (k + 2) / 3) 4 m =
      ((range n ×ˢ range n).filter fun y => 3 * y.1 + 4 * y.2 < m).card := by
    intro m hm; rw [addWeight_eq_sum (fun k => (k + 2) / 3) (by decide) 4 m (by decide)]
    have : ∀ b ∈ range (m / 4 + 1), (m - 4 * b + 2) / 3 =
        ((range n).filter fun a => 3 * a + 4 * b < m).card := by
      intro b _
      have : ((range n).filter fun a => 3 * a + 4 * b < m) = range ((m - 4 * b + 2) / 3) := by
        ext a; simp only [mem_filter, mem_range]; omega
      rw [this, card_range]
    rw [sum_congr rfl this, ← card_sigma]
    refine card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · rintro ⟨b, a⟩ h; simp only [mem_sigma, mem_filter, mem_range, mem_product] at h ⊢; omega
    · rintro ⟨b1, a1⟩ _ ⟨b2, a2⟩ _ h; cases h; rfl
    · rintro ⟨a, b⟩ h; simp only [mem_filter, mem_product, mem_range] at h
      refine ⟨⟨b, a⟩, ?_, rfl⟩; simp only [mem_sigma, mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by omega)), h.1.1, h.2⟩
  rw [sum_congr rfl (fun c _ => hinner (n - 8 * c) (Nat.sub_le _ _)), ← card_sigma]
  refine card_bij (fun x _ => (x.2.1, x.2.2, x.1)) ?_ ?_ ?_
  · rintro ⟨c, a, b⟩ h; simp only [mem_sigma, mem_filter, mem_range, mem_product] at h ⊢; omega
  · rintro ⟨c1, a1, b1⟩ _ ⟨c2, a2, b2⟩ _ h; cases h; rfl
  · rintro ⟨a, b, c⟩ h; simp only [mem_filter, mem_product, mem_range] at h
    refine ⟨⟨c, a, b⟩, ?_, rfl⟩; simp only [mem_sigma, mem_filter, mem_range, mem_product]
    exact ⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by omega)),
      ⟨h.1.1, h.1.2.1⟩, by omega⟩
#print axioms sumPow4_eq
#print axioms wsumPoly3Z_eq
#print axioms strideWsumNumZ_eq
#print axioms Fsum_eq_sum
#print axioms Hsum_eq_sum
#print axioms Gsum_eq_sum
#print axioms FwsumZ_eq_sum
#print axioms F_eq_card
#print axioms H_eq_card
#print axioms G_eq_card
#print axioms P_eq_sum
end ProximityGap.TiltedHilbertQuasi
