/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Harmonic quartic involution and logarithmic-support bounds
(`quarter-list-harmonic-logarithm.md`)

Standalone Mathlib-only formalization of the harmonic quartic Hessian/discriminant covariance
identities, the projective involution algebra and fixed-point derivative `-1`, and the
`538,320,914`-error parameter checks from
`docs/research/proximity-gap/quarter-list-harmonic-logarithm.md`
(`scripts/probes/probe_quarter_harmonic_logarithm.py`):

1. **`harmonic_quartic_normal_form_hessian`:** for the canonical harmonic quartic
   `B(Y) = (Y - r1)^4 - t * (Y - r2)^4` over any `CommRing R`, verifies `J(B) = 0`,
   `I_0(B) = -12 t (r1 - r2)^4`, `4 I_0(B)^3 - J(B)^2 = 4 I_0(B)^3`, the Hessian factorization
   `4 B B_YY - 3 B_Y^2 = C Q^2` with `Q = (Y - r1)(Y - r2)` and `C = -48 t (r1 - r2)^2`, and
   the covariance identity `C * disc(Q) = 4 I_0(B)`.
2. **`harmonic_involution_comm_and_fixed`:** for `phi(Y) = -(q1 Y + 2 q0) / (2 q2 Y + q1)` with
   `disc(Q) = q1^2 - 4 q0 q2 != 0` over any field `K`, proves:
   - the `2x2` coefficient matrix `M = [[-q1, -2 q0], [2 q2, q1]]` has trace `0`, determinant
     `-disc(Q)`, and `M^2 = disc(Q) * I`;
   - `phi(phi(Y)) = Y` whenever `2 q2 Y + q1 != 0`;
   - at every fixed point `c` (`q2 c^2 + q1 c + q0 = 0`, `2 q2 c + q1 != 0`), `phi(c) = c` and
     the formal derivative of `phi` at `c` equals `-1`.
3. **`harmonic_good_site_count`:** proves the bad-site bound from `I_0` vanishing
   (`i(o) - 1_{o != 3} >= o - 2` for `o in {0..6}`) and the symmetry inequality reduction
   `a >= t - b -> 3 (n - b) + 3 (t - b) > D + 12 d + 6 l -> 3 (n - b - a) > D + 6 (2 d + l - a)`.
4. **`harmonic_log_params_538320914`:** exact checks at `n = 2^30`, `d = n/4 - 1`,
   `t = 2 d - 1,450,000`, closed radius `n - t = 538,320,914`, `L = 250,000`, `b0 = 13`,
   `M = n + 1 - L - b0 = 1,073,491,812`, and `8 * 113,875,580 + 8 = 911,004,648 < M - 1`.

This file does NOT formalize scalarization, the 22-subinterval `r = 230,000,000` quotient
certificate, the logarithmic derivative differential-equation argument, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterListHarmonicLogarithm

/-! ### 1. Harmonic quartic normal form: `J = 0`, Hessian factorization, `C disc(Q) = 4 I_0` -/

def invI {R : Type*} [CommRing R] (b0 b1 b2 b3 b4 : R) : R :=
  12 * b4 * b0 - 3 * b3 * b1 + b2 ^ 2

def invJ {R : Type*} [CommRing R] (b0 b1 b2 b3 b4 : R) : R :=
  72 * b4 * b2 * b0 + 9 * b3 * b2 * b1 - 27 * b4 * b1 ^ 2 - 27 * b3 ^ 2 * b0 - 2 * b2 ^ 3

theorem harmonic_quartic_normal_form_hessian {R : Type*} [CommRing R] (r1 r2 t Y : R) :
    let b0 := r1 ^ 4 - t * r2 ^ 4
    let b1 := -4 * r1 ^ 3 + 4 * t * r2 ^ 3
    let b2 := 6 * r1 ^ 2 - 6 * t * r2 ^ 2
    let b3 := -4 * r1 + 4 * t * r2
    let b4 := 1 - t
    let B := b0 + b1 * Y + b2 * Y ^ 2 + b3 * Y ^ 3 + b4 * Y ^ 4
    let By := b1 + 2 * b2 * Y + 3 * b3 * Y ^ 2 + 4 * b4 * Y ^ 3
    let Byy := 2 * b2 + 6 * b3 * Y + 12 * b4 * Y ^ 2
    let q0 := r1 * r2
    let q1 := -(r1 + r2)
    let q2 := (1 : R)
    let Q := q2 * Y ^ 2 + q1 * Y + q0
    let C := -48 * t * (r1 - r2) ^ 2
    invJ b0 b1 b2 b3 b4 = 0 ∧
    invI b0 b1 b2 b3 b4 = -12 * t * (r1 - r2) ^ 4 ∧
    4 * (invI b0 b1 b2 b3 b4) ^ 3 - (invJ b0 b1 b2 b3 b4) ^ 2 =
      4 * (invI b0 b1 b2 b3 b4) ^ 3 ∧
    4 * B * Byy - 3 * By ^ 2 = C * Q ^ 2 ∧
    C * (q1 ^ 2 - 4 * q0 * q2) = 4 * invI b0 b1 b2 b3 b4 := by
  dsimp only
  unfold invI invJ
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-! ### 2. Projective involution matrix, self-inverse, and fixed-point derivative `-1` -/

theorem harmonic_involution_comm_and_fixed {K : Type*} [Field K] (q0 q1 q2 : K) :
    let Δ := q1 ^ 2 - 4 * q0 * q2
    ((-q1) + q1 = 0 ∧
      (-q1) * q1 - (-2 * q0) * (2 * q2) = -Δ ∧
      (-q1) * (-q1) + (-2 * q0) * (2 * q2) = Δ ∧
      (-q1) * (-2 * q0) + (-2 * q0) * q1 = 0 ∧
      (2 * q2) * (-q1) + q1 * (2 * q2) = 0 ∧
      (2 * q2) * (-2 * q0) + q1 * q1 = Δ) ∧
    (Δ ≠ 0 → ∀ Y : K,
      let d1 := 2 * q2 * Y + q1
      let phiY := -(q1 * Y + 2 * q0) / d1
      d1 ≠ 0 →
        2 * q2 * phiY + q1 ≠ 0 ∧
        -(q1 * phiY + 2 * q0) / (2 * q2 * phiY + q1) = Y) ∧
    (∀ c : K, q2 * c ^ 2 + q1 * c + q0 = 0 → 2 * q2 * c + q1 ≠ 0 →
      -(q1 * c + 2 * q0) / (2 * q2 * c + q1) = c ∧
      -(q1 * (2 * q2 * c + q1) - 2 * q2 * (q1 * c + 2 * q0)) /
          (2 * q2 * c + q1) ^ 2 = -1) := by
  dsimp only
  refine ⟨⟨by ring, by ring, by ring, by ring, by ring, by ring⟩, ?_, ?_⟩
  · intro hΔ Y hden
    have hnum : 2 * q2 * (-(q1 * Y + 2 * q0) / (2 * q2 * Y + q1)) + q1 =
        (q1 ^ 2 - 4 * q0 * q2) / (2 * q2 * Y + q1) := by
      field_simp [hden]; ring
    have hden2 : 2 * q2 * (-(q1 * Y + 2 * q0) / (2 * q2 * Y + q1)) + q1 ≠ 0 := by
      rw [hnum]; exact div_ne_zero hΔ hden
    refine ⟨hden2, ?_⟩
    have hnum1 : -(q1 * (-(q1 * Y + 2 * q0) / (2 * q2 * Y + q1)) + 2 * q0) =
        Y * (q1 ^ 2 - 4 * q0 * q2) / (2 * q2 * Y + q1) := by
      rw [eq_div_iff hden]
      have hmul : (-(q1 * Y + 2 * q0) / (2 * q2 * Y + q1)) * (2 * q2 * Y + q1) =
          -(q1 * Y + 2 * q0) := div_mul_cancel₀ _ hden
      linear_combination -q1 * hmul
    rw [div_eq_iff hden2, hnum, hnum1, mul_div_assoc]
  · intro c hroot hden
    constructor
    · rw [div_eq_iff hden]
      linear_combination -2 * hroot
    · rw [div_eq_iff (pow_ne_zero 2 hden)]
      linear_combination 4 * q2 * hroot

/-! ### 3. Order-three site inequality and symmetry reduction -/

def iOrder (o : ℕ) : ℤ :=
  match o with
  | 0 | 1 => 0
  | 2 | 3 => 1
  | 4 => 3
  | 5 => 4
  | _ => 6

theorem harmonic_good_site_count :
    (∀ o : ℕ, o ≤ 6 → (o : ℤ) - 2 ≤ iOrder o - (if o = 3 then 0 else 1)) ∧
    (∀ n b a t D d l : ℤ,
      t - b ≤ a →
      D + 12 * d + 6 * l < 3 * (n - b) + 3 * (t - b) →
      D + 6 * (2 * d + l - a) < 3 * (n - b - a)) := by
  constructor
  · intro o ho; interval_cases o <;> norm_num [iOrder]
  · intro n b a t D d l ha hsym; linarith

/-! ### 4. Exact parameter checks at `538,320,914` safe errors -/

theorem harmonic_log_params_538320914 :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 4 - 1
    let t : ℕ := 2 * d - 1450000
    let L : ℕ := 250000
    let b0 : ℕ := 13
    let M : ℕ := n + 1 - L - b0
    n - t = 538320914 ∧
    b0 = (7 * t - 1) / (d - 1) ∧
    M = 1073491812 ∧
    8 * 113875580 + 8 = 911004648 ∧
    911004648 < M - 1 ∧
    5 * d - 1 < 5 * d + 58000000 ∧
    5 * d + 58000000 < 7 * t := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterListHarmonicLogarithm
