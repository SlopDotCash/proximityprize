/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A linear MCA count at quarter rate by removing the moving center
(`quarter-linear-mca-occupancy.md`)

Standalone Mathlib-only formalization of the Hessian quadratic involution, the section-3
discriminant affine relation and good-hit collapse, the order-not-three indicator bound, and
the exact `2^94` coefficient and threshold checks from
`docs/research/proximity-gap/quarter-linear-mca-occupancy.md`
(`scripts/probes/probe_quarter_mca_occupancy.py`):

1. **`quadratic_involution_and_shift`:** over any field `K` (`2 != 0`), for
   `Q(Y) = q2 Y^2 + q1 Y + q0` (`q2 != 0`) and `phi(Y) = -(q1 Y + 2 q0) / (2 q2 Y + q1)` with
   `2 q2 Y + q1 != 0` and `Δ = q1^2 - 4 q2 q0`, proves:
   - `Q(phi(Y)) = -Δ Q(Y) / (2 q2 Y + q1)^2`,
   - `Δ != 0 → phi(phi(Y)) = Y`,
   - `Δ = 0 → phi(Y) = -q1 / (2 q2)`.
2. **`discriminant_affine_relation`:** over any commutative ring `R`, from
   `U J0 - 4 L0^2 N0^2 = D* s0` and `U J1 - (8 L0 L1 N0^2 + 8 L0^2 N0 N1) = D* s1`, with
   `P = 2 L0^2 J0` and `Q* = L0^2 J1 - 2 L0 L1 J0`, proves
   `4 N0 (P N1 - Q* N0) = D* (s0 J1 - s1 J0)` and `IsCoprime D* (4 N0) → D* ∣ (P N1 - Q* N0)`.
3. **`good_hit_affine_collapse`:** over any field `K`, given `P N1 - Q* N0 = D* T0`, `D* != 0`,
   and `P + z Q* != 0`, proves `(P ((N0 + z N1) / D*) - z T0) / (P + z Q*) = N0 / D*`.
4. **`order_neq_three_indicator`:** for every integer `o`, proves
   `(if o = 3 then 0 else 1) <= max 0 (o^2 - o - 1) + 10 - 5 o`.
5. **`quarter_mca_occupancy_params`:** verifies `s = 499999998 / 10^9`, `n = 2^30`,
   `s n <= n - 536,870,914 = 536,870,910`, `2 u + 1 / (10^9 - 19^2) < eta` for the fixed list,
   the `H1 = 2^80` bounded-height surplus inequality, `d0 = 3 H0 * 19^2`, `C_del = 80 d0 + H0`,
   `C_harm = H0 + 34 d0 + 1 + 2 * 10^9 + 15 < 2 d0 H1 / H0`, and the exact total coefficient
   `H0 + 6 H0 * 19 + 2 (C_del + 2 d0 H1 / H0) = 5,237,066,650,570,573,586,247,622,656 < 2^94`.

This file does NOT formalize the bounded-height linear-algebra construction, the 120 linear /
quadratic interval tables, the orbit-unit / Riccati height argument, the `C_occ` value from
`linear-mca-occupancy.md`, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterLinearMcaOccupancy

/-! ### 1. Hessian quadratic involution -/

theorem quadratic_involution_and_shift {K : Type*} [Field K] (q2 q1 q0 Y : K)
    (h2 : (2 : K) ≠ 0) (hq2 : q2 ≠ 0) (hden : 2 * q2 * Y + q1 ≠ 0) :
    let phi := fun y : K => -(q1 * y + 2 * q0) / (2 * q2 * y + q1)
    let Δ : K := q1 ^ 2 - 4 * q2 * q0
    q2 * (phi Y) ^ 2 + q1 * phi Y + q0 =
      -Δ * (q2 * Y ^ 2 + q1 * Y + q0) / (2 * q2 * Y + q1) ^ 2 ∧
    (Δ ≠ 0 → phi (phi Y) = Y) ∧
    (Δ = 0 → phi Y = -q1 / (2 * q2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hd2 : (2 * q2 * Y + q1) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have h1 : (q2 * (-(q1 * Y + 2 * q0) / (2 * q2 * Y + q1)) ^ 2 +
        q1 * (-(q1 * Y + 2 * q0) / (2 * q2 * Y + q1)) + q0) * (2 * q2 * Y + q1) ^ 2 =
        -(q1 ^ 2 - 4 * q2 * q0) * (q2 * Y ^ 2 + q1 * Y + q0) := by
      have hsq : (-(q1 * Y + 2 * q0) / (2 * q2 * Y + q1)) ^ 2 * (2 * q2 * Y + q1) ^ 2 =
          (q1 * Y + 2 * q0) ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ hd2]; ring
      have hlin : (-(q1 * Y + 2 * q0) / (2 * q2 * Y + q1)) * (2 * q2 * Y + q1) ^ 2 =
          -(q1 * Y + 2 * q0) * (2 * q2 * Y + q1) := by
        rw [sq, ← mul_assoc, div_mul_cancel₀ _ hden]
      linear_combination q2 * hsq + q1 * hlin
    exact (eq_div_iff hd2).mpr h1
  · intro hΔ
    have hden2 : 2 * q2 * (-(q1 * Y + 2 * q0) / (2 * q2 * Y + q1)) + q1 =
        (q1 ^ 2 - 4 * q2 * q0) / (2 * q2 * Y + q1) := by
      rw [eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
      ring
    have hnum2 : -(q1 * (-(q1 * Y + 2 * q0) / (2 * q2 * Y + q1)) + 2 * q0) =
        (q1 ^ 2 - 4 * q2 * q0) * Y / (2 * q2 * Y + q1) := by
      rw [eq_div_iff hden, neg_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
      ring
    rw [hnum2, hden2, div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ _ hΔ]
  · intro hΔ
    rw [div_eq_div_iff hden (mul_ne_zero h2 hq2)]
    linear_combination hΔ

/-! ### 2. Discriminant affine relation `P N1 - Q* N0 = D* T0` -/

theorem discriminant_affine_relation {R : Type*} [CommRing R]
    (U J0 J1 L0 L1 N0 N1 Dstar s0 s1 : R)
    (h0 : U * J0 - 4 * L0 ^ 2 * N0 ^ 2 = Dstar * s0)
    (h1 : U * J1 - (8 * L0 * L1 * N0 ^ 2 + 8 * L0 ^ 2 * N0 * N1) = Dstar * s1) :
    let P := 2 * L0 ^ 2 * J0
    let Qstar := L0 ^ 2 * J1 - 2 * L0 * L1 * J0
    4 * N0 * (P * N1 - Qstar * N0) = Dstar * (s0 * J1 - s1 * J0) ∧
    (IsCoprime Dstar (4 * N0) → Dstar ∣ P * N1 - Qstar * N0) := by
  dsimp only
  have hid : 4 * N0 * (2 * L0 ^ 2 * J0 * N1 - (L0 ^ 2 * J1 - 2 * L0 * L1 * J0) * N0) =
      Dstar * (s0 * J1 - s1 * J0) := by
    linear_combination J1 * h0 - J0 * h1
  refine ⟨hid, fun hcop => ?_⟩
  have hdvd : Dstar ∣ 4 * N0 * (2 * L0 ^ 2 * J0 * N1 - (L0 ^ 2 * J1 - 2 * L0 * L1 * J0) * N0) :=
    ⟨s0 * J1 - s1 * J0, hid⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

/-! ### 3. Good-hit affine collapse -/

theorem good_hit_affine_collapse {K : Type*} [Field K]
    (P Qstar N0 N1 Dstar T0 z : K)
    (hD : Dstar ≠ 0) (hden : P + z * Qstar ≠ 0)
    (hrel : P * N1 - Qstar * N0 = Dstar * T0) :
    (P * ((N0 + z * N1) / Dstar) - z * T0) / (P + z * Qstar) = N0 / Dstar := by
  field_simp [hD, hden]
  linear_combination z * hrel

/-! ### 4. Order-not-three indicator inequality -/

theorem order_neq_three_indicator (o : ℤ) :
    (if o = 3 then (0 : ℤ) else 1) ≤ max 0 (o ^ 2 - o - 1) + 10 - 5 * o := by
  by_cases h3 : o = 3
  · subst h3; norm_num
  · simp only [h3, ↓reduceIte]
    by_cases hle : o ≤ 1
    · have : 0 ≤ max 0 (o ^ 2 - o - 1) := le_max_left _ _
      omega
    · have hge : 2 ≤ o := by omega
      have hquad : o ^ 2 - o - 1 ≤ max 0 (o ^ 2 - o - 1) := le_max_right _ _
      have hdiff : 0 ≤ (o - 2) * (o - 4) := by
        by_cases h2 : o = 2
        · subst h2; norm_num
        · exact mul_nonneg (by omega) (by omega)
      nlinarith

/-! ### 5. Exact quarter-rate linear MCA occupancy parameters -/

theorem quarter_mca_occupancy_params :
    let n : ℕ := 2 ^ 30
    let s : ℚ := 499999998 / 1000000000
    let uFixed : ℚ := 85 / 100000000
    let etaFixed : ℚ := 2 / 1000000
    let H0 : ℕ := 2 ^ 13
    let H1 : ℕ := 2 ^ 80
    let r : ℕ := 10 ^ 9
    let tau : ℚ := 1 / 1000000000
    let d0 : ℕ := 3 * H0 * 19 ^ 2
    let cDel : ℕ := 80 * d0 + H0
    let cHarm : ℕ := H0 + 2 * d0 + 32 * d0 + 1 + 2 * 10 ^ 9 + 15
    let total : ℕ := H0 + 6 * H0 * 19 + 2 * (cDel + 2 * d0 * (H1 / H0))
    n - 536870914 = 536870910 ∧
    s * (n : ℚ) ≤ 536870910 ∧
    2 * uFixed + (1 : ℚ) / (10 ^ 9 - 19 ^ 2) < etaFixed ∧
    ((H0 + 19) * (r + 1) ^ 2 * r : ℚ) / 2 + 2 * (r : ℚ) * 40 * (r : ℚ) ^ 2 <
      ((H1 : ℚ) + 1) * tau * (r : ℚ) ^ 2 / 100 ∧
    H0 ∣ H1 ∧
    cHarm < 2 * d0 * (H1 / H0) ∧
    16 < 2 * d0 * (H1 / H0) ∧
    total = 5237066650570573586247622656 ∧
    total < 2 ^ 94 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterLinearMcaOccupancy
