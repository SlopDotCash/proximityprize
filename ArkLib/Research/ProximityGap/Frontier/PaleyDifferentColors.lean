import Mathlib.Tactic

/-!
# PaleyDifferentColors

Standalone algebraic and combinatorial checks from `paley-different-colors.md`.
Covers:
- Variance identity: `W^2 = 3 * (a*b + b*c + c*a) + ((a - b)^2 + (b - c)^2 + (c - a)^2) / 2`
  for `W = a + b + c`.
- Different-color grid point count identity:
  `(W - 1)^2 - (a^2 + b^2 + c^2) + ai + aj = 2*(a*b + b*c + c*a) - 2*W + 1 + ai + aj`.
- Logarithmic-derivative difference identity: if `u' = (a - 1)*(uv + uw - vw) - a*u^2`
  and `v' = (b - 1)*(uv + vw - uw) - b*v^2`, then
  `u' - v' = (-a*u - b*v + (a + b - 2)*w) * (u - v)`.
- Classification of the divisibility system `a ∣ b + c - 2`, `b ∣ a + c - 2`,
  `c ∣ a + b - 2` with `a ≥ b ≥ c ≥ 2`, same parity, and `V < (a + c) / 2`:
  the only surviving triple with `c > 2` is `(6, 4, 4)`.
- For `(6, 4, 4)` with `ab + bc + ca = 64` and `3 ≤ p + 1 - 64 ≤ 4`, the only prime is `67`.
- Over `ZMod 67`, `-1` is not a square (`¬ IsSquare (-1 : ZMod 67)`), ruling out the
  split quadratics `X^2 + t` and `X^2 - t` with `t ≠ 0`.

Note: This file does not formalize the first-moment projection lemma, the
conformal chart transformation, or the 6,002 grid verification.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyDifferentColors

/-- Variance identity: `2 * (a + b + c)^2 = 6 * (ab + bc + ca) + (a-b)^2 + (b-c)^2 + (c-a)^2`. -/
theorem variance_identity (a b c : ℤ) :
    2 * (a + b + c) ^ 2
      = 6 * (a * b + b * c + c * a) + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
  ring

/-- Different-color grid point count identity. -/
theorem grid_point_count (a b c ai aj : ℤ) :
    let W := a + b + c
    (W - 1) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) + ai + aj
      = 2 * (a * b + b * c + c * a) - 2 * W + 1 + ai + aj := by
  intro W
  dsimp [W]
  ring

/-- Logarithmic-derivative difference identity for `T_AB = AB(u - v)`. -/
theorem log_deriv_diff {R : Type*} [CommRing R] {a b u v w u' v' : R}
    (hu : u' = (a - 1) * (u * v + u * w - v * w) - a * u ^ 2)
    (hv : v' = (b - 1) * (u * v + v * w - u * w) - b * v ^ 2) :
    u' - v' = (-a * u - b * v + (a + b - 2) * w) * (u - v) := by
  rw [hu, hv]
  ring

/-- With `a ≥ b ≥ c ≥ 2`, `a ∣ b + c - 2` forces `a = b + c - 2`. -/
theorem first_div_eq {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) (hc : 2 ≤ c)
    (hdvd : a ∣ b + c - 2) :
    a = b + c - 2 := by
  rcases hdvd with ⟨k, hk⟩
  have hpos : 0 < b + c - 2 := by omega
  have hkpos : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    subst this
    omega
  have hklt : k < 2 := by
    by_contra h
    have : 2 ≤ k := by omega
    have hmul : a * 2 ≤ a * k := Nat.mul_le_mul_left a this
    omega
  have hk1 : k = 1 := by omega
  subst hk1
  omega

/-- For `c > 2` with `a = b + c - 2`, `b ∣ a + c - 2`, `b ≤ a`, and the variance bound
    `((a-b)^2 + (b-c)^2 + (c-a)^2) < 3 * (b + c)`, the only solution is `(6, 4, 4)`. -/
theorem classify_gt_two {a b c : ℕ} (hc : 3 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (ha : a = b + c - 2) (hpar : b % 2 = c % 2)
    (hdivb : b ∣ a + c - 2)
    (hvar : ((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2 < 3 * (b + c)) :
    a = 6 ∧ b = 4 ∧ c = 4 := by
  have hdiv2 : b ∣ 2 * c - 4 := by
    have : a + c - 2 = b + (2 * c - 4) := by omega
    rw [this] at hdivb
    exact (Nat.dvd_add_right (dvd_refl b)).mp hdivb
  have hb_eq : b = 2 * c - 4 := by
    rcases hdiv2 with ⟨k, hk⟩
    have hpos : 0 < 2 * c - 4 := by omega
    have hkpos : 1 ≤ k := by
      by_contra h
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hklt : k < 2 := by
      by_contra h
      have : 2 ≤ k := by omega
      have hmul : b * 2 ≤ b * k := Nat.mul_le_mul_left b this
      omega
    have hk1 : k = 1 := by omega
    subst hk1
    omega
  have ha_eq : a = 3 * c - 6 := by omega
  have hc_even : c % 2 = 0 := by omega
  have hc_lt : c < 6 := by
    by_contra h
    have hc6 : 6 ≤ c := by omega
    have haz : (a : ℤ) = 3 * (c : ℤ) - 6 := by omega
    have hbz : (b : ℤ) = 2 * (c : ℤ) - 4 := by omega
    rw [haz, hbz] at hvar
    nlinarith
  have hc4 : c = 4 := by omega
  refine ⟨by omega, by omega, hc4⟩

/-- For `(a, b, c) = (6, 4, 4)`, `ab + bc + ca = 64` and `3 ≤ L0 ≤ 4` leave `67` as
    the only prime. -/
theorem triple_644_only_67 {p : ℕ} (hp : Nat.Prime p)
    (hlo : 3 ≤ p + 1 - 64) (hhi : p + 1 - 64 ≤ 4) :
    p = 67 := by
  have hp_cases : p = 66 ∨ p = 67 := by omega
  rcases hp_cases with rfl | rfl
  · exfalso; norm_num at hp
  · rfl

/-- `-1` is not a square in `ZMod 67`, ruling out the final `(6, 4, 4)` configuration. -/
theorem neg_one_not_square_mod_67 : ¬ IsSquare (-1 : ZMod 67) := by
  intro ⟨r, hr⟩
  have h : ∀ x : ZMod 67, x * x ≠ -1 := by decide
  exact h r hr.symm

end ArkLib.Research.ProximityGap.Frontier.PaleyDifferentColors
