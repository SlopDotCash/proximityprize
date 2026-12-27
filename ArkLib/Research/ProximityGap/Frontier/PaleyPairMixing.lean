import Mathlib.Tactic

/-!
# PaleyPairMixing

Standalone arithmetic and exponent checks from `paley-pair-mixing.md`.
Covers:
- Parameter checks for the two sparse random-projectivity examples:
  - Sidon example: `t = p^(1/5)`, `x = p^(1/50)`, `M = t * x = p^(11/50) < p^(1/4)`,
    partner threshold `n = p^(41/100)` satisfies `t * n^2 = p^(51/50) > p`.
  - Balanced example: `t = p^(7/20)`, `x = p^(1/50)`, `M = t * x = p^(37/100) < p^(1/2)`,
    energy condition `x^3 = p^(3/50) < M^2 = p^(37/50)`, and `t * n^2 = t * M^2 > p`.
- Deterministic sum-of-translates example `X = D_r`, `T = 4 * r^2 * D_s`:
  - `r ≈ p^(1/50)`, `s ≈ p^(7/20)`: `16 * r^2 * s^2` has exponent `2/50 + 14/20 = 37/50 < 1`.
  - Against every partner of size `n ≥ p^(1/3)`, both denominators in (4) exceed `1`:
    `7/20 + 2/3 = 61/60 > 1` and `7/10 + 1/3 = 31/30 > 1`.
- Deletion budget in the Sidon proof: `(4 * q) * (4 * q) + 1 = 16 * q^2 + 1`.
- Exact pair-difference identity for translations:
  `∑_s r_T(s) * r_B(s) * (r_B(s) - 1) ≤ t * n^2 + D * n^3` when `r_T(0) = t`,
  `r_T(s) ≤ D` for `s ≠ 0`, `r_B(s) ≤ n`, and `∑_s r_B(s) = n^2`.

Note: This file does not formalize the operator-norm Gram moment inequality,
the projective chart Markov argument, or the additive Fourier bound.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyPairMixing

/-- Sidon example exponents: `t = 1/5`, `x = 1/50`, `n = 41/100`. -/
theorem sidon_example_exponents :
    let et : ℚ := 1 / 5
    let ex : ℚ := 1 / 50
    let en : ℚ := 41 / 100
    et + ex = 11 / 50
      ∧ et + ex < 1 / 4
      ∧ et + 2 * en = 51 / 50
      ∧ 1 < et + 2 * en := by
  norm_num

/-- Balanced example exponents: `t = 7/20`, `x = 1/50`, `M = t * x`. -/
theorem balanced_example_exponents :
    let et : ℚ := 7 / 20
    let ex : ℚ := 1 / 50
    let eM : ℚ := et + ex
    eM = 37 / 100
      ∧ eM < 1 / 2
      ∧ 3 * ex < 2 * eM
      ∧ 1 < et + 2 * eM := by
  norm_num

/-- Deterministic `D_r + 4 * r^2 * D_s` exponents against any partner of size `≥ p^(1/3)`. -/
theorem deterministic_translates_exponents :
    let er : ℚ := 1 / 50
    let es : ℚ := 7 / 20
    let en : ℚ := 1 / 3
    2 * er + 2 * es < 1
      ∧ es + 2 * en = 61 / 60
      ∧ 1 < es + 2 * en
      ∧ 2 * es + en = 31 / 30
      ∧ 1 < 2 * es + en := by
  norm_num

/-- Deletion budget in the Sidon proof: `(4 * q) * (4 * q) + 1 = 16 * q ^ 2 + 1`. -/
theorem sidon_deletion_budget (q : ℕ) :
    (4 * q) * (4 * q) + 1 = 16 * q ^ 2 + 1 := by
  ring

/-- Translation pair-difference bound:
    `∑_s r_T(s) * r_B(s) * (r_B(s) - 1) ≤ t * n^2 + D * n^3`. -/
theorem translation_energy_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (zero : ι)
    (rT rB : ι → ℕ) (t n D : ℕ)
    (h0 : rT zero = t)
    (hT : ∀ s ∈ S, s ≠ zero → rT s ≤ D)
    (hB : ∀ s ∈ S, rB s ≤ n)
    (hsumB : ∑ s ∈ S, rB s = n ^ 2) :
    ∑ s ∈ S, rT s * (rB s * (rB s - 1)) ≤ t * n ^ 2 + D * n ^ 3 := by
  calc ∑ s ∈ S, rT s * (rB s * (rB s - 1))
      ≤ ∑ s ∈ S, ((if s = zero then t else D) * (rB s * n)) := by
        refine Finset.sum_le_sum ?_
        intro s hs
        have h1 : rT s ≤ if s = zero then t else D := by
          split_ifs with h
          · rw [h, h0]
          · exact hT s hs h
        have h2 : rB s * (rB s - 1) ≤ rB s * n :=
          Nat.mul_le_mul_left (rB s) (le_trans (Nat.sub_le _ _) (hB s hs))
        exact Nat.mul_le_mul h1 h2
    _ ≤ ∑ s ∈ S, ((if s = zero then t else 0) * (rB s * n) + D * (rB s * n)) := by
        refine Finset.sum_le_sum ?_
        intro s _
        split_ifs
        · omega
        · simp
    _ = (∑ s ∈ S, (if s = zero then t else 0) * (rB s * n))
          + (∑ s ∈ S, D * (rB s * n)) := Finset.sum_add_distrib
    _ ≤ t * n ^ 2 + D * n ^ 3 := by
        have hA : ∑ s ∈ S, (if s = zero then t else 0) * (rB s * n) ≤ t * n ^ 2 := by
          by_cases hz : zero ∈ S
          · rw [Finset.sum_eq_single zero]
            · simp only [↓reduceIte]
              have := hB zero hz
              calc t * (rB zero * n) ≤ t * (n * n) :=
                    Nat.mul_le_mul_left t (Nat.mul_le_mul_right n this)
                _ = t * n ^ 2 := by ring
            · intro b _ hb; simp [hb]
            · intro h; exact absurd hz h
          · have : ∀ s ∈ S, (if s = zero then t else 0) * (rB s * n) = 0 := by
              intro s hs
              have hne : s ≠ zero := fun heq => hz (heq ▸ hs)
              simp [hne]
            rw [Finset.sum_eq_zero this]
            exact Nat.zero_le _
        have hBterm : ∑ s ∈ S, D * (rB s * n) = D * n ^ 3 := by
          calc ∑ s ∈ S, D * (rB s * n)
              = (D * n) * ∑ s ∈ S, rB s := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => by ring
            _ = (D * n) * n ^ 2 := by rw [hsumB]
            _ = D * n ^ 3 := by ring
        omega

end ArkLib.Research.ProximityGap.Frontier.PaleyPairMixing
