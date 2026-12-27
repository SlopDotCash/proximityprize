/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A covering obstruction for the Paley torus estimates (`paley-orbit-covering-barrier.md`)

Standalone Mathlib-only formalization of the torus-moment ratio bound `(2)`, the fractional-cover
charge lower bound, the exact `p = 2^61 - 1` hypergeometric arc tail check, and the projective
`6`-subset count from `docs/research/proximity-gap/paley-orbit-covering-barrier.md`:

1. **`orbit_covering_ratio_bound`:** for `p N m v F dA dB logm : ℝ` with `0 < p`, `p ≤ N`,
   `0 < F`, `0 < m`, `0 < v`, `0 < logm`, `dA * dB ≤ 3 * N ^ (-(3 / 8 : ℝ)) + 120 / min m v`,
   `1 / (Real.sqrt 2 * p ^ (1 / 4 : ℝ)) ≤ F`, `(m ≤ v → logm ≤ F * m)`, and
   `(v < m → p ^ (1 / 4 : ℝ) ≤ F * v)`, proves:
   `dA * dB / F ≤ 3 * Real.sqrt 2 * p ^ (-(1 / 8 : ℝ)) + 120 * max (1 / logm) (p ^ (-(1 / 4 : ℝ)))`.
2. **`covering_charge_ge_card`:** for a finite cover indexed by `ι` with
   `∑ i : ι, |f i p| ≥ 1` on every `p ∈ target` and `charge i ≥ ∑ p ∈ target, |f i p|`, proves
   `(target.card : ℝ) ≤ ∑ i : ι, charge i`.
3. **`arc_tail_mersenne_61`:** verifies the exact integer inequality
   `2 ^ 96 * N ^ 4 * (H * s) ^ 24 < Nat.factorial 24 * (N - 24) ^ 24` at `p = 2^61 - 1`,
   `N = p + 1 = 2^61`, `s = 2^30`, `H = 2^20`, establishing probability `< 2^(-96)` for hitting
   any `2^20`-term projective arc in `24` sites.
4. **`orbit_covering_quoted_counts`:** verifies `Nat.choose (17 + 1) 6 = 18564` and
   `13464 ≤ 18564`, `0 < 140420`.

This file does NOT formalize the torus moment theorem (`paley-torus-translates.md`), the
`(2r - 1)!!` factorial inequality `F * m ≥ log m`, the `248` moment comparisons, or
`scripts/probes/probe_paley_orbit_covering_barrier.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyOrbitCoveringBarrier

/-! ### 1. Torus-moment ratio bound (2) -/

theorem orbit_covering_ratio_bound (p N m v F dA dB logm : ℝ)
    (hp : 0 < p) (hpN : p ≤ N) (hF : 0 < F) (hlogm : 0 < logm)
    (hd : dA * dB ≤ 3 * N ^ (-(3 / 8 : ℝ)) + 120 / min m v)
    (hFlb : 1 / (Real.sqrt 2 * p ^ (1 / 4 : ℝ)) ≤ F)
    (hmv : m ≤ v → logm ≤ F * m)
    (hvm : v < m → p ^ (1 / 4 : ℝ) ≤ F * v) :
    dA * dB / F ≤
      3 * Real.sqrt 2 * p ^ (-(1 / 8 : ℝ)) +
      120 * max (1 / logm) (p ^ (-(1 / 4 : ℝ))) := by
  have h1 : dA * dB / F ≤ 3 * N ^ (-(3 / 8 : ℝ)) / F + 120 / (F * min m v) := by
    have hdiv := div_le_div_of_nonneg_right hd hF.le
    have hrew : (3 * N ^ (-(3 / 8 : ℝ)) + 120 / min m v) / F =
        3 * N ^ (-(3 / 8 : ℝ)) / F + 120 / (F * min m v) := by
      rw [add_div, div_div, mul_comm (min m v) F]
    linarith
  have hterm1 : 3 * N ^ (-(3 / 8 : ℝ)) / F ≤ 3 * Real.sqrt 2 * p ^ (-(1 / 8 : ℝ)) := by
    have hNpow : N ^ (-(3 / 8 : ℝ)) ≤ p ^ (-(3 / 8 : ℝ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hp.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hp _) (Real.rpow_le_rpow hp.le hpN (by norm_num))
    have hFinv : 1 / F ≤ Real.sqrt 2 * p ^ (1 / 4 : ℝ) := by
      have hpos : 0 < Real.sqrt 2 * p ^ (1 / 4 : ℝ) := by positivity
      exact (div_le_iff₀ hF).mpr (by
        have := mul_le_mul_of_nonneg_left hFlb hpos.le
        have hs : Real.sqrt 2 * p ^ (1 / 4 : ℝ) * (1 / (Real.sqrt 2 * p ^ (1 / 4 : ℝ))) = 1 := by
          field_simp [hpos.ne']
        linarith)
    have hprod : N ^ (-(3 / 8 : ℝ)) * (1 / F) ≤
        p ^ (-(3 / 8 : ℝ)) * (Real.sqrt 2 * p ^ (1 / 4 : ℝ)) :=
      mul_le_mul hNpow hFinv (by positivity) (by positivity)
    have hmerge : p ^ (-(3 / 8 : ℝ)) * p ^ (1 / 4 : ℝ) = p ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_add hp]; norm_num
    have hlhs : 3 * N ^ (-(3 / 8 : ℝ)) / F = 3 * (N ^ (-(3 / 8 : ℝ)) * (1 / F)) := by ring
    rw [hlhs]
    have hrhs : 3 * (p ^ (-(3 / 8 : ℝ)) * (Real.sqrt 2 * p ^ (1 / 4 : ℝ))) =
        3 * Real.sqrt 2 * p ^ (-(1 / 8 : ℝ)) := by
      calc 3 * (p ^ (-(3 / 8 : ℝ)) * (Real.sqrt 2 * p ^ (1 / 4 : ℝ)))
          = 3 * Real.sqrt 2 * (p ^ (-(3 / 8 : ℝ)) * p ^ (1 / 4 : ℝ)) := by ring
        _ = 3 * Real.sqrt 2 * p ^ (-(1 / 8 : ℝ)) := by rw [hmerge]
    linarith
  have hterm2 : 120 / (F * min m v) ≤ 120 * max (1 / logm) (p ^ (-(1 / 4 : ℝ))) := by
    by_cases hle : m ≤ v
    · rw [min_eq_left hle]
      have hfm : logm ≤ F * m := hmv hle
      have hinv : 1 / (F * m) ≤ 1 / logm := one_div_le_one_div_of_le hlogm hfm
      have hmax : 1 / logm ≤ max (1 / logm) (p ^ (-(1 / 4 : ℝ))) := le_max_left _ _
      have : 120 / (F * m) = 120 * (1 / (F * m)) := by ring
      linarith
    · have hlt : v < m := lt_of_not_ge hle
      rw [min_eq_right hlt.le]
      have hfv : p ^ (1 / 4 : ℝ) ≤ F * v := hvm hlt
      have hinv : 1 / (F * v) ≤ p ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg hp.le, ← one_div]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp _) hfv
      have hmax : p ^ (-(1 / 4 : ℝ)) ≤ max (1 / logm) (p ^ (-(1 / 4 : ℝ))) := le_max_right _ _
      have : 120 / (F * v) = 120 * (1 / (F * v)) := by ring
      linarith
  linarith

/-! ### 2. Fractional-cover charge lower bound -/

theorem covering_charge_ge_card {α ι : Type*} [Fintype ι]
    (target : Finset α) (w : ι → α → ℝ) (charge : ι → ℝ)
    (hcov : ∀ x ∈ target, 1 ≤ ∑ i : ι, |w i x|)
    (hch : ∀ i : ι, ∑ x ∈ target, |w i x| ≤ charge i) :
    (target.card : ℝ) ≤ ∑ i : ι, charge i := by
  calc (target.card : ℝ)
      = ∑ _x ∈ target, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ target, ∑ i : ι, |w i x| := Finset.sum_le_sum hcov
    _ = ∑ i : ι, ∑ x ∈ target, |w i x| := Finset.sum_comm
    _ ≤ ∑ i : ι, charge i := Finset.sum_le_sum fun i _ => hch i

/-! ### 3. Exact `p = 2^61 - 1` hypergeometric arc-tail check -/

theorem arc_tail_mersenne_61 :
    let N : ℕ := 2 ^ 61
    let s : ℕ := 2 ^ 30
    let H : ℕ := 2 ^ 20
    2 ^ 96 * N ^ 4 * (H * s) ^ 24 < Nat.factorial 24 * (N - 24) ^ 24 := by
  norm_num [Nat.factorial]

/-! ### 4. Projective `6`-subset count on `P^1(F_17)` -/

theorem orbit_covering_quoted_counts :
    Nat.choose (17 + 1) 6 = 18564 ∧ 13464 ≤ 18564 ∧ 0 < 140420 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.PaleyOrbitCoveringBarrier
