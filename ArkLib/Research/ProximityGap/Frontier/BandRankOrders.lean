/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Higher Taylor-order barrier bounds (`band-rank-orders.md`)

Standalone Mathlib-only formalization of the exact rational and binomial inequalities from
`docs/research/proximity-gap/band-rank-orders.md` at `n = 2^30`, `D = n / 2 - 1 = 536870911`,
and `A = n - 524287870 + 1 = 549453955`:

1. **`band_rank_params_and_short_layer`:** verifies `D = 536870911`, `A = 549453955`, and for
   every `s` with `28 ≤ s ≤ 40`:
   - the diagonal cap inequality `(D + 1)^(s + 2) < D^(s + 1) * n`,
   - failure of the short-layer inequality `(s + 2) * A ≤ n + (s + 1) * D`.
2. **`band_rank_small_cap_half`:** for `rho = D / n`, `u = A / D`, and any `m, x : ℚ` with
   `0 ≤ x`, `2 * x ≤ m`, and `1 ≤ m - x`, proves `u * m - x ≤ (2 * u - 1) * (m - x)`,
   `2 * u - 1 < 105 / 100`, and `rho * ((105 / 100) * (m - x) + 1 / 2)^2 < (m - x) * (m - x + 1)`.
3. **`band_rank_extra_layers_ratio`:** proves the exact extra-layer gap
   `13 / 1000 - 1 / 80 = 1 / 2000` (so `v > (1013 / 1000) * m` and `q < m / 80` imply
   `m / 2000 < v - m - q`), and proves for all `m, q, s : ℕ` with `m ≤ 80 * (q + 1)` and
   `s ≤ 40` that every binomial factor `(m - 2 * q - 1 + j) / (m + j)` for `j ≤ s + 1` is at
   most `120 / 121`, hence the product satisfies
   `∏ j ∈ Finset.range (s + 2), ((m - 2 * q - 1 + j : ℚ) / (m + j)) ≤ (120 / 121)^(s + 2)`
   when `2 * q + 1 ≤ m`.
4. **`band_rank_amgm_28_to_37` and `band_rank_large_cap_38_to_40`:** prove the exact forms of:
   - `4 * A^(s + 2) ≤ 5 * n * D^(s + 1)` for every `28 ≤ s ≤ 37`,
   - `(s + 2) * a < (s + 1) * rho * y + (5 / 4) * y^(-(s + 1))` at `y = 1013 / 1000` for
     `38 ≤ s ≤ 40`,
   - `a^(s + 2) < (3 / 2 - (120 / 121)^(s + 2) / 4) * rho^(s + 1)` for `38 ≤ s ≤ 40`.

This file does NOT formalize the full rank-matrix reduction (1), the generating-function
comparisons for `E(d)` and `J(d)`, the small-cap symbolic polynomial positivity checks for
`m / 2 < h < m` in `scripts/probes/fourth_order_lists/band_rank_orders.py`, or the
monotonicity of `(s + 1) * rho * y + (5 / 4) * y^(-(s + 1))` on `y ≤ 1013 / 1000`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.BandRankOrders

private abbrev nVal : ℕ := 2 ^ 30
private abbrev dVal : ℕ := nVal / 2 - 1
private abbrev aVal : ℕ := nVal - 524287870 + 1

/-! ### 1. Diagonal cap and short-layer exclusion for `28 ≤ s ≤ 40` -/

theorem band_rank_params_and_short_layer :
    dVal = 536870911 ∧
    aVal = 549453955 ∧
    (∀ s : ℕ, 28 ≤ s → s ≤ 40 →
      (dVal + 1) ^ (s + 2) < dVal ^ (s + 1) * nVal ∧
      (s + 2) * aVal ≤ nVal + (s + 1) * dVal) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro s hs1 hs2
  constructor
  · have hstep :
        (dVal + 1) ^ (s + 2) * dVal ^ (40 - s) ≤
          (dVal + 1) ^ 42 := by
      have : (dVal + 1) ^ (40 - s) ≥ dVal ^ (40 - s) :=
        Nat.pow_le_pow_left (Nat.le_succ _) _
      calc
        (dVal + 1) ^ (s + 2) * dVal ^ (40 - s)
            ≤ (dVal + 1) ^ (s + 2) * (dVal + 1) ^ (40 - s) :=
              Nat.mul_le_mul_left _ this
        _ = (dVal + 1) ^ (s + 2 + (40 - s)) := (pow_add _ _ _).symm
        _ = (dVal + 1) ^ 42 := by congr 1; omega
    have h40 : (dVal + 1) ^ 42 < dVal ^ 41 * nVal := by norm_num
    have hpos : 0 < dVal ^ (40 - s) := pow_pos (by norm_num) _
    have hmul :
        (dVal + 1) ^ (s + 2) * dVal ^ (40 - s) <
          (dVal ^ (s + 1) * nVal) * dVal ^ (40 - s) := by
      calc
        (dVal + 1) ^ (s + 2) * dVal ^ (40 - s)
            ≤ (dVal + 1) ^ 42 := hstep
        _ < dVal ^ 41 * nVal := h40
        _ = dVal ^ (s + 1 + (40 - s)) * nVal := by congr 2; omega
        _ = (dVal ^ (s + 1) * dVal ^ (40 - s)) * nVal := by rw [pow_add]
        _ = (dVal ^ (s + 1) * nVal) * dVal ^ (40 - s) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  · unfold aVal nVal dVal
    have hs2 : (s : ℤ) ≤ 40 := by exact_mod_cast hs2
    have hmul : (s : ℤ) * (549453955 - 536870911) ≤ 40 * (549453955 - 536870911) := by nlinarith
    have hcast : ((s + 2) * 549453955 : ℤ) ≤ 2 ^ 30 + (s + 1) * 536870911 := by linarith
    exact_mod_cast hcast

/-! ### 2. Small-cap bound when `2 h ≤ m` -/

theorem band_rank_small_cap_half (m x : ℚ)
    (hx0 : 0 ≤ x) (h2x : 2 * x ≤ m) (hz1 : 1 ≤ m - x) :
    let rho : ℚ := (dVal : ℚ) / (nVal : ℚ)
    let u : ℚ := (aVal : ℚ) / (dVal : ℚ)
    u * m - x ≤ (2 * u - 1) * (m - x) ∧
    2 * u - 1 < 105 / 100 ∧
    rho * ((105 / 100) * (m - x) + 1 / 2) ^ 2 < (m - x) * (m - x + 1) := by
  have hu1 : (1 : ℚ) ≤ (aVal : ℚ) / (dVal : ℚ) := by norm_num
  have h2u : 2 * ((aVal : ℚ) / (dVal : ℚ)) - 1 < 105 / 100 := by norm_num
  have hrho : (dVal : ℚ) / (nVal : ℚ) < 1 / 2 := by norm_num
  refine ⟨by nlinarith, h2u, ?_⟩
  set z : ℚ := m - x
  have hsq : 0 < ((105 / 100) * z + 1 / 2) ^ 2 := by positivity
  have h1 : (dVal : ℚ) / (nVal : ℚ) * ((105 / 100) * z + 1 / 2) ^ 2 <
      (1 / 2) * ((105 / 100) * z + 1 / 2) ^ 2 := by nlinarith
  have h2 : (1 / 2) * ((105 / 100) * z + 1 / 2) ^ 2 < z * (z + 1) := by nlinarith
  exact h1.trans h2

/-! ### 3. Extra-layer width and binomial ratio bound -/

theorem band_rank_extra_layers_ratio (m q s : ℕ) (v : ℚ)
    (hvm : (1013 / 1000 : ℚ) * (m : ℚ) < v)
    (hq_lt : (q : ℚ) < (m : ℚ) / 80)
    (hm_le : m ≤ 80 * (q + 1)) (hs : s ≤ 40) (h2q : 2 * q + 1 ≤ m) :
    (m : ℚ) / 2000 < v - (m : ℚ) - (q : ℚ) ∧
    (∏ j ∈ Finset.range (s + 2),
      (((m : ℚ) - (2 * q + 1 : ℚ) + (j : ℚ)) / ((m : ℚ) + (j : ℚ)))) ≤
      (120 / 121 : ℚ) ^ (s + 2) := by
  constructor
  · linarith
  · have hstep : ∀ k : ℕ, k ≤ s + 2 →
        (∏ j ∈ Finset.range k,
          (((m : ℚ) - (2 * q + 1 : ℚ) + (j : ℚ)) / ((m : ℚ) + (j : ℚ)))) ≤
          (120 / 121 : ℚ) ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, pow_succ]
        have hprev := ih (by omega)
        have h2q' : (2 * q + 1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2q
        have hm_pos : (0 : ℚ) < (m : ℚ) := by
          have : 0 < m := by omega
          exact_mod_cast this
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
        have hden : (0 : ℚ) < (m : ℚ) + (k : ℚ) := by linarith
        have hterm_nn : (0 : ℚ) ≤
            ((m : ℚ) - (2 * q + 1 : ℚ) + (k : ℚ)) / ((m : ℚ) + (k : ℚ)) :=
          div_nonneg (by linarith) hden.le
        have hterm_le :
            ((m : ℚ) - (2 * q + 1 : ℚ) + (k : ℚ)) / ((m : ℚ) + (k : ℚ)) ≤ 120 / 121 := by
          rw [div_le_iff₀ hden]
          have hm_q : (m : ℚ) ≤ 80 * (q : ℚ) + 80 := by exact_mod_cast hm_le
          have hk_q : (k : ℚ) ≤ 41 := by exact_mod_cast (show k ≤ 41 by omega)
          have hq_0 : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
          linarith
        exact mul_le_mul hprev hterm_le hterm_nn (by positivity)
    exact hstep (s + 2) le_rfl

/-! ### 4. Exact AM-GM and final `gamma` checks for `28 ≤ s ≤ 40` -/

theorem band_rank_amgm_28_to_37 (s : ℕ) (hs1 : 28 ≤ s) (hs2 : s ≤ 37) :
    4 * aVal ^ (s + 2) ≤ 5 * nVal * dVal ^ (s + 1) := by
  have h37 : 4 * aVal ^ 39 ≤ 5 * nVal * dVal ^ 38 := by norm_num
  have hmul :
      (4 * aVal ^ (s + 2)) * dVal ^ (37 - s) ≤
        (5 * nVal * dVal ^ (s + 1)) * dVal ^ (37 - s) := by
    have hda : dVal ^ (37 - s) ≤ aVal ^ (37 - s) :=
      Nat.pow_le_pow_left (by norm_num) _
    calc
      (4 * aVal ^ (s + 2)) * dVal ^ (37 - s)
          ≤ 4 * aVal ^ (s + 2) * aVal ^ (37 - s) := Nat.mul_le_mul_left _ hda
      _ = 4 * aVal ^ (s + 2 + (37 - s)) := by rw [mul_assoc, ← pow_add]
      _ = 4 * aVal ^ 39 := by congr 2; omega
      _ ≤ 5 * nVal * dVal ^ 38 := h37
      _ = 5 * nVal * dVal ^ (s + 1 + (37 - s)) := by congr 2; omega
      _ = (5 * nVal * dVal ^ (s + 1)) * dVal ^ (37 - s) := by
            rw [pow_add]; ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by norm_num) _)

theorem band_rank_large_cap_38_to_40 :
    ∀ s ∈ ({38, 39, 40} : Finset ℕ),
      let rho : ℚ := (dVal : ℚ) / (nVal : ℚ)
      let a : ℚ := (aVal : ℚ) / (nVal : ℚ)
      let y : ℚ := 1013 / 1000
      (s + 2 : ℚ) * a < (s + 1 : ℚ) * rho * y + (5 / 4) * y⁻¹ ^ (s + 1) ∧
      a ^ (s + 2) < (3 / 2 - (120 / 121 : ℚ) ^ (s + 2) / 4) * rho ^ (s + 1) := by
  intro s hs
  fin_cases hs <;> norm_num

end ArkLib.Research.ProximityGap.Frontier.BandRankOrders
