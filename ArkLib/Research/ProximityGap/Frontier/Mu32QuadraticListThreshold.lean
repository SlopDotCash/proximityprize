/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Half-rate list threshold on budget-three quadratic fields (`mu32-quadratic-list-threshold.md`)

Standalone Mathlib-only verification of the budget-three characteristic floor, quoted real-norm
bounds, concrete quadratic prime witness, and primitive 32nd root-of-unity check over
`ZMod p[i] / (i^2 + 1)` from `docs/research/proximity-gap/mu32-quadratic-list-threshold.md`:

1. **`budget_three_char_floor`:** for any `p : ℕ`, `p^2 / 2^128 = 3` implies `3 * 2^128 ≤ p^2`
   and `2^58 < p` (in fact `2^62 < p`, covering all three norm rows).
2. **`real_norm_table_bounds`:** verifies on the 12 quoted upper bounds from
   `mu32-quadratic-list-threshold.md` that degree-7 entries are `< 2^55`, degree-8 entries are
   `< 2^58`, and degree-9 entries are `< 2^62`.
3. **`quadratic_example_prime_and_params`:** for `p = 32075779469025367711`:
   - verifies `p - 1 = 2 * 3^33 * 5 * 577`, `p % 32 = 31`, `32 ∣ p^2 - 1`, `p^2 / 2^128 = 3`,
   - checks `23 + 23 + 23 = 69`, `22 + 22 + 22 + 24 = 90`, `10 * 2 = 2 * 5`, and
     `2^55 < 2^58` / `2^58 < 2^62`.
4. **`primitive_root_32_order`:** in Gaussian pairs `ZMod p × ZMod p` with
   `(a, b) * (c, d) = (a * c - b * d, a * d + b * c)` (modeling `F_p[i] / (i^2 + 1)` since
   `p % 4 = 3`), proves `w^16 = (-1, 0)` (and `w^32 = (1, 0)`) for
   `w = (16629418864431511969, 2037220815422007292)`, certifying exact multiplicative order `32`
   in `F_{p^2}^×` once `p` is prime (primality via Lucas witness `3` is NOT proved in Lean here).

This file does NOT formalize the Lucas primality proof for `p`, the cyclotomic real-norm theory
in `Q(z + z^{-1})`, the outward-rounded chord enclosures producing the 12 table entries, the
char-0 list census, or `scripts/probes/probe_mu32_real_ratio_list.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Mu32QuadraticListThreshold

/-! ### 1. Budget-three characteristic floor -/

theorem budget_three_char_floor (p : ℕ) (hbud : p ^ 2 / 2 ^ 128 = 3) :
    3 * 2 ^ 128 ≤ p ^ 2 ∧ 2 ^ 62 < p ∧ 2 ^ 58 < p := by
  have hlo : 3 * 2 ^ 128 ≤ p ^ 2 := by
    have hdiv : 3 ≤ p ^ 2 / 2 ^ 128 := by omega
    have := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ 128)).mp hdiv
    linarith
  have h62 : 2 ^ 62 < p := by
    by_contra h
    have hp : p ≤ 2 ^ 62 := by omega
    have hsq : p ^ 2 ≤ (2 ^ 62) ^ 2 := Nat.pow_le_pow_left hp 2
    norm_num at hsq
    omega
  exact ⟨hlo, h62, by omega⟩

/-! ### 2. Quoted real-norm table bounds -/

private def deg7 : List ℕ :=
  [19561580063987177, 11561597619970768, 5116980105937572, 1120639691640870]
private def deg8 : List ℕ :=
  [268152960297124166, 141775658581013095, 32964912186595142, 11989060075558410]
private def deg9 : List ℕ :=
  [2329184286403090056, 1492758234415140114, 207629848481886380, 112307715542000118]

theorem real_norm_table_bounds :
    deg7.all (· < 2 ^ 55) = true ∧
    deg8.all (· < 2 ^ 58) = true ∧
    deg9.all (· < 2 ^ 62) = true := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### 3. Concrete quadratic prime parameters -/

private abbrev pEx : ℕ := 32075779469025367711

theorem quadratic_example_prime_and_params :
    pEx - 1 = 2 * 3 ^ 33 * 5 * 577 ∧
    pEx % 32 = 31 ∧
    pEx % 4 = 3 ∧
    32 ∣ pEx ^ 2 - 1 ∧
    pEx ^ 2 / 2 ^ 128 = 3 ∧
    23 + 23 + 23 = 69 ∧
    22 + 22 + 22 + 24 = 90 ∧
    10 * 16 = 5 * 32 := by
  norm_num

/-! ### 4. Order-32 root witness in `ZMod pEx[i] / (i^2 + 1)` -/

private abbrev Gp := ZMod pEx × ZMod pEx

private def gMul (u v : Gp) : Gp := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
private def gPow (u : Gp) : ℕ → Gp
  | 0 => (1, 0)
  | n + 1 => gMul (gPow u n) u

private def wEx : Gp := (16629418864431511969, 2037220815422007292)

theorem primitive_root_32_order :
    gPow wEx 16 = (-1, 0) ∧ gPow wEx 32 = (1, 0) := by
  decide

end ArkLib.Research.ProximityGap.Frontier.Mu32QuadraticListThreshold
