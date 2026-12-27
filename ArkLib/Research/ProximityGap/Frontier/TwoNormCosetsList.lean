/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Exact MCA and list thresholds on 16,384 sites (`two-norm-cosets-list.md`)

Standalone Mathlib-only formalization of the incidence inequality, quartet target-collision
identities over `ZMod 8191[i] / (i^2 + 1)`, and exact parameter checks from
`docs/research/proximity-gap/two-norm-cosets-list.md`:

1. **`nat_le_one_add_choose_two`:** for every `m : ℕ`, proves `m ≤ 1 + Nat.choose m 2`.
2. **`two_norm_cosets_incidence_and_params`:** verifies `p = 8191` prime, `p % 4 = 3`,
   `16384 ∣ 8191^10 - 1`, `-121^2 ≡ 1741 (mod 8191)`, `8 * 1023 = 8184`,
   `16384 - 6 * 1023 = 10246`, `16384 + 6 * 1023 = 22522 < 4 * 5631`,
   `5631 + 5631 + 5630 + 5630 = 22522`, `16384 - 10753 = 5631`, `16384 - 10754 = 5630`,
   `2 * 5377 = 10754`, `16384 - 6 ≥ 1024`, and proves that for any site multiplicities
   `m : Fin 16384 → ℕ` with `∑ x, Nat.choose (m x) 2 ≤ 6 * 1023`, we have
   `∑ x, m x ≤ 22522 < 4 * 5631`, so not all four words can reach `5631` hits.
3. **`quartet_six_targets_fp2`:** working in Gaussian pairs `(a, b) ∈ ZMod 8191 × ZMod 8191`
   with `(a, b) * (c, d) = (a * c - b * d, a * d + b * c)` (modeling `F_{8191^2}`), verifies that
   the four coefficient pairs `((a_j, z_j))` are pairwise distinct, that all six listed targets
   `t_{jk}` are pairwise distinct, and that each satisfies the exact collision equation
   `a_j * (t_{jk} - z_j) = a_k * (t_{jk} - z_k)` over `F_{8191^2}`.

This file does NOT formalize the elliptic-curve point count (`8184`) on `y^2 = x^3 + 3245x + 6342`,
the Vélu/isogeny formulas defining `P, Q`, the radix-two FFT evaluation over the order-16,384
subgroup, the budget-three MCA theorem, or `scripts/probes/probe_norm_two_cosets_list.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.TwoNormCosetsList

/-! ### 1. Pointwise matching vs pair-collision inequality -/

theorem nat_le_one_add_choose_two (m : ℕ) : m ≤ 1 + Nat.choose m 2 := by
  cases m with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ r =>
      have hch : Nat.choose (r + 2) 2 = (r + 2) * (r + 1) / 2 := Nat.choose_two_right (r + 2)
      rw [hch]
      have hmul : 2 * (r + 1) ≤ (r + 2) * (r + 1) := by nlinarith
      omega

/-! ### 2. Incidence safety and domain parameters -/

theorem two_norm_cosets_incidence_and_params :
    Nat.Prime 8191 ∧
    8191 % 4 = 3 ∧
    16384 ∣ 8191 ^ 10 - 1 ∧
    (-(121 : ℤ) ^ 2 - 1741) % 8191 = 0 ∧
    8 * 1023 = 8184 ∧
    16384 - 6 * 1023 = 10246 ∧
    16384 + 6 * 1023 = 22522 ∧
    22522 < 4 * 5631 ∧
    5631 + 5631 + 5630 + 5630 = 22522 ∧
    16384 - 10753 = 5631 ∧
    16384 - 10754 = 5630 ∧
    2 * 5377 = 10754 ∧
    1024 ≤ 16384 - 6 ∧
    (∀ m : Fin 16384 → ℕ,
      (∑ x : Fin 16384, Nat.choose (m x) 2) ≤ 6 * 1023 →
      (∑ x : Fin 16384, m x) < 4 * 5631) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro m hpair
  have hsum :
      ∑ x : Fin 16384, m x ≤ ∑ x : Fin 16384, (1 + Nat.choose (m x) 2) :=
    Finset.sum_le_sum fun x _ => nat_le_one_add_choose_two (m x)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  omega

/-! ### 3. Exact quartet collision targets in `F_{8191}[i] / (i^2 + 1)` -/

private abbrev Fp2 := ZMod 8191 × ZMod 8191

private def fp2Sub (u v : Fp2) : Fp2 := (u.1 - v.1, u.2 - v.2)
private def fp2Mul (u v : Fp2) : Fp2 := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

private def a0 : Fp2 := (0, 0)
private def z0 : Fp2 := (0, 0)
private def a1 : Fp2 := (1, 0)
private def z1 : Fp2 := (7491, 0)
private def a2 : Fp2 := (7443, 1965)
private def z2 : Fp2 := (6189, 8059)
private def a3 : Fp2 := (7443, 6226)
private def z3 : Fp2 := (6189, 132)

private def t01 : Fp2 := (7491, 0)
private def t02 : Fp2 := (6189, 8059)
private def t03 : Fp2 := (6189, 132)
private def t12 : Fp2 := (6302, 6245)
private def t13 : Fp2 := (6302, 1946)
private def t23 : Fp2 := (2150, 0)

theorem quartet_six_targets_fp2 :
    [(a0, z0), (a1, z1), (a2, z2), (a3, z3)].Nodup ∧
    [t01, t02, t03, t12, t13, t23].Nodup ∧
    fp2Mul a0 (fp2Sub t01 z0) = fp2Mul a1 (fp2Sub t01 z1) ∧
    fp2Mul a0 (fp2Sub t02 z0) = fp2Mul a2 (fp2Sub t02 z2) ∧
    fp2Mul a0 (fp2Sub t03 z0) = fp2Mul a3 (fp2Sub t03 z3) ∧
    fp2Mul a1 (fp2Sub t12 z1) = fp2Mul a2 (fp2Sub t12 z2) ∧
    fp2Mul a1 (fp2Sub t13 z1) = fp2Mul a3 (fp2Sub t13 z3) ∧
    fp2Mul a2 (fp2Sub t23 z2) = fp2Mul a3 (fp2Sub t23 z3) := by
  decide

end ArkLib.Research.ProximityGap.Frontier.TwoNormCosetsList
