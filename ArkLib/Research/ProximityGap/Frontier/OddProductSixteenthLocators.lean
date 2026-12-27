/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# The odd-product locator palette at rate one sixteenth (`odd-product-sixteenth-locators.md`)

Standalone Mathlib-only formalization of the affine permutation group `φ_v` on `ZMod 128`, its
simple transitivity on the `16` reserved anchors `a ≡ 0 (mod 8)`, its preservation of the
nine-subset exponent sum `≡ 1 (mod 128)`, and the allocation/table arithmetic from
`docs/research/proximity-gap/odd-product-sixteenth-locators.md`:

1. **`affine_inv9_and_composition`:** on `ZMod 128`, putting `inv9 : ZMod 128 := 57` and
   `phi v j = v * j + (1 - v) * inv9`, verifies `9 * inv9 = 1`,
   `phi v1 (phi v2 j) = phi (v1 * v2) j`, and `phi 1 j = j`.
2. **`affine_preserves_nine_sum`:** for any `v : ZMod 128` and `T : Fin 9 → ZMod 128` with
   `∑ i, T i = 1`, proves `∑ i, phi v (T i) = 1`.
3. **`affine_group_on_reserved_anchors`:** for the `16` units `v = 1 + 8 * b` (`b ∈ 0..15`),
   verifies by `decide` that `b ↦ phi (1 + 8 * b) 0` takes `16` distinct values all satisfying
   `8 ∣ a.val`, that exactly `16` elements of `ZMod 128` satisfy `8 ∣ a.val`, and that each `phi v`
   preserves the predicate `8 ∣ j.val` (hence also the `112`-element complement).
4. **`odd_product_allocation_checks`:** verifies all exact allocation and budget checks at
   `n = 2^30`, `M = 128`, `h = n / M = 8388608`:
   - `112 + 16 = 128`,
   - `g = 11`, `K = 714938`: `K * 11 ≤ h`, `16 * K * 11 + h - 1 ≤ 16 * h`,
     `n - 10 * h + 1 - 11 = 989855734`, `1073741824 < 1084262272`,
   - `g = 12`, `K = 655360`: `K * 12 ≤ h`, `16 * K * 12 + h - 1 ≤ 16 * h`,
     `985235104 < 1073741824`,
   - `g = 10`, `K = 786432`: `K * 10 ≤ h`, `16 * K * 10 + h - 1 ≤ 16 * h`,
     `n - 10 * h + 1 - 10 = 989855735`, `1073741824 < 1112969704`,
   - `g = 5`, `K = 1572864`: `K * 5 ≤ h`, `1733268568 < 2147483648`,
   - `1073740948 < 1073741824 < 1073741956`,
   - `2147483648 - 2128536104 = 18947544`, `989855734 + 7 = 989855741`.

This file does NOT formalize the signed mode integer census producing the quoted candidate counts
(`1084262272`, `2128536104`, `985235104`, `1733268568`, `1073740948`, `1073741956`, `1112969704`,
`1044532172`, `1021595368`, `3393490112`, `2958592`), the single-anchor field equivalence on the
two named primes, or `scripts/probes/probe_odd_product_sixteenth.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.OddProductSixteenthLocators

/-! ### 1. Affine permutation group on `ZMod 128` -/

def inv9 : ZMod 128 := 57

def phi (v j : ZMod 128) : ZMod 128 :=
  v * j + (1 - v) * inv9

private def isReserved (a : ZMod 128) : Bool :=
  a.val % 8 == 0

theorem affine_inv9_and_composition :
    (9 : ZMod 128) * inv9 = 1 ∧
    (∀ v1 v2 j : ZMod 128, phi v1 (phi v2 j) = phi (v1 * v2) j) ∧
    (∀ j : ZMod 128, phi 1 j = j) := by
  refine ⟨by decide, fun v1 v2 j => ?_, fun j => by simp [phi]⟩
  unfold phi
  ring

theorem affine_preserves_nine_sum (v : ZMod 128) (T : Fin 9 → ZMod 128)
    (hsum : ∑ i : Fin 9, T i = 1) :
    ∑ i : Fin 9, phi v (T i) = 1 := by
  unfold phi
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h9 : (9 : ZMod 128) * inv9 = 1 := by decide
  calc v + (9 : ZMod 128) * ((1 - v) * inv9)
      = v + (1 - v) * ((9 : ZMod 128) * inv9) := by ring
    _ = v + (1 - v) * 1 := by rw [h9]
    _ = 1 := by ring

theorem affine_group_on_reserved_anchors :
    ((List.range 16).map fun b => phi (1 + 8 * (b : ZMod 128)) 0).Nodup ∧
    (((List.range 16).map fun b => phi (1 + 8 * (b : ZMod 128)) 0).all isReserved) = true ∧
    ((List.range 128).filter fun a => isReserved (a : ZMod 128)).length = 16 ∧
    ((List.range 16).all fun b =>
      let v : ZMod 128 := 1 + 8 * (b : ZMod 128)
      (List.range 128).all fun j =>
        isReserved (phi v (j : ZMod 128)) == isReserved (j : ZMod 128)) = true := by
  decide

/-! ### 2. Allocation, error-radius, and quoted union-size checks -/

theorem odd_product_allocation_checks :
    let n : ℕ := 2 ^ 30
    let M : ℕ := 128
    let h : ℕ := n / M
    112 + 16 = M ∧
    h = 8388608 ∧
    714938 * 11 ≤ h ∧
    16 * 714938 * 11 + h - 1 ≤ 16 * h ∧
    n - 10 * h + 1 - 11 = 989855734 ∧
    1073741824 < 1084262272 ∧
    655360 * 12 ≤ h ∧
    16 * 655360 * 12 + h - 1 ≤ 16 * h ∧
    985235104 < 1073741824 ∧
    786432 * 10 ≤ h ∧
    16 * 786432 * 10 + h - 1 ≤ 16 * h ∧
    n - 10 * h + 1 - 10 = 989855735 ∧
    1073741824 < 1112969704 ∧
    1572864 * 5 ≤ h ∧
    1733268568 < 2147483648 ∧
    1073740948 < 1073741824 ∧ 1073741824 < 1073741956 ∧
    2147483648 - 2128536104 = 18947544 ∧
    989855734 + 7 = 989855741 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.OddProductSixteenthLocators
