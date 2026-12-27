/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# Algebraic ratio identities and universal charge-6/8 families on `μ_{2m}`

Standalone Mathlib-only formalization of the exact algebraic identities governing the
exchange ratio `r(i) = (z ^ i - 1) / (z ^ i - z ^ d)` over any field `F` with `z ^ m = -1`
(covering `n = 2m`, including `n = 16, 32, 64, 128, 256` and BLS12-381 `ZMod P_BLS`):

1. **`ratio_reflection`:** whenever `z ^ x * z ^ y = z ^ d`, `r x * r y = (z ^ d)⁻¹`.
2. **`ratio_antipodal_collapse`:** when `z ^ m = -1`,
   `r x * r (x + m) = ((z ^ 2) ^ x - 1) / ((z ^ 2) ^ x - (z ^ 2) ^ d)`.
3. **`ratio_doubling`:** when `z ^ m = -1` and `z ^ x * z ^ y = z ^ d`,
   `r x * r (2 * y) = r (2 * x) * r (m + y)`.
   *(Numerically explains `100%` of all `5,782` non-reflected pair collisions checked across
   `n = 16, 32, 64` and all `7` BLS12-381 `n = 256` Galois orbits, combined with reflection.)*
4. **`ratio_consecutive_triple`:** `r a * r (a + d) * r (a + 2 * d) = (z ^ (a + 2 * d) - 1) /
   (z ^ (2 * d) * (z ^ a - z ^ d))`.
5. **`universal_triple_family_six`:** for any `d ≥ 1` and `z ^ m = -1`, the three triples
   `{2d, m + 2d, m + 3d}`, `{3d, 4d, m + 3d}`, `{4d, 5d, 6d}` share the exact ratio product
   `(z ^ (3 * d) + 1) / z ^ (3 * d)` (realizing the observed `d = 1` maximum `2 + 2 + 2 = 6`
   across all `n = 16, 32, 64, 128, 256`).
6. **`universal_even_triple_extra_two`:** for any even `d = 2 * k` with `m = 2 * q` and
   `z ^ m = -1`, the two additional antipodal-collapse triples
   `{2d, q + 3k, 3q + 3k}` and `{5k, 6d, m + 5k}` match the same product
   `(z ^ (3 * d) + 1) / z ^ (3 * d)` (combining with `universal_triple_family_six` to realize
   the observed `1 + 2 + 1 + 2 + 2 = 8` maximum across `d = 2, 4, 8, 16` at `n = 256` and
   `d = 2, 4` at `n = 64`).

Note: Standalone structural identities; they do not by themselves upper-bound the charge of
arbitrary triples (and do not alter `RankReview.listAnswer`).
-/

set_option autoImplicit false

namespace ProximityGap.ExchangePairIdentities

section Identities

variable {F : Type*} [Field F]

/-- Normalized site ratio `r_z(d, i) = (z ^ i - 1) / (z ^ i - z ^ d)`. -/
def siteRatio (z : F) (d i : ℕ) : F :=
  (z ^ i - 1) / (z ^ i - z ^ d)

/-- Reflection identity: if `z ^ x * z ^ y = z ^ d`, then `r(x) * r(y) = (z ^ d)⁻¹`. -/
theorem ratio_reflection {z : F} {d x y : ℕ}
    (hxy : z ^ x * z ^ y = z ^ d)
    (hx : z ^ x ≠ z ^ d) (hy : z ^ y ≠ z ^ d) (hz : z ≠ 0) :
    siteRatio z d x * siteRatio z d y = (z ^ d)⁻¹ := by
  unfold siteRatio
  have h1 : z ^ x - z ^ d ≠ 0 := sub_ne_zero.mpr hx
  have h2 : z ^ y - z ^ d ≠ 0 := sub_ne_zero.mpr hy
  have hd : z ^ d ≠ 0 := pow_ne_zero d hz
  have hnum : (z ^ x - 1) * (z ^ y - 1) = z ^ d - z ^ x - z ^ y + 1 := by
    linear_combination hxy
  have hden : (z ^ x - z ^ d) * (z ^ y - z ^ d) = z ^ d * (z ^ d - z ^ x - z ^ y + 1) := by
    linear_combination hxy
  rw [div_mul_div_comm, hnum, hden]
  have hfac : z ^ d - z ^ x - z ^ y + 1 ≠ 0 := fun h0 => by
    have : (z ^ x - z ^ d) * (z ^ y - z ^ d) = 0 := by rw [hden, h0, mul_zero]
    exact mul_ne_zero h1 h2 this
  field_simp [hd, hfac]

/-- Antipodal collapse identity: when `z ^ m = -1`,
`r(x) * r(x + m) = ((z ^ 2) ^ x - 1) / ((z ^ 2) ^ x - (z ^ 2) ^ d)`. -/
theorem ratio_antipodal_collapse {z : F} {m d x : ℕ}
    (hm : z ^ m = -1)
    (hx : z ^ x ≠ z ^ d) (hxm : z ^ (x + m) ≠ z ^ d) :
    siteRatio z d x * siteRatio z d (x + m) =
      ((z ^ 2) ^ x - 1) / ((z ^ 2) ^ x - (z ^ 2) ^ d) := by
  unfold siteRatio
  have hpow : z ^ (x + m) = -(z ^ x) := by rw [pow_add, hm]; ring
  rw [hpow, div_mul_div_comm]
  have h1 : z ^ x - z ^ d ≠ 0 := sub_ne_zero.mpr hx
  have h2 : -(z ^ x) - z ^ d ≠ 0 := by rw [← hpow]; exact sub_ne_zero.mpr hxm
  have hx2 : (z ^ 2) ^ x = (z ^ x) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  have hd2 : (z ^ 2) ^ d = (z ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  have hnum : (z ^ x - 1) * (-(z ^ x) - 1) = -((z ^ 2) ^ x - 1) := by rw [hx2]; ring
  have hden : (z ^ x - z ^ d) * (-(z ^ x) - z ^ d) = -((z ^ 2) ^ x - (z ^ 2) ^ d) := by
    rw [hx2, hd2]; ring
  rw [hnum, hden, neg_div_neg_eq]

/-- Doubling identity: when `z ^ m = -1` and `z ^ x * z ^ y = z ^ d`,
`r(x) * r(2y) = r(2x) * r(m + y)`. -/
theorem ratio_doubling {z : F} {m d x y : ℕ}
    (hm : z ^ m = -1) (hxy : z ^ x * z ^ y = z ^ d)
    (hx : z ^ x ≠ z ^ d) (h2y : z ^ (2 * y) ≠ z ^ d)
    (h2x : z ^ (2 * x) ≠ z ^ d) (hmy : z ^ (m + y) ≠ z ^ d) :
    siteRatio z d x * siteRatio z d (2 * y) =
      siteRatio z d (2 * x) * siteRatio z d (m + y) := by
  unfold siteRatio
  have h1 : z ^ x - z ^ d ≠ 0 := sub_ne_zero.mpr hx
  have h2 : z ^ (2 * y) - z ^ d ≠ 0 := sub_ne_zero.mpr h2y
  have h3 : z ^ (2 * x) - z ^ d ≠ 0 := sub_ne_zero.mpr h2x
  have h4 : z ^ (m + y) - z ^ d ≠ 0 := sub_ne_zero.mpr hmy
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)]
  have hmy_eq : z ^ (m + y) = -(z ^ y) := by rw [pow_add, hm]; ring
  have h2x_eq : z ^ (2 * x) = (z ^ x) ^ 2 := by rw [mul_comm, pow_mul]
  have h2y_eq : z ^ (2 * y) = (z ^ y) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hmy_eq, h2x_eq, h2y_eq, ← hxy]
  ring

/-- Consecutive triple telescoping identity:
`r(a) * r(a + d) * r(a + 2d) = (z ^ (a + 2d) - 1) / (z ^ (2d) * (z ^ a - z ^ d))`. -/
theorem ratio_consecutive_triple {z : F} {a d : ℕ}
    (ha : z ^ a ≠ 1) (had0 : z ^ a ≠ z ^ d)
    (had : z ^ (a + d) ≠ z ^ d) (ha2d : z ^ (a + 2 * d) ≠ z ^ d)
    (hz : z ≠ 0) :
    siteRatio z d a * siteRatio z d (a + d) * siteRatio z d (a + 2 * d) =
      (z ^ (a + 2 * d) - 1) / (z ^ (2 * d) * (z ^ a - z ^ d)) := by
  unfold siteRatio
  have hzd : z ^ d ≠ 0 := pow_ne_zero d hz
  have h0 : z ^ a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have h1 : z ^ a - z ^ d ≠ 0 := sub_ne_zero.mpr had0
  have h2 : z ^ (a + d) - z ^ d ≠ 0 := sub_ne_zero.mpr had
  have h3 : z ^ (a + 2 * d) - z ^ d ≠ 0 := sub_ne_zero.mpr ha2d
  have hpd : z ^ (a + d) = z ^ a * z ^ d := pow_add z a d
  have hp2d : z ^ (a + 2 * d) = z ^ a * z ^ d * z ^ d := by
    rw [show a + 2 * d = a + d + d by omega, pow_add, pow_add]
  have hz2d : z ^ (2 * d) = z ^ d * z ^ d := by rw [two_mul, pow_add]
  rw [hpd, hp2d, hz2d]
  have h2' : z ^ a * z ^ d - z ^ d ≠ 0 := by rwa [← hpd]
  have h3' : z ^ a * z ^ d * z ^ d - z ^ d ≠ 0 := by rwa [← hp2d]
  rw [div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2') h3')
      (mul_ne_zero (mul_ne_zero hzd hzd) h1)]
  ring

/-- Universal triple family of total charge `6` for any `d ≥ 1` and `z ^ m = -1`:
`{2d, m + 2d, m + 3d}`, `{3d, 4d, m + 3d}`, `{4d, 5d, 6d}` all evaluate to
`(z ^ (3d) + 1) / z ^ (3d)`. -/
theorem universal_triple_family_six {z : F} {m d : ℕ}
    (hm : z ^ m = -1) (hz : z ≠ 0)
    (h1 : z ^ d ≠ 1) (h2 : z ^ (2 * d) ≠ 1) (h3 : z ^ (3 * d) ≠ 1)
    (h5 : z ^ (5 * d) ≠ 1)
    (h1n : z ^ d ≠ -1) (h2n : z ^ (2 * d) ≠ -1) (h3n : z ^ (3 * d) ≠ -1) :
    let target := (z ^ (3 * d) + 1) / z ^ (3 * d)
    siteRatio z d (2 * d) * siteRatio z d (m + 2 * d) * siteRatio z d (m + 3 * d) = target ∧
    siteRatio z d (3 * d) * siteRatio z d (4 * d) * siteRatio z d (m + 3 * d) = target ∧
    siteRatio z d (4 * d) * siteRatio z d (5 * d) * siteRatio z d (6 * d) = target := by
  dsimp only
  unfold siteRatio
  set w := z ^ d
  have hw : w ≠ 0 := pow_ne_zero d hz
  have h2w : z ^ (2 * d) = w ^ 2 := by rw [mul_comm, pow_mul]
  have h3w : z ^ (3 * d) = w ^ 3 := by rw [mul_comm, pow_mul]
  have h4w : z ^ (4 * d) = w ^ 4 := by rw [mul_comm, pow_mul]
  have h5w : z ^ (5 * d) = w ^ 5 := by rw [mul_comm, pow_mul]
  have h6w : z ^ (6 * d) = w ^ 6 := by rw [mul_comm, pow_mul]
  have hm2 : z ^ (m + 2 * d) = -(w ^ 2) := by rw [pow_add, hm, h2w]; ring
  have hm3 : z ^ (m + 3 * d) = -(w ^ 3) := by rw [pow_add, hm, h3w]; ring
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hw2 : w ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (by rwa [← h2w])
  have hw3 : w ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr (by rwa [← h3w])
  have hw5 : w ^ 5 - 1 ≠ 0 := sub_ne_zero.mpr (by rwa [← h5w])
  have hw1p : w + 1 ≠ 0 := fun h => h1n (eq_neg_of_add_eq_zero_left h)
  have hw2p : w ^ 2 + 1 ≠ 0 := fun h => h2n (by rw [h2w]; exact eq_neg_of_add_eq_zero_left h)
  have hw3p : w ^ 3 + 1 ≠ 0 := fun h => h3n (by rw [h3w]; exact eq_neg_of_add_eq_zero_left h)
  have hd2 : w ^ 2 - w ≠ 0 := by
    rw [show w ^ 2 - w = w * (w - 1) by ring]; exact mul_ne_zero hw hw1
  have hd3 : w ^ 3 - w ≠ 0 := by
    rw [show w ^ 3 - w = w * (w ^ 2 - 1) by ring]; exact mul_ne_zero hw hw2
  have hd4 : w ^ 4 - w ≠ 0 := by
    rw [show w ^ 4 - w = w * (w ^ 3 - 1) by ring]; exact mul_ne_zero hw hw3
  have hd5 : w ^ 5 - w ≠ 0 := by
    rw [show w ^ 5 - w = w * (w ^ 2 - 1) * (w ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero hw hw2) hw2p
  have hd6 : w ^ 6 - w ≠ 0 := by
    rw [show w ^ 6 - w = w * (w ^ 5 - 1) by ring]; exact mul_ne_zero hw hw5
  have hdm2 : -(w ^ 2) - w ≠ 0 := by
    rw [show -(w ^ 2) - w = -(w * (w + 1)) by ring]; exact neg_ne_zero.mpr (mul_ne_zero hw hw1p)
  have hdm3 : -(w ^ 3) - w ≠ 0 := by
    rw [show -(w ^ 3) - w = -(w * (w ^ 2 + 1)) by ring]; exact neg_ne_zero.mpr (mul_ne_zero hw hw2p)
  rw [h2w, h3w, h4w, h5w, h6w, hm2, hm3]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hd2 hdm2) hdm3) (pow_ne_zero 3 hw)]
    ring
  · rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hd3 hd4) hdm3) (pow_ne_zero 3 hw)]
    ring
  · rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hd4 hd5) hd6) (pow_ne_zero 3 hw)]
    ring

/-- Two additional antipodal-collapse triples for even `d = 2 * k` when `m = 2 * q` and
`z ^ m = -1`: `{2d, q + 3k, 3q + 3k}` and `{5k, 6d, m + 5k}` also evaluate to
`(z ^ (3d) + 1) / z ^ (3d)`, combining with `universal_triple_family_six` to reach total
charge `8` (`1 + 2 + 1 + 2 + 2`). -/
theorem universal_even_triple_extra_two {z : F} {q k : ℕ}
    (hm : z ^ (2 * q) = -1) (hz : z ≠ 0)
    (ha1 : z ^ (2 * (2 * k)) ≠ z ^ (2 * k))
    (ha2 : z ^ (q + 3 * k) ≠ z ^ (2 * k))
    (ha3 : z ^ (3 * q + 3 * k) ≠ z ^ (2 * k))
    (hb1 : z ^ (5 * k) ≠ z ^ (2 * k))
    (hb2 : z ^ (6 * (2 * k)) ≠ z ^ (2 * k))
    (hb3 : z ^ (2 * q + 5 * k) ≠ z ^ (2 * k))
    (h2kn : z ^ (2 * k) ≠ -1) (h6k : z ^ (6 * k) ≠ 1) :
    let d := 2 * k
    let target := (z ^ (3 * d) + 1) / z ^ (3 * d)
    siteRatio z d (2 * d) * siteRatio z d (q + 3 * k) * siteRatio z d (3 * q + 3 * k) = target ∧
    siteRatio z d (5 * k) * siteRatio z d (6 * d) * siteRatio z d (2 * q + 5 * k) = target := by
  dsimp only
  have h3q : 3 * q + 3 * k = (q + 3 * k) + 2 * q := by omega
  have h2q : 2 * q + 5 * k = 5 * k + 2 * q := by omega
  have hc1 := ratio_antipodal_collapse (z := z) (m := 2 * q) (d := 2 * k) (x := q + 3 * k) hm
    ha2 (h3q ▸ ha3)
  have hc2 := ratio_antipodal_collapse (z := z) (m := 2 * q) (d := 2 * k) (x := 5 * k) hm
    hb1 (h2q ▸ hb3)
  set w := z ^ (2 * k)
  have hw : w ≠ 0 := pow_ne_zero (2 * k) hz
  have hsq_q3k : (z ^ 2) ^ (q + 3 * k) = -(w ^ 3) := by
    rw [pow_add, ← pow_mul z 2 q, hm, ← pow_mul z 2 (3 * k),
      show 2 * (3 * k) = 2 * k * 3 by omega, pow_mul]
    ring
  have hsq_5k : (z ^ 2) ^ (5 * k) = w ^ 5 := by
    rw [← pow_mul, show 2 * (5 * k) = 2 * k * 5 by omega, pow_mul]
  have hsq_2k : (z ^ 2) ^ (2 * k) = w ^ 2 := by
    rw [← pow_mul, show 2 * (2 * k) = 2 * k * 2 by omega, pow_mul]
  have h2d : z ^ (2 * (2 * k)) = w ^ 2 := by
    rw [show 2 * (2 * k) = 2 * k * 2 by omega, pow_mul]
  have h3d : z ^ (3 * (2 * k)) = w ^ 3 := by
    rw [show 3 * (2 * k) = 2 * k * 3 by omega, pow_mul]
  have h6d : z ^ (6 * (2 * k)) = w ^ 6 := by
    rw [show 6 * (2 * k) = 2 * k * 6 by omega, pow_mul]
  have hw1p : w + 1 ≠ 0 := fun h => h2kn (eq_neg_of_add_eq_zero_left h)
  have hw3 : w ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr (by
    rw [show w ^ 3 = z ^ (6 * k) by rw [← pow_mul]; ring_nf]; exact h6k)
  have hda1 : w ^ 2 - w ≠ 0 := by rw [← h2d]; exact sub_ne_zero.mpr ha1
  have hdb2 : w ^ 6 - w ≠ 0 := by rw [← h6d]; exact sub_ne_zero.mpr hb2
  have hden1 : -(w ^ 3) - w ^ 2 ≠ 0 := by
    rw [show -(w ^ 3) - w ^ 2 = -(w ^ 2 * (w + 1)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hw) hw1p)
  have hden2 : w ^ 5 - w ^ 2 ≠ 0 := by
    rw [show w ^ 5 - w ^ 2 = w ^ 2 * (w ^ 3 - 1) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hw) hw3
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, h3q, hc1, hsq_q3k, hsq_2k]
    unfold siteRatio
    rw [h2d, h3d]
    have hwk : z ^ (2 * k) = w := rfl
    rw [hwk, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hda1 hden1) (pow_ne_zero 3 hw)]
    ring
  · rw [mul_comm (siteRatio z (2 * k) (5 * k)) _, mul_assoc, h2q, hc2, hsq_5k, hsq_2k]
    unfold siteRatio
    rw [h6d, h3d]
    have hwk : z ^ (2 * k) = w := rfl
    rw [hwk, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hdb2 hden2) (pow_ne_zero 3 hw)]
    ring

end Identities

end ProximityGap.ExchangePairIdentities
