/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Cayley opposite-value ratios and unit identities on `μ_{4q}`

Standalone Mathlib-only formalization of the algebraic core of
`docs/research/proximity-gap/bls-opposite-separation.md` (lines `18–45` and `125–145`) over any
field `F` with a root `z : F` satisfying `z ^ (2 * q) = -1` (covering `μ_256` at `q = 64`,
including BLS12-381 `ZMod P_BLS`, and `μ_128` at `q = 32`):

1. **`cayley_neg_exp`, `cayley_half_sub`, `cayley_quarter`:** for `c a = (1 + z ^ a) / (1 - z ^ a)`,
   - `c (4 * q - a) = -c a` (`a ≤ 4 * q`),
   - `c (2 * q - a) = -(c a)⁻¹` (`a ≤ 2 * q`),
   - `c q = z ^ q` (when `(2 : F) ≠ 0`).
2. **`locator_ratio_fourth_eq_cayley_prod`:** for any `T ⊆ (Ico 1 (4 * q)).erase (2 * q)`, setting
   `pairOcc T q a = (T ∩ {a, 4 * q - a}).card` and
   `diffOcc T q b = (pairOcc T q b : ℤ) - (pairOcc T q (2 * q - b) : ℤ)`,
   `((∏ a ∈ T, (-1 - z ^ a)) / (∏ a ∈ T, (1 - z ^ a))) ^ 4 =`
   `∏ b ∈ Ico 1 q, (cayley z b) ^ (4 * diffOcc T q b)`.
3. **`equal_or_neg_locator_ratio_relation`:** if two subsets `T, T'` have equal or opposite
   ratios `L_T(-1) / L_T(1) = ± L_{T'}(-1) / L_{T'}(1)`, then
   `∏ b ∈ Ico 1 q, (cayley z b) ^ (4 * (diffOcc T q b - diffOcc T' q b)) = 1`
   and `|diffOcc T q b - diffOcc T' q b| ≤ 4` for every `b ∈ Ico 1 q`.
4. **`parity_occ_sum_mod_two`:** `(pairOcc T q q : ℤ) + ∑ b ∈ Ico 1 q, diffOcc T q b` is
   congruent to `(T.card : ℤ)` modulo `2`.
5. **`cayley_geom_sum` & `cayley_inv_geom_sum`:** for any `w` with `w ^ h = -1` and `w ≠ ±1`,
   `(1 + w) / (1 - w) = ∑ r ∈ range (h + 1), w ^ r`, and when `Even h` (covering all orders
   `2 * h` divisible by `4`, e.g. `8, 16, 32, 64, 128, 256`),
   `(1 - w) / (1 + w) = ∑ r ∈ range (h + 1), (-w) ^ r`, showing that `cayley` values are units
   in the cyclotomic ring `ℤ[z]` (without needing any lattice certificate).
6. **`cayley_real_symm`:** for `w = z ^ j` (`w ≠ 1`) and `i ^ 2 = -1`, `i * (1 + w) / (1 - w)`
   is invariant under inversion `(i, w) ↦ (-i, w⁻¹)`.

Note: Standalone algebraic identities; they do not formalize the integer Gram-Schmidt/LLL
lattice certificates (`bls_opposite_units.json`), the characteristic-zero cotangent product
bound (`< 2 ^ 225`), or modify `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.OppositeRatioUnits

open Finset
open scoped BigOperators

section CayleyIdentities

variable {F : Type*} [Field F]

/-- The Cayley opposite-value factor `c_a = (1 + z ^ a) / (1 - z ^ a)`. -/
def cayley (z : F) (a : ℕ) : F :=
  (1 + z ^ a) / (1 - z ^ a)

/-- Helper: `z ^ (4 * q) = 1` from `z ^ (2 * q) = -1`. -/
private lemma pow_four_q_eq_one {z : F} {q : ℕ} (h2q : z ^ (2 * q) = -1) :
    z ^ (4 * q) = 1 := by
  rw [show 4 * q = 2 * q * 2 by ring, pow_mul, h2q]; ring

/-- Helper: `z ≠ 0` from `z ^ (2 * q) = -1` (when `0 < q`). -/
private lemma ne_zero_of_pow_neg_one {z : F} {q : ℕ} (hq : 0 < q) (h2q : z ^ (2 * q) = -1) :
    z ≠ 0 := by
  intro hz; subst hz
  rw [zero_pow (by omega)] at h2q
  exact zero_ne_one (by linear_combination -h2q)

/-- Helper: `z ^ (4 * q - a) = (z ^ a)⁻¹` when `z ^ (2 * q) = -1`, `0 < q`, `a ≤ 4 * q`. -/
private lemma pow_four_q_sub {z : F} {q a : ℕ} (hq : 0 < q) (h2q : z ^ (2 * q) = -1)
    (ha : a ≤ 4 * q) : z ^ (4 * q - a) = (z ^ a)⁻¹ := by
  have hz := ne_zero_of_pow_neg_one hq h2q
  have hza : z ^ a ≠ 0 := pow_ne_zero a hz
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add, show 4 * q - a + a = 4 * q by omega, pow_four_q_eq_one h2q]

/-- Helper: `z ^ (2 * q - a) = -(z ^ a)⁻¹` when `z ^ (2 * q) = -1`, `0 < q`, `a ≤ 2 * q`. -/
private lemma pow_two_q_sub {z : F} {q a : ℕ} (hq : 0 < q) (h2q : z ^ (2 * q) = -1)
    (ha : a ≤ 2 * q) : z ^ (2 * q - a) = -(z ^ a)⁻¹ := by
  have hz := ne_zero_of_pow_neg_one hq h2q
  have hza : z ^ a ≠ 0 := pow_ne_zero a hz
  refine mul_right_cancel₀ hza ?_
  rw [← pow_add, show 2 * q - a + a = 2 * q by omega, h2q, neg_mul, inv_mul_cancel₀ hza]

/-- Negation symmetry: `c (4 * q - a) = -c a`. -/
theorem cayley_neg_exp {z : F} {q a : ℕ} (hq : 0 < q) (h2q : z ^ (2 * q) = -1)
    (ha : a ≤ 4 * q) (hne1 : z ^ a ≠ 1) :
    cayley z (4 * q - a) = -cayley z a := by
  unfold cayley
  have hza : z ^ a ≠ 0 := pow_ne_zero a (ne_zero_of_pow_neg_one hq h2q)
  rw [pow_four_q_sub hq h2q ha]
  have hd1 : 1 - z ^ a ≠ 0 := sub_ne_zero.mpr hne1.symm
  have hd2 : 1 - (z ^ a)⁻¹ ≠ 0 := by
    intro h0
    have : (z ^ a)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    exact hne1 (by simpa using congrArg Inv.inv this)
  field_simp [hza, hd1, hd2]
  ring

/-- Complement symmetry: `c (2 * q - a) = -(c a)⁻¹`. -/
theorem cayley_half_sub {z : F} {q a : ℕ} (hq : 0 < q) (h2q : z ^ (2 * q) = -1)
    (ha : a ≤ 2 * q) (hne1 : z ^ a ≠ 1) (hnen1 : z ^ a ≠ -1) :
    cayley z (2 * q - a) = -(cayley z a)⁻¹ := by
  unfold cayley
  have hza : z ^ a ≠ 0 := pow_ne_zero a (ne_zero_of_pow_neg_one hq h2q)
  rw [pow_two_q_sub hq h2q ha]
  have hd1 : 1 - z ^ a ≠ 0 := sub_ne_zero.mpr hne1.symm
  have hp1 : 1 + z ^ a ≠ 0 := fun h => hnen1 (by linear_combination h)
  have hd2 : 1 - -(z ^ a)⁻¹ ≠ 0 := by
    intro h0
    have : (z ^ a)⁻¹ = -1 := by linear_combination h0
    exact hnen1 (by simpa using congrArg Inv.inv this)
  rw [inv_div]
  field_simp [hza, hd1, hp1, hd2]
  ring

/-- Quarter-order evaluation: `c q = z ^ q` when `z ^ (2 * q) = -1` and `2 ≠ 0`. -/
theorem cayley_quarter {z : F} {q : ℕ} (h2q : z ^ (2 * q) = -1) (h2 : (2 : F) ≠ 0) :
    cayley z q = z ^ q := by
  unfold cayley
  have hsq : (z ^ q) ^ 2 = -1 := by rw [← pow_mul, mul_comm, h2q]
  have hne1 : 1 - z ^ q ≠ 0 := by
    intro h0
    have hq1 : z ^ q = 1 := (sub_eq_zero.mp h0).symm
    rw [hq1, one_pow] at hsq
    exact h2 (by linear_combination hsq)
  rw [div_eq_iff hne1]
  linear_combination hsq

/-- Geometric-sum witness that `(1 + w) / (1 - w)` is an algebraic integer when `w ^ h = -1`. -/
theorem cayley_geom_sum {w : F} {h : ℕ} (hh : w ^ h = -1) (hw1 : w ≠ 1) :
    (1 + w) / (1 - w) = ∑ r ∈ Finset.range (h + 1), w ^ r := by
  have hne : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  rw [div_eq_iff hne]
  have htel : (∑ r ∈ Finset.range (h + 1), w ^ r) * (1 - w) = 1 - w ^ (h + 1) := by
    simpa [mul_comm] using mul_neg_geom_sum w (h + 1)
  rw [htel, pow_succ, hh]; ring

/-- Geometric-sum witness that `(1 - w) / (1 + w)` is an algebraic integer when `w ^ h = -1`
and `Even h` (covering all roots of `2`-power order `≥ 4`, i.e., `2 * h` divisible by `4`). -/
theorem cayley_inv_geom_sum {w : F} {h : ℕ} (hh : w ^ h = -1) (heven : Even h) (hwm1 : w ≠ -1) :
    (1 - w) / (1 + w) = ∑ r ∈ Finset.range (h + 1), (-w) ^ r := by
  have hne : 1 + w ≠ 0 := fun h0 => hwm1 (by linear_combination h0)
  rw [div_eq_iff hne]
  have htel : (∑ r ∈ Finset.range (h + 1), (-w) ^ r) * (1 + w) = 1 - (-w) ^ (h + 1) := by
    have := mul_neg_geom_sum (-w) (h + 1)
    simpa [sub_neg_eq_add, mul_comm] using this
  have hneg_h : (-w) ^ h = -1 := by
    rw [neg_eq_neg_one_mul, mul_pow, heven.neg_one_pow, one_mul, hh]
  rw [htel, pow_succ, hneg_h]
  ring

/-- Reality symmetry: for `i ^ 2 = -1` and `w ≠ 0, 1`, `i * (1 + w) / (1 - w)` is fixed by
`(i, w) ↦ (-i, w⁻¹)`. -/
theorem cayley_real_symm {i w : F} (hw : w ≠ 0) (hw1 : w ≠ 1) :
    (-i) * ((1 + w⁻¹) / (1 - w⁻¹)) = i * ((1 + w) / (1 - w)) := by
  have hd1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hd2 : 1 - w⁻¹ ≠ 0 := by
    intro h0
    have : w⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    exact hw1 (by simpa using congrArg Inv.inv this)
  field_simp [hw, hd1, hd2]
  ring

/-- Pair occupancy `x_a(T) = |T ∩ {a, 4q - a}|`. -/
def pairOcc (T : Finset ℕ) (q a : ℕ) : ℕ :=
  (T.filter (fun x => x = a ∨ x = 4 * q - a)).card

/-- Sibling occupancy difference `d_b(T) = x_b(T) - x_{2q - b}(T)`. -/
def diffOcc (T : Finset ℕ) (q b : ℕ) : ℤ :=
  (pairOcc T q b : ℤ) - (pairOcc T q (2 * q - b) : ℤ)

/-- Helper: every `a ∈ T` contributes `(-1 - z ^ a) / (1 - z ^ a) = -cayley z a`. -/
private lemma neg_factor_div (z : F) (a : ℕ) :
    (-1 - z ^ a) / (1 - z ^ a) = -cayley z a := by
  unfold cayley; ring

/-- Helper: raising `(-1 - z ^ a) / (1 - z ^ a)` to the `4`th power equals `(cayley z a) ^ 4`. -/
private lemma factor_pow_four (z : F) (a : ℕ) :
    ((-1 - z ^ a) / (1 - z ^ a)) ^ 4 = (cayley z a) ^ 4 := by
  rw [neg_factor_div]; ring

/-- Helper: partitioning `T ⊆ (Ico 1 (4 * q)).erase (2 * q)` into pairs `{a, 4 * q - a}` for
`1 ≤ a < 2 * q`. -/
private lemma sum_over_pairs {M : Type*} [CommMonoid M]
    {q : ℕ} (T : Finset ℕ) (hT : T ⊆ (Finset.Ico 1 (4 * q)).erase (2 * q))
    (f : ℕ → M) :
    ∏ x ∈ T, f x =
      ∏ a ∈ Finset.Ico 1 (2 * q), ∏ x ∈ T.filter (fun x => x = a ∨ x = 4 * q - a), f x := by
  let P : ℕ → Finset ℕ := fun a => T.filter (fun x => x = a ∨ x = 4 * q - a)
  have hdisj : ((Finset.Ico 1 (2 * q)) : Set ℕ).PairwiseDisjoint P := by
    intro a ha b hb hne
    have ham := Finset.mem_Ico.mp ha
    have hbm := Finset.mem_Ico.mp hb
    refine Finset.disjoint_filter.mpr fun x _ hxa hxb => ?_
    omega
  have hunion : (Finset.Ico 1 (2 * q)).biUnion P = T := by
    ext x; simp only [P, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hx, _⟩; exact hx
    · intro hx
      have hm := Finset.mem_erase.mp (hT hx)
      have hico := Finset.mem_Ico.mp hm.2
      by_cases hlt : x < 2 * q
      · exact ⟨x, ⟨hico.1, hlt⟩, hx, Or.inl rfl⟩
      · exact ⟨4 * q - x, ⟨by omega, by omega⟩, hx, Or.inr (by omega)⟩
  conv_lhs => rw [← hunion]
  exact Finset.prod_biUnion hdisj

/-- Exact 4th-power Cayley product identity from `bls-opposite-separation.md:21-39`:
for any field `F` with `z ^ (2 * q) = -1` (`2 ≠ 0`, `z ^ a ≠ 1` for `1 ≤ a < 2 * q`,
`z ^ a ≠ -1` for `1 ≤ a < q`) and any `T ⊆ (Ico 1 (4 * q)).erase (2 * q)`,
`(L_T(-1) / L_T(1)) ^ 4 = ∏ b ∈ Ico 1 q, (cayley z b) ^ (4 * diffOcc T q b)`. -/
theorem locator_ratio_fourth_eq_cayley_prod {z : F} {q : ℕ}
    (hq : 0 < q) (h2q : z ^ (2 * q) = -1) (h2 : (2 : F) ≠ 0)
    (hne1 : ∀ a, 1 ≤ a → a < 2 * q → z ^ a ≠ 1)
    (hnen1 : ∀ b, 1 ≤ b → b < q → z ^ b ≠ -1)
    (T : Finset ℕ) (hT : T ⊆ (Finset.Ico 1 (4 * q)).erase (2 * q)) :
    ((∏ a ∈ T, (-1 - z ^ a)) / (∏ a ∈ T, (1 - z ^ a))) ^ 4 =
      ∏ b ∈ Finset.Ico 1 q, (cayley z b) ^ (4 * diffOcc T q b) := by
  have hcb_ne0 : ∀ b, 1 ≤ b → b < q → cayley z b ≠ 0 := by
    intro b hb1 hb2
    unfold cayley
    exact div_ne_zero (fun h => hnen1 b hb1 hb2 (by linear_combination h))
      (sub_ne_zero.mpr (hne1 b hb1 (by omega)).symm)
  have hpair4 : ∀ a, 1 ≤ a → a < 2 * q →
      ∏ x ∈ T.filter (fun x => x = a ∨ x = 4 * q - a), ((-1 - z ^ x) / (1 - z ^ x)) ^ 4 =
        (cayley z a) ^ (4 * pairOcc T q a) := by
    intro a ha1 ha2
    have hcongr : ∀ x ∈ T.filter (fun x => x = a ∨ x = 4 * q - a),
        ((-1 - z ^ x) / (1 - z ^ x)) ^ 4 = (cayley z a) ^ 4 := by
      intro x hx
      have hxm := (Finset.mem_filter.mp hx).2
      rw [factor_pow_four]
      rcases hxm with rfl | rfl
      · rfl
      · rw [cayley_neg_exp hq h2q (by omega) (hne1 a ha1 ha2)]; ring
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, ← pow_mul]
    rfl
  calc ((∏ a ∈ T, (-1 - z ^ a)) / (∏ a ∈ T, (1 - z ^ a))) ^ 4
      = ∏ a ∈ T, ((-1 - z ^ a) / (1 - z ^ a)) ^ 4 := by
        rw [← Finset.prod_div_distrib, Finset.prod_pow]
    _ = ∏ a ∈ Finset.Ico 1 (2 * q),
          ∏ x ∈ T.filter (fun x => x = a ∨ x = 4 * q - a),
            ((-1 - z ^ x) / (1 - z ^ x)) ^ 4 :=
        sum_over_pairs T hT _
    _ = ∏ a ∈ Finset.Ico 1 (2 * q), (cayley z a) ^ (4 * pairOcc T q a) :=
        Finset.prod_congr rfl fun a ha =>
          hpair4 a (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp ha).2
    _ = (∏ b ∈ Finset.Ico 1 q, (cayley z b) ^ (4 * pairOcc T q b)) *
        (cayley z q) ^ (4 * pairOcc T q q) *
        (∏ b ∈ Finset.Ico (q + 1) (2 * q), (cayley z b) ^ (4 * pairOcc T q b)) := by
        have h1 : Finset.Ico 1 (2 * q) = Finset.Ico 1 q ∪ Finset.Ico q (2 * q) := by
          ext a; simp only [Finset.mem_union, Finset.mem_Ico]; omega
        have hd1 : Disjoint (Finset.Ico 1 q) (Finset.Ico q (2 * q)) := by
          simp only [Finset.disjoint_left, Finset.mem_Ico]; omega
        have h2s : Finset.Ico q (2 * q) = insert q (Finset.Ico (q + 1) (2 * q)) := by
          ext a; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        have hnotmem : q ∉ Finset.Ico (q + 1) (2 * q) := by simp
        rw [h1, Finset.prod_union hd1, h2s, Finset.prod_insert hnotmem, mul_assoc]
    _ = (∏ b ∈ Finset.Ico 1 q, (cayley z b) ^ (4 * pairOcc T q b)) *
        (∏ b ∈ Finset.Ico 1 q, (cayley z (2 * q - b)) ^ (4 * pairOcc T q (2 * q - b))) := by
        have hq4 : (cayley z q) ^ (4 * pairOcc T q q) = 1 := by
          rw [cayley_quarter h2q h2, pow_mul, show (z ^ q) ^ 4 = ((z ^ q) ^ 2) ^ 2 by ring,
            show (z ^ q) ^ 2 = z ^ (2 * q) by rw [← pow_mul, mul_comm], h2q]
          simp
        rw [hq4, mul_one]
        congr 1
        refine (Finset.prod_bij (fun b _ => 2 * q - b) ?_ ?_ ?_ ?_).symm
        · intro b hb; have := Finset.mem_Ico.mp hb; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro b1 hb1 b2 hb2 heq
          have h1 := Finset.mem_Ico.mp hb1; have h2 := Finset.mem_Ico.mp hb2; omega
        · intro c hc; have := Finset.mem_Ico.mp hc
          exact ⟨2 * q - c, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
    _ = ∏ b ∈ Finset.Ico 1 q, (cayley z b) ^ (4 * diffOcc T q b) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun b hb => ?_
        have hbm := Finset.mem_Ico.mp hb
        have hcb := hcb_ne0 b hbm.1 hbm.2
        rw [cayley_half_sub hq h2q (by omega) (hne1 b hbm.1 (by omega)) (hnen1 b hbm.1 hbm.2)]
        have hneg4 : (-(cayley z b)⁻¹) ^ (4 * pairOcc T q (2 * q - b)) =
            (cayley z b) ^ (-(4 * (pairOcc T q (2 * q - b) : ℤ))) := by
          have : (-(cayley z b)⁻¹) ^ 4 = ((cayley z b)⁻¹) ^ 4 := by ring
          rw [pow_mul, this, ← pow_mul,
            show -(4 * (pairOcc T q (2 * q - b) : ℤ)) = -(↑(4 * pairOcc T q (2 * q - b)) : ℤ) by
              push_cast; ring,
            zpow_neg, zpow_natCast, inv_pow]
        rw [hneg4, ← zpow_natCast (cayley z b), ← zpow_add₀ hcb]
        congr 1
        unfold diffOcc; push_cast; ring

/-- Helper: `pairOcc T q a ≤ 2` for `1 ≤ a < 2 * q`. -/
private lemma pairOcc_le_two (T : Finset ℕ) (q a : ℕ) : pairOcc T q a ≤ 2 := by
  unfold pairOcc
  have hsub : T.filter (fun x => x = a ∨ x = 4 * q - a) ⊆ {a, 4 * q - a} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (Finset.mem_filter.mp hx).2
  calc (T.filter (fun x => x = a ∨ x = 4 * q - a)).card
      ≤ ({a, 4 * q - a} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- Equal or opposite locator ratios force a `4`-power multiplicative relation among the `q - 1`
Cayley factors with coordinate differences bounded by `4` in absolute value. -/
theorem equal_or_neg_locator_ratio_relation {z : F} {q : ℕ}
    (hq : 0 < q) (h2q : z ^ (2 * q) = -1) (h2 : (2 : F) ≠ 0)
    (hne1 : ∀ a, 1 ≤ a → a < 2 * q → z ^ a ≠ 1)
    (hnen1 : ∀ b, 1 ≤ b → b < q → z ^ b ≠ -1)
    (T T' : Finset ℕ)
    (hT : T ⊆ (Finset.Ico 1 (4 * q)).erase (2 * q))
    (hT' : T' ⊆ (Finset.Ico 1 (4 * q)).erase (2 * q))
    (heq : (∏ a ∈ T, (-1 - z ^ a)) / (∏ a ∈ T, (1 - z ^ a)) =
             (∏ a ∈ T', (-1 - z ^ a)) / (∏ a ∈ T', (1 - z ^ a)) ∨
           (∏ a ∈ T, (-1 - z ^ a)) / (∏ a ∈ T, (1 - z ^ a)) =
             -((∏ a ∈ T', (-1 - z ^ a)) / (∏ a ∈ T', (1 - z ^ a)))) :
    (∏ b ∈ Finset.Ico 1 q, (cayley z b) ^ (4 * (diffOcc T q b - diffOcc T' q b)) = 1) ∧
    (∀ b ∈ Finset.Ico 1 q, |diffOcc T q b - diffOcc T' q b| ≤ 4) := by
  have hcb_ne0 : ∀ b ∈ Finset.Ico 1 q, cayley z b ≠ 0 := by
    intro b hb
    have hbm := Finset.mem_Ico.mp hb
    unfold cayley
    exact div_ne_zero (fun h => hnen1 b hbm.1 hbm.2 (by linear_combination h))
      (sub_ne_zero.mpr (hne1 b hbm.1 (by omega)).symm)
  have h4eq :
      ∏ b ∈ Finset.Ico 1 q, (cayley z b) ^ (4 * diffOcc T q b) =
      ∏ b ∈ Finset.Ico 1 q, (cayley z b) ^ (4 * diffOcc T' q b) := by
    rw [← locator_ratio_fourth_eq_cayley_prod hq h2q h2 hne1 hnen1 T hT,
        ← locator_ratio_fourth_eq_cayley_prod hq h2q h2 hne1 hnen1 T' hT']
    rcases heq with h | h <;> rw [h]; ring
  constructor
  · have hprod_ne : ∏ b ∈ Finset.Ico 1 q, (cayley z b) ^ (4 * diffOcc T' q b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb => zpow_ne_zero _ (hcb_ne0 b hb)
    have hdiv :
        (∏ b ∈ Finset.Ico 1 q, (cayley z b) ^ (4 * diffOcc T q b)) *
        (∏ b ∈ Finset.Ico 1 q, (cayley z b) ^ (4 * diffOcc T' q b))⁻¹ = 1 := by
      rw [h4eq, mul_inv_cancel₀ hprod_ne]
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib] at hdiv
    refine (Finset.prod_congr rfl fun b hb => ?_).symm.trans hdiv
    rw [← zpow_neg, ← zpow_add₀ (hcb_ne0 b hb)]
    congr 1; ring
  · intro b _
    have h1 := pairOcc_le_two T q b
    have h2' := pairOcc_le_two T q (2 * q - b)
    have h3 := pairOcc_le_two T' q b
    have h4 := pairOcc_le_two T' q (2 * q - b)
    unfold diffOcc
    rw [abs_le]
    omega

/-- Parity identity from `bls-opposite-separation.md:135`:
`x_q(T) + ∑_{b=1}^{q-1} d_b(T) ≡ |T| (mod 2)`. -/
theorem parity_occ_sum_mod_two {q : ℕ} (hq : 0 < q)
    (T : Finset ℕ) (hT : T ⊆ (Finset.Ico 1 (4 * q)).erase (2 * q)) :
    ((pairOcc T q q : ℤ) + ∑ b ∈ Finset.Ico 1 q, diffOcc T q b) % 2 = (T.card : ℤ) % 2 := by
  have hcard : T.card = ∑ a ∈ Finset.Ico 1 (2 * q), pairOcc T q a := by
    let P : ℕ → Finset ℕ := fun a => T.filter (fun x => x = a ∨ x = 4 * q - a)
    have hdisj : ((Finset.Ico 1 (2 * q)) : Set ℕ).PairwiseDisjoint P := by
      intro a ha b hb hne
      have ham := Finset.mem_Ico.mp ha; have hbm := Finset.mem_Ico.mp hb
      refine Finset.disjoint_filter.mpr fun x _ hxa hxb => ?_; omega
    have hunion : (Finset.Ico 1 (2 * q)).biUnion P = T := by
      ext x; simp only [P, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hx, _⟩; exact hx
      · intro hx
        have hm := Finset.mem_erase.mp (hT hx)
        have hico := Finset.mem_Ico.mp hm.2
        by_cases hlt : x < 2 * q
        · exact ⟨x, ⟨hico.1, hlt⟩, hx, Or.inl rfl⟩
        · exact ⟨4 * q - x, ⟨by omega, by omega⟩, hx, Or.inr (by omega)⟩
    conv_lhs => rw [← hunion]
    exact Finset.card_biUnion hdisj
  have hsplit : ∑ a ∈ Finset.Ico 1 (2 * q), pairOcc T q a =
      (∑ b ∈ Finset.Ico 1 q, pairOcc T q b) + pairOcc T q q +
      (∑ b ∈ Finset.Ico 1 q, pairOcc T q (2 * q - b)) := by
    have h1 : Finset.Ico 1 (2 * q) = Finset.Ico 1 q ∪ Finset.Ico q (2 * q) := by
      ext a; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.Ico 1 q) (Finset.Ico q (2 * q)) := by
      simp only [Finset.disjoint_left, Finset.mem_Ico]; omega
    have h2s : Finset.Ico q (2 * q) = insert q (Finset.Ico (q + 1) (2 * q)) := by
      ext a; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hnotmem : q ∉ Finset.Ico (q + 1) (2 * q) := by simp
    rw [h1, Finset.sum_union hd1, h2s, Finset.sum_insert hnotmem, add_assoc]
    congr 1; congr 1
    refine (Finset.sum_bij (fun b _ => 2 * q - b) ?_ ?_ ?_ ?_).symm
    · intro b hb; have := Finset.mem_Ico.mp hb; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro b1 hb1 b2 hb2 heq
      have h1 := Finset.mem_Ico.mp hb1; have h2 := Finset.mem_Ico.mp hb2; omega
    · intro c hc; have := Finset.mem_Ico.mp hc
      exact ⟨2 * q - c, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hdiff : ((pairOcc T q q : ℤ) + ∑ b ∈ Finset.Ico 1 q, diffOcc T q b) - (T.card : ℤ) =
      -(2 * ∑ b ∈ Finset.Ico 1 q, (pairOcc T q (2 * q - b) : ℤ)) := by
    rw [hcard, hsplit]
    unfold diffOcc
    rw [Finset.sum_sub_distrib]
    push_cast
    ring
  omega

end CayleyIdentities

end ProximityGap.OppositeRatioUnits
