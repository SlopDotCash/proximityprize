/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 29)
-/
import ArkLib.Research.ProximityGap.Frontier._S16L29FpTransfer
import ArkLib.Research.ProximityGap.Frontier._S16L29ClassCountChar

/-!
# Lane 29 — Theorem R1 at `n = 128`, rate `1/2`, agreement `k + 1 = 65`

**Headline (`r1_rate_half_n128_charZero`): `n = 128`, rate `1/2` (`k = 64`), agreement exactly
`65` (radius `e = 63`), any field of characteristic `0` with a primitive `128`-th root of unity,
domain `μ_128`.**
1. Every list has at most `P(128,64) = C(128,63)/128 = 184,239,584,937,908,329,739,504,521,356,773,475`
   codewords.
2. The bound is attained (product class).
3. A word with non-rational centre has at most `0.73 · P(128,64)` codewords, so every maximiser
   is product class.

The class counts are not kernel DPs here. At `n = 128` the DP used more than 28 GB, so they
come from the character computation of `_S16L29ClassCountChar`:
* `cnt_range_odd` gives the exact uniform class `C(128,63)/128`;
* `cnt_erase_zero_le` bounds the anchored class by `(C(127,62) + 127·128·2^64)/128`, which is
  `0.4922 P`.

The worst anchor complexity is `j = 62`, with ratio `0.7293`.

`r1_rate_half_n128_of_charP`: the same statements over every field of characteristic
`p > 12^32` with a primitive `128`-th root of unity. IL₃ on `μ_128 ⊆ μ_{2^7}` needs lane 18's
classification at `m = 6`. Our resultant transfer is proved only for `m = 5` (`μ_64`), so for
`n = 128` that statement is **conditional** on `ClassifiesTriples ζ 6`
(`r1_rate_half_n128_of_classifies`).
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L29R1

open Polynomial Finset
open ArkLib.ProximityGap.Frontier.S16L29DP

variable {F : Type*} [Field F] [DecidableEq F]

/-! ## 1. Class bounds for general `n` and odd `e` -/

theorem card_class_le_gen {ζ : F} {n e : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (he : Odd e) (B : ℕ) (hB : ∀ s, s < n → cnt n (range n) e s ≤ B) (z0 : F) :
    (((muSet ζ n).powersetCard e).filter (fun T => (loc T).eval 0 = z0)).card ≤ B := by
  obtain ⟨s, hs, h⟩ := card_prod_class_le hζ hn (range n) (fun a ha => mem_range.mp ha) e (-z0)
  calc _ ≤ (((muSet ζ n).powersetCard e).filter (fun T => ∏ z ∈ T, z = -z0)).card := by
        apply card_le_card
        intro T hT
        rw [mem_filter, mem_powersetCard] at hT ⊢
        refine ⟨hT.1, ?_⟩
        have := hT.2
        rw [eval_loc_zero, hT.1.2, he.neg_one_pow] at this
        linear_combination -this
    _ ≤ cnt n (range n) e s := h
    _ ≤ B := hB s hs

theorem le_card_class_gen {ζ : F} {n e : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (he : Odd e) :
    cnt n (range n) e 0
      ≤ (((muSet ζ n).powersetCard e).filter (fun T => (loc T).eval 0 = -1)).card := by
  refine (le_card_prod_class hζ (range n) (fun a ha => mem_range.mp ha) e 0).trans ?_
  apply card_le_card
  intro T hT
  rw [mem_filter, mem_powersetCard] at hT ⊢
  refine ⟨hT.1, ?_⟩
  rw [eval_loc_zero, hT.1.2, hT.2, pow_zero, he.neg_one_pow]
  ring

theorem card_anchor_class_le_gen {ζ : F} {n e : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (B1 : ℕ)
    (hB1 : ∀ s, s < n → cnt n ((range n).erase 0) (e - 1) s ≤ B1) (y0 z0 : F)
    (hy0 : y0 ∈ muSet ζ n) :
    (((muSet ζ n).powersetCard e).filter (fun T => y0 ∈ T ∧ (loc T).eval 0 = z0)).card
      ≤ B1 := by
  set G := muSet ζ n
  have hy0' : y0 ^ n = 1 := pow_eq_one_of_mem_muSet hζ hy0
  have hy00 : y0 ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hy0'; exact zero_ne_one hy0'
  have hGerase : G.erase 1 = ((range n).erase 0).image (fun i => ζ ^ i) := by
    ext x
    simp only [G, muSet, mem_erase, mem_image, mem_range]
    constructor
    · rintro ⟨hx1, i, hi, rfl⟩
      exact ⟨i, ⟨fun h => hx1 (by rw [h, pow_zero]), hi⟩, rfl⟩
    · rintro ⟨i, ⟨hi0, hi⟩, rfl⟩
      refine ⟨fun h => hi0 ?_, i, hi, rfl⟩
      exact hζ.pow_inj hi hn (by rw [h, pow_zero])
  set f : F → F := fun x => y0⁻¹ * x
  have hfinj : Function.Injective f := fun a b h => by
    simp only [f] at h; exact mul_left_cancel₀ (inv_ne_zero hy00) h
  set c' : F := y0⁻¹ ^ e * ((-1) ^ e * z0)
  obtain ⟨s, hs, h⟩ := card_prod_class_le hζ hn ((range n).erase 0)
    (fun a ha => mem_range.mp (mem_of_mem_erase ha)) (e - 1) c'
  rw [← hGerase] at h
  refine le_trans ?_ (h.trans (hB1 s hs))
  apply card_le_card_of_injOn (fun T => (T.image f).erase 1)
  · intro T hT
    rw [mem_coe, mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨hTG, hTc⟩, hyT, hz⟩ := hT
    have h1 : (1 : F) ∈ T.image f := mem_image.mpr ⟨y0, hyT, inv_mul_cancel₀ hy00⟩
    rw [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨hx1, hx⟩ := mem_erase.mp hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      refine mem_erase.mpr ⟨hx1, (mem_muSet_iff hζ hn).mpr ?_⟩
      have := pow_eq_one_of_mem_muSet hζ (hTG hz)
      simp only [f]
      rw [mul_pow, inv_pow, hy0', this, inv_one, one_mul]
    · rw [card_erase_of_mem h1, card_image_of_injective _ hfinj, hTc]
    · have hprod : ∏ z ∈ T.image f, z = ∏ z ∈ (T.image f).erase 1, z := by
        rw [← mul_prod_erase _ _ h1, one_mul]
      rw [← hprod, prod_image (fun a _ b _ h => hfinj h)]
      simp only [f]
      rw [prod_mul_distrib, prod_const, hTc]
      rw [eval_loc_zero, hTc] at hz
      simp only [c']
      rw [← hz]
      congr 1
      rw [← mul_assoc, ← mul_pow]
      norm_num
  · intro T hT T' hT' h
    rw [mem_coe, mem_filter] at hT hT'
    have h1 : (1 : F) ∈ T.image f := mem_image.mpr ⟨y0, hT.2.1, inv_mul_cancel₀ hy00⟩
    have h1' : (1 : F) ∈ T'.image f := mem_image.mpr ⟨y0, hT'.2.1, inv_mul_cancel₀ hy00⟩
    have h2 : T.image f = T'.image f := by
      rw [← insert_erase h1, ← insert_erase h1']
      simp only at h
      rw [h]
    exact image_injective hfinj h2

/-! ## 2. The constants at `n = 128` -/

theorem choose_128_63 : Nat.choose 128 63 = 128 * 184239584937908329739504521356773475 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide +kernel

theorem choose_127_62 : Nat.choose 127 62 = 11607093851088524643860447067947798621
    - 127 * (128 * 2 ^ 64) := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide +kernel

theorem choose_128_61 : Nat.choose 128 61 = 20830822433793792809407642816305590400 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide +kernel

theorem choose_128_64 : Nat.choose 128 64 = 23951146041928082866135587776380551750 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide +kernel

theorem choose_66_64 : Nat.choose 66 64 = 2145 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide +kernel

/-- Every residue class of `63`-subsets of `ℤ/128` has exactly `C(128,63)/128` elements. -/
theorem cnt_P128 (s : ℕ) (hs : s < 128) :
    cnt 128 (range 128) 63 s = 184239584937908329739504521356773475 := by
  have h := cnt_range_odd (ν := 7) (by norm_num) (e := 63) (by decide) (by norm_num) s
    (by norm_num; exact hs)
  norm_num at h
  rw [choose_128_63] at h
  omega

/-- `62`-subsets of `ℤ/128 ∖ {0}`: every class has at most `90,680,420,711,629,098,780,159,742,
718,342,176` (`0.4922 · C(128,63)/128`). -/
theorem cnt_P1_128 (s : ℕ) (hs : s < 128) :
    cnt 128 ((range 128).erase 0) 62 s ≤ 90680420711629098780159742718342176 := by
  have h := cnt_erase_zero_le (ν := 7) (m := 62) (by norm_num) s (by norm_num; exact hs)
  norm_num at h
  rw [choose_127_62] at h
  omega

/-- The numeric step at `n = 128`, `k = 64`, `e = 63`, `c = 3`. -/
theorem numeric_n128 (j Fc M S Lc : ℕ) (hj1 : 1 ≤ j) (hj : j + 1 ≤ 63) (hL : Lc ≤ Fc + M + S)
    (hS : S * 2145 ≤ 23951146041928082866135587776380551750)
    (hF : Fc ≤ 90680420711629098780159742718342176)
    (hdc : Fc * (2 * (j * (63 - j) - j)) + M * (63 * (63 - 1 - min j (63 - j)))
      ≤ 2 * 3 * 20830822433793792809407642816305590400) :
    Lc * 100 ≤ 73 * 184239584937908329739504521356773475 := by
  have hj' : j ≤ 62 := by omega
  interval_cases j <;> norm_num at hdc <;> omega

/-! ## 3. Theorem R1 at `n = 128` -/

theorem r1_n128_of_ilBound {ζ : F} (hζ : IsPrimitiveRoot ζ 128) (u : F → F)
    (hIL : ILBound (muSet ζ 128) (synd (muSet ζ 128) u) 3) (L : Finset F[X])
    (hL : ∀ p ∈ L, IsMem (muSet ζ 128) u 64 p) :
    L.card ≤ 184239584937908329739504521356773475 ∧
      (¬ HasRep (synd (muSet ζ 128) u) 63 ∅ →
        L.card * 100 ≤ 73 * 184239584937908329739504521356773475) := by
  have hD := dom_muSet hζ (by norm_num)
  rcases r1_core hD (k := 64) (by norm_num) (by norm_num) u 3 hIL L hL with
    h | ⟨hrat, z0, hz⟩ | ⟨hnr, j, y0, z0, Fc, M, S, hj1, hje, hy0, hLc, hS, hF, hdc⟩
  · rw [choose_66_64, choose_128_64] at h
    constructor <;> [omega; exact fun _ => by omega]
  · exact ⟨hz.trans (card_class_le_gen hζ (by norm_num) (by decide) _
      (fun s hs => by norm_num; exact (cnt_P128 s hs).le) z0), fun h => absurd hrat h⟩
  · have hF' := hF.trans (card_anchor_class_le_gen hζ (by norm_num) _
      (fun s hs => by norm_num; exact cnt_P1_128 s hs) y0 z0 hy0)
    norm_num at hje hdc hS
    rw [choose_66_64, choose_128_64] at hS
    rw [choose_128_61] at hdc
    have := numeric_n128 j Fc M S L.card hj1 hje hLc hS hF' (by simpa using hdc)
    exact ⟨by omega, fun _ => this⟩

theorem attained_n128 {ζ : F} (hζ : IsPrimitiveRoot ζ 128) :
    ∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 128) u 64 p) ∧
      L.card = 184239584937908329739504521356773475 := by
  obtain ⟨u, L, hL, hc⟩ := attained hζ (n := 128) (k := 64) (by norm_num) (by norm_num) (-1)
    (by norm_num)
  refine ⟨u, L, hL, ?_⟩
  have h1 := card_class_le_gen hζ (by norm_num) (e := 63) (by decide) _
    (fun s hs => (cnt_P128 s hs).le) (-1)
  have h2 := le_card_class_gen hζ (e := 63) (by decide)
  rw [cnt_P128 0 (by norm_num)] at h2
  norm_num at hc
  omega

/-- **Theorem R1 at `n = 128`, rate `1/2`, agreement `65`, characteristic `0` (unconditional).**
-/
theorem r1_rate_half_n128_charZero [CharZero F] {ζ : F} (hζ : IsPrimitiveRoot ζ 128) :
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 128) u 64 p) →
      L.card ≤ 184239584937908329739504521356773475) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 128) u 64 p) ∧
      L.card = 184239584937908329739504521356773475) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 128) u 64 p) →
      ¬ HasRep (synd (muSet ζ 128) u) 63 ∅ →
        L.card * 100 ≤ 73 * 184239584937908329739504521356773475) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 128) u 64 p) →
      L.card = 184239584937908329739504521356773475 → HasRep (synd (muSet ζ 128) u) 63 ∅) := by
  have hIL : ∀ u : F → F, ILBound (muSet ζ 128) (synd (muSet ζ 128) u) 3 := fun u =>
    ilBound_charZero 7 (muSet ζ 128) (fun x hx => by
      simpa using pow_eq_one_of_mem_muSet hζ hx) _
  refine ⟨fun u L hL => (r1_n128_of_ilBound hζ u (hIL u) L hL).1, attained_n128 hζ,
    fun u L hL => (r1_n128_of_ilBound hζ u (hIL u) L hL).2, fun u L hL hP => ?_⟩
  by_contra hnr
  have := (r1_n128_of_ilBound hζ u (hIL u) L hL).2 hnr
  omega

/-- **Any field, conditional on lane 18's `ClassifiesTriples ζ 6`** (`n = 128`). -/
theorem r1_rate_half_n128_of_classifies {ζ : F} (hζ : IsPrimitiveRoot ζ 128)
    (hcl : S16L18IL3.ClassifiesTriples ζ 6) :
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 128) u 64 p) →
      L.card ≤ 184239584937908329739504521356773475) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 128) u 64 p) ∧
      L.card = 184239584937908329739504521356773475) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 128) u 64 p) →
      ¬ HasRep (synd (muSet ζ 128) u) 63 ∅ →
        L.card * 100 ≤ 73 * 184239584937908329739504521356773475) := by
  have hζ' : IsPrimitiveRoot ζ (2 ^ (6 + 1)) := by norm_num; exact hζ
  have hIL : ∀ u : F → F, ILBound (muSet ζ 128) (synd (muSet ζ 128) u) 3 := fun u =>
    ilBound_of_classifies (by norm_num) hζ' hcl (muSet ζ 128) (fun x hx => by
      simpa using pow_eq_one_of_mem_muSet hζ hx) _
  exact ⟨fun u L hL => (r1_n128_of_ilBound hζ u (hIL u) L hL).1, attained_n128 hζ,
    fun u L hL => (r1_n128_of_ilBound hζ u (hIL u) L hL).2⟩

#print axioms r1_rate_half_n128_charZero
#print axioms r1_rate_half_n128_of_classifies

end ArkLib.ProximityGap.Frontier.S16L29R1
