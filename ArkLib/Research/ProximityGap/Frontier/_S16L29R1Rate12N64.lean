/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 29)
-/
import ArkLib.Research.ProximityGap.Frontier._S16L29R1Core
import ArkLib.Research.ProximityGap.Frontier._S16L29ClassCountDP
import ArkLib.Research.ProximityGap.Frontier._S16L18InvolutionLemmaThree

/-!
# Lane 29 — Theorem R1 at `n = 64`, rate `1/2`, agreement `k + 1 = 33`

**Headline (`r1_rate_half_n64_charZero`), `n = 64`, rate `1/2` (`k = 32`), agreement exactly
`k + 1 = 33` (radius `e = 31`), any field `F` of characteristic `0` containing a primitive
`64`-th root of unity, domain `μ_64`.**
1. Every received word `u` has at most `P(64,32) = C(64,31)/64 = 27,767,032,438,524,099`
   codewords of `RS[F, μ_64, 32]` at agreement `≥ 33`.
2. The bound is attained (word `x^63 + β x^32`, list = the product class `∏ T = 1`).
3. If the centre of `u` is not rational (`Φ_u ∉ span(ev₀, ev_∞)` on degree `≤ 31`, i.e. `u` is
   not a product-class word), the list has at most `0.94 · P(64,32)` codewords. Hence every
   maximiser is product class.

This is the `n = 64`, rate-`1/2` cell of Corollary R1 of
`docs/research/proximity-gap/surveys/2026-11-29-list-inverse-theorem.md` (the `c = 3` column),
now kernel-checked end to end: the local step is lane 18's IL₃
(`card_rawMembers_le_three`), the double count and Lemmas 3.2/3.6/3.7 are
`_S16L29R1Core.r1_core`, and the class counts are exact kernel computations
(`dp_P64`, `dp_P1_64`, via the verified DP of `_S16L29ClassCountDP`).

Differences from the written proof: the full-member count uses one anchor
(`#{T ∋ y₀, Z_T(0) = z₀} ≤ 13,449,656,342,106,051 = 0.4844 P`) for every anchor complexity `j`,
instead of the survey's `P_J ≤ P_2` for `j ≥ 2`; at `n = 64` this still leaves
`max_j B_j ≤ 0.936 P` (worst `j = 30`) against the survey's `0.905` (worst `j = 1`).

**Over other fields (`r1_rate_half_n64_of_classifies`)**: the same three statements (without the
uniqueness corollary spelled out) hold in any field containing a primitive `64`-th root of unity
in which lane 18's `ClassifiesTriples ζ 5` holds. That hypothesis is **not proved** here for any
finite field; lane 18 computed (probe, not Lean) that over `𝔽_p`, `p ≡ 1 (mod 64)`, IL₃ holds for
every `p > 708,158,977`. So over `𝔽_p` the theorem is **conditional**.

Scope: agreement `k + 1` only, `n = 64` only, rate `1/2` only. Nothing here concerns smaller
radii, proximity gaps, or the prize parameters, and no benchmark integer moves.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArkLib.ProximityGap.Frontier.S16L29R1

open Polynomial Finset
open ArkLib.ProximityGap.Frontier.S16L29DP

variable {F : Type*} [Field F] [DecidableEq F]

/-! ## 1. The domain `μ_n` -/

/-- `μ_n = {ζ^i : i < n}` for a primitive `n`-th root of unity `ζ`. -/
noncomputable def muSet (ζ : F) (n : ℕ) : Finset F := (range n).image (fun i => ζ ^ i)

theorem muSet_injOn {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < n) : Set.InjOn (fun i : ℕ => ζ ^ i) (A : Set ℕ) :=
  fun a ha b hb h => hζ.pow_inj (hA a ha) (hA b hb) h

theorem dom_muSet {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    Dom (muSet ζ n) n := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp only [muSet, mem_image] at h
    obtain ⟨i, _, hi⟩ := h
    exact hζ.ne_zero (by omega) (pow_eq_zero_iff'.mp hi).1
  · rw [muSet, card_image_of_injOn (muSet_injOn hζ _ (fun a ha => mem_range.mp ha)), card_range]
  · intro m hm hmn
    rw [muSet, sum_image (muSet_injOn hζ _ (fun a ha => mem_range.mp ha))]
    have h1 : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hm.ne' hmn
    have : ∑ i ∈ range n, (ζ ^ i) ^ m = ∑ i ∈ range n, (ζ ^ m) ^ i :=
      sum_congr rfl (fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm])
    rw [this, geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

theorem pow_eq_one_of_mem_muSet {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) {x : F}
    (hx : x ∈ muSet ζ n) : x ^ n = 1 := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-! ## 2. The involution lemma as `ILBound` -/

/-- Characteristic `0`: `IL₃` holds on any `G ⊆ μ_{2^ν}` (lane 18). -/
theorem ilBound_charZero [CharZero F] (ν : ℕ) (G : Finset F) (hG : ∀ x ∈ G, x ^ 2 ^ ν = 1)
    (Φ : F[X] →ₗ[F] F) : ILBound G Φ 3 := by
  intro Z hZ S hS
  exact S16L18IL3.card_rawMembers_le_three ν Φ Z hZ.1 hZ.2.1 hZ.2.2 S (fun s hs => by
    obtain ⟨x, y, hxy, rfl, hx, hy, h⟩ := hS s hs
    exact ⟨x, y, hxy, rfl, hG x hx, hG y hy, h⟩)

/-- Any field with a primitive `2^(m+1)`-th root of unity in which lane 18's classification of
concurrent triples (`ClassifiesTriples`) holds: `IL₃` holds on `G ⊆ μ_{2^(m+1)}`. This is the
form used for `𝔽_p`; there `ClassifiesTriples` is a **hypothesis** (it fails for small `p`). -/
theorem ilBound_of_classifies {m : ℕ} {ζ : F} (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1)))
    (hcl : S16L18IL3.ClassifiesTriples ζ m) (G : Finset F)
    (hG : ∀ x ∈ G, x ^ 2 ^ (m + 1) = 1) (Φ : F[X] →ₗ[F] F) : ILBound G Φ 3 := by
  intro Z hZ S hS
  obtain ⟨hB, hAC, hdeg⟩ := hZ
  refine S16L18IL3.card_chords_le_three_of_classifies (p := Φ (X ^ 2 * Z) / Φ (X * Z))
    (q := Φ Z / Φ (X * Z)) hm hζ hcl ?_ ?_ S ?_
  · rintro ⟨hp, hq⟩
    rcases div_eq_zero_iff.mp hp with hp | hp
    · rcases div_eq_zero_iff.mp hq with hq | hq
      · exact hAC ⟨hq, hp⟩
      · exact hB hq
    · exact hB hp
  · intro h1
    apply hdeg
    field_simp at h1
    linear_combination -h1
  · intro s hs
    obtain ⟨x, y, hxy, rfl, hx, hy, h0⟩ := hS s hs
    refine ⟨x, y, hxy, rfl, hG x hx, hG y hy, ?_⟩
    rw [S16L18IL3.functional_quadratic] at h0
    field_simp
    linear_combination -h0

/-! ## 3. Class counts on `μ_64` from the verified DP -/

/-- Product of a set of powers of `ζ`. -/
theorem prod_image_pow {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (S : Finset ℕ)
    (hS : ∀ a ∈ S, a < n) : ∏ z ∈ S.image (fun i => ζ ^ i), z = ζ ^ (S.sum id % n) := by
  rw [prod_image (muSet_injOn hζ S hS), prod_pow_eq_pow_sum, ← pow_mod_orderOf,
    hζ.eq_orderOf]
  rfl

/-- **Bridge.** Sets of `m` powers `ζ^a`, `a ∈ A`, with product `c`, are counted by one
DP class. -/
theorem card_prod_class_le {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a < n) (m : ℕ) (c : F) :
    ∃ s, s < n ∧ (((A.image (fun i => ζ ^ i)).powersetCard m).filter
      (fun T => ∏ z ∈ T, z = c)).card ≤ cnt n A m s := by
  set fam := ((A.image (fun i => ζ ^ i)).powersetCard m).filter (fun T => ∏ z ∈ T, z = c)
  have hpre : ∀ T ∈ fam, ∃ S ∈ A.powersetCard m, S.image (fun i => ζ ^ i) = T ∧
      ζ ^ (S.sum id % n) = c := by
    intro T hT
    simp only [fam, mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨hTA, hTc⟩, hTp⟩ := hT
    set S := A.filter (fun a => ζ ^ a ∈ T)
    have hST : S.image (fun i => ζ ^ i) = T := by
      ext z
      simp only [S, mem_image, mem_filter]
      constructor
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
      · intro hz
        obtain ⟨a, ha, rfl⟩ := mem_image.mp (hTA hz)
        exact ⟨a, ⟨ha, hz⟩, rfl⟩
    have hSA : S ⊆ A := filter_subset _ _
    refine ⟨S, mem_powersetCard.mpr ⟨hSA, ?_⟩, hST, ?_⟩
    · rw [← hTc, ← hST, card_image_of_injOn (muSet_injOn hζ S (fun a ha => hA a (hSA ha)))]
    · rw [← prod_image_pow hζ S (fun a ha => hA a (hSA ha)), hST, hTp]
  by_cases hfam : fam = ∅
  · exact ⟨0, hn, by rw [hfam, card_empty]; exact Nat.zero_le _⟩
  obtain ⟨T0, hT0⟩ := nonempty_iff_ne_empty.mpr hfam
  obtain ⟨S0, -, -, hS0⟩ := hpre T0 hT0
  refine ⟨S0.sum id % n, Nat.mod_lt _ hn, ?_⟩
  unfold cnt
  calc fam.card ≤ (((A.powersetCard m).filter (fun S => S.sum id % n = S0.sum id % n)).image
        (fun S => S.image (fun i => ζ ^ i))).card := by
        apply card_le_card
        intro T hT
        obtain ⟨S, hS, hST, hSc⟩ := hpre T hT
        rw [mem_image]
        refine ⟨S, mem_filter.mpr ⟨hS, ?_⟩, hST⟩
        rw [← hS0] at hSc
        exact hζ.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hSc
    _ ≤ _ := card_image_le

/-- The DP class count gives a lower bound for the field class count. -/
theorem le_card_prod_class {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a < n) (m s : ℕ) :
    cnt n A m s ≤ (((A.image (fun i => ζ ^ i)).powersetCard m).filter
      (fun T => ∏ z ∈ T, z = ζ ^ s)).card := by
  unfold cnt
  apply card_le_card_of_injOn (fun S => S.image (fun i => ζ ^ i))
  · intro S hS
    rw [mem_coe, mem_filter, mem_powersetCard] at hS
    rw [mem_coe, mem_filter, mem_powersetCard]
    have hSA := hS.1.1
    refine ⟨⟨image_subset_image hSA, ?_⟩, ?_⟩
    · rw [card_image_of_injOn (muSet_injOn hζ S (fun a ha => hA a (hSA ha))), hS.1.2]
    · rw [prod_image_pow hζ S (fun a ha => hA a (hSA ha)), hS.2]
  · intro S hS S' hS' h
    simp only at h
    rw [mem_coe, mem_filter, mem_powersetCard] at hS hS'
    have hinj := muSet_injOn hζ A hA
    ext a
    constructor
    · intro ha
      have : ζ ^ a ∈ S'.image (fun i => ζ ^ i) := by
        rw [← h]; exact mem_image_of_mem _ ha
      obtain ⟨b, hb, hab⟩ := mem_image.mp this
      rwa [hinj (hS'.1.1 hb) (hS.1.1 ha) hab] at hb
    · intro ha
      have : ζ ^ a ∈ S.image (fun i => ζ ^ i) := by
        rw [h]; exact mem_image_of_mem _ ha
      obtain ⟨b, hb, hab⟩ := mem_image.mp this
      rwa [hinj (hS.1.1 hb) (hS'.1.1 ha) hab] at hb

/-- `Z_T(0) = (-1)^{|T|} ∏ T`. -/
theorem eval_loc_zero (T : Finset F) : (loc T).eval 0 = (-1) ^ T.card * ∏ z ∈ T, z := by
  rw [eval_loc, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl (fun z _ => by ring)

/-! ### Kernel computations (`decide +kernel`, no `native_decide`) -/

/-- Every residue class of `31`-subsets of `ℤ/64` has exactly `C(64,31)/64` elements. -/
theorem dp_P64 : ((dpRun 64 31 (List.range 64)).getD 31 []).all
    (fun c => decide (c = 27767032438524099)) = true := by decide +kernel

/-- `30`-subsets of `ℤ/64 ∖ {0}`: every residue class has at most `13449656342106051`. -/
theorem dp_P1_64 : ((dpRun 64 30 (List.range' 1 63)).getD 30 []).all
    (fun c => decide (c ≤ 13449656342106051)) = true := by decide +kernel

theorem cnt_P64 (s : ℕ) (hs : s < 64) : cnt 64 (range 64) 31 s = 27767032438524099 := by
  have h := cnt_eq_of_row 64 31 (by norm_num) (List.range 64) (List.nodup_range)
    (fun a ha => List.mem_range.mp ha) 31 le_rfl _ dp_P64 s hs
  rwa [List.toFinset_range] at h

theorem range'_toFinset : (List.range' 1 63).toFinset = (range 64).erase 0 := by
  ext a
  simp only [List.mem_toFinset, List.mem_range'_1, mem_erase, mem_range]
  omega

theorem cnt_P1_64 (s : ℕ) (hs : s < 64) : cnt 64 ((range 64).erase 0) 30 s ≤ 13449656342106051 := by
  have h := cnt_le_of_row 64 30 (by norm_num) (List.range' 1 63) (List.nodup_range')
    (fun a ha => by simp [List.mem_range'] at ha; omega) 30 le_rfl _ dp_P1_64 s hs
  rwa [range'_toFinset] at h

/-! ### Field-level class counts on `μ_64` -/

theorem mem_muSet_iff {ζ : F} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) {x : F} :
    x ∈ muSet ζ n ↔ x ^ n = 1 := by
  constructor
  · exact pow_eq_one_of_mem_muSet hζ
  · intro hx
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    exact mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩

/-- The `e = 31` product classes of `μ_64`: at most `C(64,31)/64` sets each. -/
theorem card_class_le_P64 {ζ : F} (hζ : IsPrimitiveRoot ζ 64) (z0 : F) :
    (((muSet ζ 64).powersetCard 31).filter (fun T => (loc T).eval 0 = z0)).card
      ≤ 27767032438524099 := by
  obtain ⟨s, hs, h⟩ := card_prod_class_le hζ (by norm_num) (range 64)
    (fun a ha => mem_range.mp ha) 31 (-z0)
  calc _ ≤ (((muSet ζ 64).powersetCard 31).filter (fun T => ∏ z ∈ T, z = -z0)).card := by
        apply card_le_card
        intro T hT
        rw [mem_filter, mem_powersetCard] at hT ⊢
        refine ⟨hT.1, ?_⟩
        have := hT.2
        rw [eval_loc_zero, hT.1.2] at this
        linear_combination -this
    _ ≤ cnt 64 (range 64) 31 s := h
    _ = 27767032438524099 := cnt_P64 s hs

/-- The product class `∏ T = 1` (i.e. `Z_T(0) = -1`) of `μ_64` has at least `C(64,31)/64`
sets. -/
theorem P64_le_card_class {ζ : F} (hζ : IsPrimitiveRoot ζ 64) :
    27767032438524099
      ≤ (((muSet ζ 64).powersetCard 31).filter (fun T => (loc T).eval 0 = -1)).card := by
  rw [← cnt_P64 0 (by norm_num)]
  refine (le_card_prod_class hζ (range 64) (fun a ha => mem_range.mp ha) 31 0).trans ?_
  apply card_le_card
  intro T hT
  rw [mem_filter, mem_powersetCard] at hT ⊢
  refine ⟨hT.1, ?_⟩
  rw [eval_loc_zero, hT.1.2, hT.2, pow_zero]
  norm_num

/-- Sets through a fixed anchor: at most `13449656342106051` in each class
(`= 0.4844 · C(64,31)/64`). -/
theorem card_anchor_class_le {ζ : F} (hζ : IsPrimitiveRoot ζ 64) (y0 z0 : F)
    (hy0 : y0 ∈ muSet ζ 64) :
    (((muSet ζ 64).powersetCard 31).filter (fun T => y0 ∈ T ∧ (loc T).eval 0 = z0)).card
      ≤ 13449656342106051 := by
  set G := muSet ζ 64
  have hy0' : y0 ^ 64 = 1 := pow_eq_one_of_mem_muSet hζ hy0
  have hy00 : y0 ≠ 0 := by rintro rfl; norm_num at hy0'
  have hGerase : G.erase 1 = ((range 64).erase 0).image (fun i => ζ ^ i) := by
    ext x
    simp only [G, muSet, mem_erase, mem_image, mem_range]
    constructor
    · rintro ⟨hx1, i, hi, rfl⟩
      exact ⟨i, ⟨fun h => hx1 (by rw [h, pow_zero]), hi⟩, rfl⟩
    · rintro ⟨i, ⟨hi0, hi⟩, rfl⟩
      refine ⟨fun h => hi0 ?_, i, hi, rfl⟩
      exact hζ.pow_inj hi (by norm_num) (by rw [h, pow_zero])
  set f : F → F := fun x => y0⁻¹ * x
  have hfinj : Function.Injective f := fun a b h => by
    simp only [f] at h; exact mul_left_cancel₀ (inv_ne_zero hy00) h
  set c' : F := y0⁻¹ ^ 31 * (-z0)
  obtain ⟨s, hs, h⟩ := card_prod_class_le hζ (by norm_num) ((range 64).erase 0)
    (fun a ha => mem_range.mp (mem_of_mem_erase ha)) 30 c'
  rw [← hGerase] at h
  refine le_trans ?_ (h.trans (cnt_P1_64 s hs))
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
      refine mem_erase.mpr ⟨hx1, (mem_muSet_iff hζ (by norm_num)).mpr ?_⟩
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
      ring
  · intro T hT T' hT' h
    rw [mem_coe, mem_filter] at hT hT'
    have h1 : (1 : F) ∈ T.image f := mem_image.mpr ⟨y0, hT.2.1, inv_mul_cancel₀ hy00⟩
    have h1' : (1 : F) ∈ T'.image f := mem_image.mpr ⟨y0, hT'.2.1, inv_mul_cancel₀ hy00⟩
    have h2 : T.image f = T'.image f := by
      rw [← insert_erase h1, ← insert_erase h1']
      simp only at h
      rw [h]
    exact image_injective hfinj h2

/-! ## 4. The product class is attained -/

/-- **Lower bound.** For `G = μ_n`, `1 ≤ k < n` and `z₀ ≠ 0`, the word
`u(x) = x^{n-1} + β x^k` (`β = z₀ / Z_G(0)`) has, for every `e`-set `T ⊆ G` with
`Z_T(0) = z₀`, a codeword of degree `< k` agreeing with `u` off `T`; distinct `T` give
distinct codewords. -/
theorem attained {ζ : F} {n k : ℕ} (hζ : IsPrimitiveRoot ζ n) (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (z0 : F) (hz0 : z0 ≠ 0) :
    ∃ u : F → F, ∃ L : Finset F[X], (∀ p ∈ L, IsMem (muSet ζ n) u k p) ∧
      L.card = (((muSet ζ n).powersetCard (n - k - 1)).filter
        (fun T => (loc T).eval 0 = z0)).card := by
  classical
  set G := muSet ζ n
  have hn : 0 < n := by omega
  have hD := dom_muSet hζ hn
  have hZG : (loc G).eval 0 ≠ 0 := eval_loc_ne_zero hD.zero_not_mem
  set β : F := z0 / (loc G).eval 0 with hβ
  have hβ0 : β ≠ 0 := div_ne_zero hz0 hZG
  set u : F → F := fun x => x ^ (n - 1) + β * x ^ k
  set q : Finset F → F[X] := fun T => 1 + C β * X ^ (k + 1) - C β * loc (G \ T)
  set fam := (G.powersetCard (n - k - 1)).filter (fun T => (loc T).eval 0 = z0)
  have hfam : ∀ T ∈ fam, T ⊆ G ∧ T.card = n - k - 1 ∧ (loc T).eval 0 = z0 := by
    intro T hT
    rw [mem_filter, mem_powersetCard] at hT
    exact ⟨hT.1.1, hT.1.2, hT.2⟩
  have hScard : ∀ T ∈ fam, (G \ T).card = k + 1 := by
    intro T hT
    obtain ⟨hTG, hTc, -⟩ := hfam T hT
    rw [card_sdiff_of_subset hTG, hD.card_eq, hTc]
    omega
  have hq0 : ∀ T ∈ fam, (q T).coeff 0 = 0 := by
    intro T hT
    obtain ⟨hTG, -, hTz⟩ := hfam T hT
    have hsplit : loc G = loc (G \ T) * loc T := by
      simp only [loc]; rw [prod_sdiff hTG]
    have hS0 : (loc (G \ T)).eval 0 * z0 = (loc G).eval 0 := by
      rw [hsplit, eval_mul, hTz]
    rw [coeff_zero_eq_eval_zero]
    simp only [q, eval_sub, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X,
      zero_pow (show k + 1 ≠ 0 by omega), mul_zero, add_zero]
    have hS00 : (loc (G \ T)).eval 0 ≠ 0 :=
      eval_loc_ne_zero (fun h => hD.zero_not_mem (mem_sdiff.mp h).1)
    have hS0' : z0 / (loc G).eval 0 * (loc (G \ T)).eval 0 = 1 := by
      rw [← hS0]; field_simp
    rw [hβ]
    linear_combination -hS0'
  have hqcoeff : ∀ T ∈ fam, ∀ m, k + 1 ≤ m → (q T).coeff m = 0 := by
    intro T hT m hm
    have hmon := loc_monic (G \ T)
    have hdeg := natDegree_loc (G \ T)
    rw [hScard T hT] at hdeg
    simp only [q, coeff_sub, coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have : (loc (G \ T)).coeff (k + 1) = 1 := by
        have := hmon.coeff_natDegree; rwa [hdeg] at this
      simp [this]
    · have : (loc (G \ T)).coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, show m ≠ 0 from by omega, show m ≠ k + 1 from by omega]
  set p : Finset F → F[X] := fun T => (q T).divX
  have hpX : ∀ T ∈ fam, p T * X = q T := by
    intro T hT
    have := divX_mul_X_add (q T)
    rw [hq0 T hT, C_0, add_zero] at this
    exact this
  refine ⟨u, fam.image p, ?_, ?_⟩
  · intro pp hpp
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hpp
    obtain ⟨hTG, -, -⟩ := hfam T hT
    refine ⟨?_, ?_⟩
    · rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_divX]
      exact hqcoeff T hT (m + 1) (by omega)
    · rw [← hScard T hT]
      apply card_le_card
      intro x hx
      have hxG : x ∈ G := (mem_sdiff.mp hx).1
      have hx0 : x ≠ 0 := fun h => hD.zero_not_mem (h ▸ hxG)
      have hxn : x ^ n = 1 := pow_eq_one_of_mem_muSet hζ hxG
      simp only [agr, mem_filter]
      refine ⟨hxG, ?_⟩
      have h1 := congrArg (eval x) (hpX T hT)
      simp only [q, eval_mul, eval_X, eval_sub, eval_add, eval_one, eval_C, eval_pow,
        eval_loc_eq_zero hx, mul_zero, sub_zero] at h1
      have hun : x * u x = 1 + β * x ^ (k + 1) := by
        simp only [u]
        rw [mul_add, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n), hxn]
        ring
      apply mul_left_cancel₀ hx0
      rw [mul_comm, h1, hun]
  · apply card_image_of_injOn
    intro T hT T' hT' h
    rw [mem_coe] at hT hT'
    have hqq : q T = q T' := by rw [← hpX T hT, ← hpX T' hT', h]
    have hloc : loc (G \ T) = loc (G \ T') := by
      simp only [q] at hqq
      have : C β * loc (G \ T) = C β * loc (G \ T') := by linear_combination -hqq
      exact mul_left_cancel₀ (by simpa using hβ0) this
    have hS : G \ T = G \ T' := by
      ext x
      constructor
      · intro hx
        by_contra hx'
        have := eval_loc_eq_zero hx
        rw [hloc] at this
        exact eval_loc_ne_zero hx' this
      · intro hx
        by_contra hx'
        have := eval_loc_eq_zero hx
        rw [← hloc] at this
        exact eval_loc_ne_zero hx' this
    rw [← Finset.sdiff_sdiff_eq_self (hfam T hT).1, hS, Finset.sdiff_sdiff_eq_self (hfam T' hT').1]

/-! ## 5. The theorem at `n = 64`, rate `1/2`, agreement `33` -/

theorem choose_34_32 : Nat.choose 34 32 = 561 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide

theorem choose_64_32 : Nat.choose 64 32 = 1832624140942590534 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide

theorem choose_64_29 : Nat.choose 64 29 = 1388818294740297792 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide

theorem choose_64_31 : Nat.choose 64 31 = 64 * 27767032438524099 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide

/-- The numeric step of Corollary R1 at `n = 64`, `k = 32`, `e = 31`, `c = 3`: for every anchor
complexity `1 ≤ j ≤ 30`, the counting inequality forces `|L| ≤ 0.94 P(64, 32)`. -/
theorem numeric_n64 (j Fc M S Lc : ℕ) (hj1 : 1 ≤ j) (hj : j + 1 ≤ 31) (hL : Lc ≤ Fc + M + S)
    (hS : S * 561 ≤ 1832624140942590534) (hF : Fc ≤ 13449656342106051)
    (hdc : Fc * (2 * (j * (31 - j) - j)) + M * (31 * (31 - 1 - min j (31 - j)))
      ≤ 2 * 3 * 1388818294740297792) :
    Lc * 100 ≤ 94 * 27767032438524099 := by
  have hj' : j ≤ 30 := by omega
  interval_cases j <;> norm_num at hdc <;> omega

/-- **Theorem R1 at `n = 64`, rate `1/2`, agreement `k + 1 = 33`, any field with a primitive
`64`-th root of unity, conditional on `IL₃` for the centre.** Every list has at most
`P(64, 32) = C(64, 31)/64 = 27767032438524099` codewords, and a centre that is not rational
(not in `span(ev₀, ev_∞)`, i.e. not product class) has at most `0.94 P(64, 32)`. -/
theorem r1_n64_of_ilBound {ζ : F} (hζ : IsPrimitiveRoot ζ 64) (u : F → F)
    (hIL : ILBound (muSet ζ 64) (synd (muSet ζ 64) u) 3) (L : Finset F[X])
    (hL : ∀ p ∈ L, IsMem (muSet ζ 64) u 32 p) :
    L.card ≤ 27767032438524099 ∧
      (¬ HasRep (synd (muSet ζ 64) u) 31 ∅ → L.card * 100 ≤ 94 * 27767032438524099) := by
  have hD := dom_muSet hζ (by norm_num)
  rcases r1_core hD (k := 32) (by norm_num) (by norm_num) u 3 hIL L hL with
    h | ⟨hrat, z0, hz⟩ | ⟨hnr, j, y0, z0, Fc, M, S, hj1, hje, hy0, hLc, hS, hF, hdc⟩
  · rw [choose_34_32, choose_64_32] at h
    constructor <;> [omega; exact fun _ => by omega]
  · exact ⟨hz.trans (card_class_le_P64 hζ z0), fun h => absurd hrat h⟩
  · have hF' := hF.trans (card_anchor_class_le hζ y0 z0 hy0)
    norm_num at hje hdc hS
    rw [choose_34_32, choose_64_32] at hS
    rw [choose_64_29] at hdc
    have := numeric_n64 j Fc M S L.card hj1 hje hLc hS hF' (by simpa using hdc)
    exact ⟨by omega, fun _ => this⟩

/-- **Theorem R1 at `n = 64`, rate `1/2`, agreement `33`, characteristic `0` (unconditional).**
Let `F` be a field of characteristic `0` containing a primitive `64`-th root of unity `ζ`, and
`G = μ_64`. For the Reed–Solomon code `RS[F, μ_64, 32]` at agreement `k + 1 = 33`
(radius `e = 31`):
1. every received word has at most `P(64,32) = C(64,31)/64 = 27767032438524099` codewords;
2. this is attained (by the word `x^63 + β x^32` of a product class);
3. a received word whose centre is not rational (not product class) has at most
   `0.94 · P(64,32)` codewords; in particular every word attaining the maximum has a rational
   centre `Φ ∈ span(ev₀, ev_∞)` (the product class is the unique maximiser). -/
theorem r1_rate_half_n64_charZero [CharZero F] {ζ : F} (hζ : IsPrimitiveRoot ζ 64) :
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 64) u 32 p) →
      L.card ≤ 27767032438524099) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 64) u 32 p) ∧
      L.card = 27767032438524099) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 64) u 32 p) →
      ¬ HasRep (synd (muSet ζ 64) u) 31 ∅ → L.card * 100 ≤ 94 * 27767032438524099) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 64) u 32 p) →
      L.card = 27767032438524099 → HasRep (synd (muSet ζ 64) u) 31 ∅) := by
  have hIL : ∀ u : F → F, ILBound (muSet ζ 64) (synd (muSet ζ 64) u) 3 := fun u =>
    ilBound_charZero 6 (muSet ζ 64) (fun x hx => by
      simpa using pow_eq_one_of_mem_muSet hζ hx) _
  refine ⟨fun u L hL => (r1_n64_of_ilBound hζ u (hIL u) L hL).1, ?_,
    fun u L hL => (r1_n64_of_ilBound hζ u (hIL u) L hL).2, fun u L hL hP => ?_⟩
  · obtain ⟨u, L, hL, hc⟩ := attained hζ (n := 64) (k := 32) (by norm_num) (by norm_num) (-1)
      (by norm_num)
    refine ⟨u, L, hL, ?_⟩
    have h1 := card_class_le_P64 hζ (-1)
    have h2 := P64_le_card_class hζ
    norm_num at hc
    omega
  · by_contra hnr
    have := (r1_n64_of_ilBound hζ u (hIL u) L hL).2 hnr
    omega

/-- **The same over any field (e.g. `𝔽_p`), conditional on lane 18's classification
hypothesis `ClassifiesTriples ζ 5`** (concurrent triples of chords of `μ_64` are those of
characteristic `0`). Lane 18 computed (not formalised) that over `𝔽_p`, `p ≡ 1 (mod 64)`, IL₃
holds for every `p > 708,158,977` and the classification for every `p > 76,615,939,073`. -/
theorem r1_rate_half_n64_of_classifies {ζ : F} (hζ : IsPrimitiveRoot ζ 64)
    (hcl : S16L18IL3.ClassifiesTriples ζ 5) :
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 64) u 32 p) →
      L.card ≤ 27767032438524099) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 64) u 32 p) ∧
      L.card = 27767032438524099) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ 64) u 32 p) →
      ¬ HasRep (synd (muSet ζ 64) u) 31 ∅ → L.card * 100 ≤ 94 * 27767032438524099) := by
  have hζ' : IsPrimitiveRoot ζ (2 ^ (5 + 1)) := by norm_num; exact hζ
  have hIL : ∀ u : F → F, ILBound (muSet ζ 64) (synd (muSet ζ 64) u) 3 := fun u =>
    ilBound_of_classifies (by norm_num) hζ' hcl (muSet ζ 64) (fun x hx => by
      simpa using pow_eq_one_of_mem_muSet hζ hx) _
  refine ⟨fun u L hL => (r1_n64_of_ilBound hζ u (hIL u) L hL).1, ?_,
    fun u L hL => (r1_n64_of_ilBound hζ u (hIL u) L hL).2⟩
  obtain ⟨u, L, hL, hc⟩ := attained hζ (n := 64) (k := 32) (by norm_num) (by norm_num) (-1)
    (by norm_num)
  refine ⟨u, L, hL, ?_⟩
  have h1 := card_class_le_P64 hζ (-1)
  have h2 := P64_le_card_class hζ
  norm_num at hc
  omega

#print axioms r1_rate_half_n64_charZero
#print axioms r1_rate_half_n64_of_classifies
#print axioms r1_n64_of_ilBound

end ArkLib.ProximityGap.Frontier.S16L29R1
