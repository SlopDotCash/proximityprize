/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.Phi256GaloisOrbits
import ArkLib.Research.ProximityGap.Frontier.ExchangeChargeBridge

/-!
# Scaling-and-swap normalization from `μ_256` orbits to `PairChargeCapEight`

Dual-stacked on `Phi256GaloisOrbits.lean` (PR AA) and `ExchangeChargeBridge.lean` (PR Y,
`#5248`). Formalizes the normalization sentence of
`docs/research/proximity-gap/coupled-half-fibres.md` (lines `225–227`):
> "The finite calculation normalizes the outside pair by scaling and swapping to `1, ζ^b` for
> `1 ≤ b ≤ 128`, `ζ = 7^{(p-1)/256}` with `ζ^{128} = -1`."

Main results:
1. **`pairCharge_scale`, `prod_ratio_scale`, `prod_ratio_swap`:** over any field `F`, scaling
   `(D, p, q) ↦ (D * c, p * c, q * c)` (`c ≠ 0`) preserves both `ExchangedHitsCharge.pairCharge`
   and `∏ x ∈ D, (x - p) / (x - q)`, while swapping `p ↔ q` preserves `pairCharge` and inverts
   the ratio product (when `p, q ∉ D`).
2. **`profile_eq_prod_ratio`:** identifies `RatioProductNorm.profile z d a` with
   `∏ x ∈ (Finset.univ.image a).image (z ^ ·), (x - 1) / (x - z ^ d)` for injective `a : Fin 3 → ℕ`.
3. **`pairCharge_cap_eight_of_127_rows_256`:** works over **any** field `F` with a primitive
   256th root `z : F` (including BLS12-381 `ZMod P_BLS`): verifying the charge cap `≤ 8` on the
   `127` normalized rows `1 ≤ d ≤ 127` at `z` yields `ExchangeChargeBridge.PairChargeCapEight`
   for every `U ⊆ μ_256`, `Hf ⊆ U`, and `a : ℕ`.
4. **`pairCharge_cap_eight_of_seven_orbits_256` & `sum_excess_le_fullExactQ_of_seven_orbits_256`:**
   for every prime `p > 2 ^ 448` (`256 ∣ p - 1`) and any field `K` (`[NeZero (256 : K)]`) with
   primitive 256th root `w : K`, checking just the `7` nonantipodal Galois orbits `2 ^ j` (`j < 7`)
   at `w` proves `PairChargeCapEight U Hf a` and feeds straight into `NonfullFamily.fullExactQ`.
5. **`antipodal_triple_cap_of_orbit7_256`:** for every prime `p > 2 ^ 448`, any `S ⊆ μ_256`,
   and any `p0 ∈ μ_256`, checking the single orbit `d = 128` at `w : K` bounds the count of
   `3`-subsets `D3 ⊆ S \ {p0, -p0}` sharing any product `∏ x ∈ D3, (x - p0) / (x + p0) = τ`.

Note: Closes the normalization bridge from `ExchangeChargeBridge.PairChargeCapEight` (and the
antipodal triple count) to the `127` normalized rows (any prime `256 ∣ p - 1`, incl. BLS12-381)
and to the `7 + 1` Galois orbits (all primes `p > 2 ^ 448`). Kernel-verified finite evaluations
of those rows/orbits and connecting to `RankReview.listAnswer` remain open.
-/

set_option autoImplicit false

namespace ProximityGap.Phi256ChargeCapBridge

open Finset
open ProximityGap.ExchangedHitsCharge ProximityGap.ExchangeChargeBridge
open ProximityGap.RatioProductNorm ProximityGap.Phi256GaloisOrbits
open ProximityGap.CoupledSamplingAndColumns ProximityGap.NonfullFamily
open scoped BigOperators

section ScalingAndSwap

variable {F : Type*} [Field F] [DecidableEq F]

/-- Scaling a set and outside pair by any nonzero `c : F` preserves `pairCharge`. -/
theorem pairCharge_scale (D : Finset F) (p q c : F) (hc : c ≠ 0) :
    pairCharge (D.image (· * c)) (p * c) (q * c) = pairCharge D p q := by
  classical
  have hinj : Function.Injective (fun x : F => x * c) := mul_left_injective₀ hc
  have hneg_mem : ∀ x : F, -(x * c) ∈ D.image (· * c) ↔ -x ∈ D := by
    intro x
    rw [show -(x * c) = (-x) * c by ring]
    exact ⟨fun hm => by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
        rwa [← hinj hyx],
      fun hm => Finset.mem_image_of_mem _ hm⟩
  have hanti : (q * c = -(p * c)) ↔ (q = -p) := by
    rw [show -(p * c) = (-p) * c by ring]
    exact ⟨fun h => hinj h, fun h => by rw [h]⟩
  have hrefl : isReflected (D.image (· * c)) (p * c) (q * c) ↔ isReflected D p q := by
    constructor
    · rintro ⟨a', ha', b', hb', hab', hp'⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      refine ⟨a, ha, b, hb, fun h => hab' (by rw [h]), ?_⟩
      have hcc : c * c ≠ 0 := mul_ne_zero hc hc
      exact mul_right_cancel₀ hcc (by linear_combination hp')
    · rintro ⟨a, ha, b, hb, hab, hp⟩
      exact ⟨a * c, Finset.mem_image_of_mem _ ha, b * c, Finset.mem_image_of_mem _ hb,
        fun h => hab (hinj h), by linear_combination c * c * hp⟩
  have hha : hasAntipodal (D.image (· * c)) ↔ hasAntipodal D := by
    constructor
    · rintro ⟨a', ha', hna'⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      exact ⟨a, ha, (hneg_mem a).mp hna'⟩
    · rintro ⟨a, ha, hna⟩
      exact ⟨a * c, Finset.mem_image_of_mem _ ha, (hneg_mem a).mpr hna⟩
  have hrat : hasRatioOrNegProd (D.image (· * c)) (p * c) (q * c) ↔ hasRatioOrNegProd D p q := by
    have hcc : c * c ≠ 0 := mul_ne_zero hc hc
    constructor
    · rintro ⟨a', ha', b', hb', hab', hdisj⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      refine ⟨a, ha, b, hb, fun h => hab' (by rw [h]), ?_⟩
      rcases hdisj with h1 | h2 | h3
      · left; exact mul_right_cancel₀ hcc (by linear_combination h1)
      · right; left; exact mul_right_cancel₀ hcc (by linear_combination h2)
      · right; right; exact mul_right_cancel₀ hcc (by linear_combination h3)
    · rintro ⟨a, ha, b, hb, hab, hdisj⟩
      refine ⟨a * c, Finset.mem_image_of_mem _ ha, b * c, Finset.mem_image_of_mem _ hb,
        fun h => hab (hinj h), ?_⟩
      rcases hdisj with h1 | h2 | h3
      · left; linear_combination c * c * h1
      · right; left; linear_combination c * c * h2
      · right; right; linear_combination c * c * h3
  have himg : @Finset.image F F _ (· * c) D = D.image (· * c) := by convert rfl
  rw [himg]
  unfold pairCharge
  simp only [hanti, hrefl, hha, hneg_mem p, hneg_mem q, hrat]
  by_cases h1 : q = -p <;> simp only [h1, ↓reduceIte]
  by_cases h2 : isReflected D p q <;> simp only [h2, ↓reduceIte]
  by_cases h3 : hasAntipodal D ∨ -p ∈ D ∧ -q ∈ D <;> simp only [h3, ↓reduceIte]

/-- Scaling `(D, p, q)` by any nonzero `c : F` preserves the triple ratio product. -/
theorem prod_ratio_scale (D : Finset F) (p q c : F) (hc : c ≠ 0) :
    ∏ y ∈ D.image (· * c), (y - p * c) / (y - q * c) =
      ∏ x ∈ D, (x - p) / (x - q) := by
  rw [Finset.prod_image (fun x _ y _ h => mul_left_injective₀ hc h)]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [show x * c - p * c = (x - p) * c by ring,
    show x * c - q * c = (x - q) * c by ring,
    mul_div_mul_right _ _ hc]

omit [DecidableEq F] in
/-- Swapping `p` and `q` inverts the ratio product (for `p, q ∉ D`). -/
theorem prod_ratio_swap (D : Finset F) (p q : F) (hp : p ∉ D) (hq : q ∉ D) :
    ∏ x ∈ D, (x - q) / (x - p) = (∏ x ∈ D, (x - p) / (x - q))⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hxp : x - p ≠ 0 := sub_ne_zero.mpr fun h => hp (h ▸ hx)
  have hxq : x - q ≠ 0 := sub_ne_zero.mpr fun h => hq (h ▸ hx)
  field_simp [hxp, hxq]

/-- For an injective `a : Fin 3 → ℕ` taking values `< 256`, `RatioProductNorm.profile z d a`
equals `∏ x ∈ (univ.image a).image (z ^ ·), (x - 1) / (x - z ^ d)`. -/
theorem profile_eq_prod_ratio {z : F} (hz : IsPrimitiveRoot z 256)
    (d : ℕ) (a : Fin 3 → ℕ) (ha_lt : ∀ r, a r < 256) (ha_inj : Function.Injective a) :
    ∏ x ∈ (Finset.univ.image a).image (fun i => z ^ i), (x - 1) / (x - z ^ d) =
      profile z d a := by
  have hz_inj : Set.InjOn (fun i : ℕ => z ^ i) (Finset.univ.image a : Set ℕ) := by
    intro i hi j hj hij
    obtain ⟨ri, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨rj, _, rfl⟩ := Finset.mem_image.mp hj
    exact hz.pow_inj (ha_lt ri) (ha_lt rj) hij
  rw [Finset.prod_image hz_inj, Finset.prod_image (fun r _ s _ h => ha_inj h)]
  rfl

/-- Helper: every `3`-element `S : Finset ℕ` has an injective enumeration `a : Fin 3 → ℕ`. -/
private lemma exists_fin3_enum {S : Finset ℕ} (hS : S.card = 3) :
    ∃ a : Fin 3 → ℕ, Function.Injective a ∧ Finset.univ.image a = S := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  refine ⟨![x, y, z], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, rfl⟩; fin_cases r <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩

omit [DecidableEq F] in
/-- Helper: `-(z ^ i) = z ^ ((i + 128) % 256)` for a primitive 256th root `z : F`. -/
private lemma neg_eq_pow_add_128 {z : F} (hz : IsPrimitiveRoot z 256) (i : ℕ) :
    -(z ^ i) = z ^ ((i + 128) % 256) := by
  have h128 : z ^ 128 = -1 := by
    have hsq : (z ^ 128) ^ 2 = 1 := by
      rw [← pow_mul, show 128 * 2 = 256 by decide, hz.pow_eq_one]
    have hne1 : z ^ 128 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have hfac : (z ^ 128 - 1) * (z ^ 128 + 1) = 0 := by linear_combination hsq
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1))
  have hmod : z ^ (i + 128) = z ^ ((i + 128) % 256) := by
    conv_lhs => rw [← Nat.div_add_mod (i + 128) 256, pow_add, pow_mul, hz.pow_eq_one,
      one_pow, one_mul]
  rw [← hmod, pow_add, h128]; ring

omit [DecidableEq F] in
/-- Helper: `z ^ i * (z ^ j)⁻¹ = z ^ ((i + 256 - j) % 256)` for `i, j < 256`. -/
private lemma pow_mul_inv_256 {z : F} (hz : IsPrimitiveRoot z 256)
    {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    z ^ i * (z ^ j)⁻¹ = z ^ ((i + 256 - j) % 256) := by
  have hzj : z ^ j ≠ 0 := pow_ne_zero j (hz.ne_zero (by decide))
  refine mul_right_cancel₀ hzj ?_
  rw [mul_assoc, inv_mul_cancel₀ hzj, mul_one, ← pow_add]
  have hmod : z ^ ((i + 256 - j) % 256) = z ^ (i + 256 - j) := by
    conv_rhs => rw [← Nat.div_add_mod (i + 256 - j) 256, pow_add, pow_mul, hz.pow_eq_one,
      one_pow, one_mul]
  rw [pow_add, hmod, ← pow_add, show i + 256 - j + j = i + 256 by omega,
    pow_add, hz.pow_eq_one, mul_one]

/-- Helper: discrete log `< 256` on `μ_256` (defaults to `0` off `μ_256`). -/
private noncomputable def log256 (z : F) (x : F) : ℕ :=
  open scoped Classical in
  if h : ∃ i < 256, x = z ^ i then Classical.choose h else 0

omit [DecidableEq F] in
private lemma log256_spec {z : F} {x : F} (hx : ∃ i < 256, x = z ^ i) :
    log256 z x < 256 ∧ x = z ^ log256 z x := by
  unfold log256
  simp only [dite_eq_left hx]
  exact Classical.choose_spec hx

omit [DecidableEq F] in
private lemma log256_injOn {z : F} {S : Finset F} (hS : ∀ x ∈ S, ∃ i < 256, x = z ^ i) :
    Set.InjOn (log256 z) (S : Set F) := by
  intro x hx y hy hxy
  rw [(log256_spec (hS x hx)).2, (log256_spec (hS y hy)).2, hxy]

/-- Core normalization lemma: scaling by `base⁻¹` reduces any `(p, q) ⊆ μ_256` (`p ≠ q`,
`q * p⁻¹ = z ^ d`, `1 ≤ d < 256`) to normalized `(1, z ^ d)` and exponent triples in
`{1, …, 255} \ {d}`. -/
private lemma reduce_oriented_256 {z : F} (hz : IsPrimitiveRoot z 256)
    {S : Finset F} (hS : ∀ x ∈ S, ∃ i < 256, x = z ^ i)
    {p q : F} (hp_mu : ∃ i < 256, p = z ^ i) (hq_mu : ∃ i < 256, q = z ^ i)
    (hpS : p ∉ S) (hqS : q ∉ S)
    {d : ℕ} (_hd1 : 1 ≤ d) (_hd2 : d < 256) (hqp : q * p⁻¹ = z ^ d)
    (τ : F) :
    let filt := (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p) / (x - q) = τ)
    ∃ T : Finset (Finset ℕ),
      (∀ E ∈ T, E ⊆ (Finset.Ico 1 256).erase d ∧ E.card = 3 ∧
        ∃ a : Fin 3 → ℕ, Finset.univ.image a = E ∧ profile z d a = τ) ∧
      T.card = filt.card ∧
      ∑ D3 ∈ filt, pairCharge D3 p q =
        ∑ E ∈ T, pairCharge (E.image (fun i => z ^ i)) 1 (z ^ d) := by
  classical
  dsimp only
  set filt := (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p) / (x - q) = τ)
  obtain ⟨ip, hip, hpeq⟩ := hp_mu
  have hp0 : p ≠ 0 := hpeq ▸ pow_ne_zero ip (hz.ne_zero (by decide))
  have hpinv0 : p⁻¹ ≠ 0 := inv_ne_zero hp0
  let φ : Finset F → Finset ℕ := fun D3 => (D3.image (· * p⁻¹)).image (log256 z)
  have hscaled_mu : ∀ x ∈ S, ∃ i < 256, x * p⁻¹ = z ^ i := by
    intro x hx
    obtain ⟨ix, hix, hxeq⟩ := hS x hx
    refine ⟨(ix + 256 - ip) % 256, Nat.mod_lt _ (by decide), ?_⟩
    rw [hxeq, hpeq, pow_mul_inv_256 hz hix hip]
  have hE_img : ∀ D3 ∈ filt, (φ D3).image (fun i => z ^ i) = D3.image (· * p⁻¹) := by
    intro D3 hD3
    have hsub : D3 ⊆ S := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD3).1).1
    ext y; simp only [φ, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      exact (log256_spec (hscaled_mu x (hsub hx))).2
    · rintro ⟨x, hx, rfl⟩
      exact ⟨log256 z (x * p⁻¹), ⟨x * p⁻¹, ⟨x, hx, rfl⟩, rfl⟩,
        (log256_spec (hscaled_mu x (hsub hx))).2.symm⟩
  have hφ_inj : Set.InjOn φ (filt : Set (Finset F)) := by
    intro D1 h1 D2 h2 heq
    have himg : D1.image (· * p⁻¹) = D2.image (· * p⁻¹) := by
      rw [← hE_img D1 h1, ← hE_img D2 h2, heq]
    ext x; constructor
    · intro hx
      have hm : x * p⁻¹ ∈ D2.image (· * p⁻¹) := himg ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
      rwa [← mul_left_injective₀ hpinv0 hyx]
    · intro hx
      have hm : x * p⁻¹ ∈ D1.image (· * p⁻¹) := himg.symm ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
      rwa [← mul_left_injective₀ hpinv0 hyx]
  refine ⟨filt.image φ, ?_, Finset.card_image_of_injOn hφ_inj, ?_⟩
  · intro E hE
    obtain ⟨D3, hD3, rfl⟩ := Finset.mem_image.mp hE
    have hD3m := Finset.mem_filter.mp hD3
    have hsub : D3 ⊆ S := (Finset.mem_powersetCard.mp hD3m.1).1
    have hcard3 : D3.card = 3 := (Finset.mem_powersetCard.mp hD3m.1).2
    have hprod : ∏ x ∈ D3, (x - p) / (x - q) = τ := hD3m.2
    have hsc_sub : ∀ y ∈ D3.image (· * p⁻¹), ∃ i < 256, y = z ^ i := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hscaled_mu x (hsub hx)
    have hE_sub : φ D3 ⊆ (Finset.Ico 1 256).erase d := by
      intro i hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hsp := log256_spec (hscaled_mu x (hsub hx))
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Ico.mpr ⟨?_, hsp.1⟩⟩
      · intro hEq
        have : x * p⁻¹ = q * p⁻¹ := by rw [hsp.2, hEq, hqp]
        exact hqS (mul_left_injective₀ hpinv0 this ▸ hsub hx)
      · by_contra h0
        have hEq0 : log256 z (x * p⁻¹) = 0 := by omega
        have : x * p⁻¹ = p * p⁻¹ := by rw [hsp.2, hEq0, pow_zero, mul_inv_cancel₀ hp0]
        exact hpS (mul_left_injective₀ hpinv0 this ▸ hsub hx)
    have hE_card : (φ D3).card = 3 := by
      rw [show φ D3 = (D3.image (· * p⁻¹)).image (log256 z) from rfl,
        Finset.card_image_of_injOn (log256_injOn hsc_sub),
        Finset.card_image_of_injOn (fun x _ y _ h => mul_left_injective₀ hpinv0 h),
        hcard3]
    obtain ⟨a, ha_inj, ha_img⟩ := exists_fin3_enum hE_card
    have ha_lt : ∀ r, a r < 256 := fun r =>
      (Finset.mem_Ico.mp (Finset.mem_erase.mp (hE_sub (ha_img ▸ Finset.mem_image_of_mem a
        (Finset.mem_univ r)))).2).2
    refine ⟨hE_sub, hE_card, a, ha_img, ?_⟩
    rw [← profile_eq_prod_ratio hz d a ha_lt ha_inj, ha_img, hE_img D3 hD3,
      show (1 : F) = p * p⁻¹ from (mul_inv_cancel₀ hp0).symm, ← hqp,
      prod_ratio_scale D3 p q p⁻¹ hpinv0, hprod]
  · rw [Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun D3 hD3 => ?_
    rw [hE_img D3 hD3, show (1 : F) = p * p⁻¹ from (mul_inv_cancel₀ hp0).symm, ← hqp,
      pairCharge_scale D3 p q p⁻¹ hpinv0]

/-- Over **any** field `F` with a primitive 256th root `z : F` (including BLS12-381 `ZMod P_BLS`),
verifying the charge cap `≤ 8` on the `127` normalized rows `1 ≤ d ≤ 127` at `z` yields
`ExchangeChargeBridge.PairChargeCapEight U Hf a` for all `U ⊆ μ_256`, `Hf ⊆ U`, `a : ℕ`. -/
theorem pairCharge_cap_eight_of_127_rows_256 {z : F} (hz : IsPrimitiveRoot z 256)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ 127 →
      ∀ (τ : F) (T : Finset (Finset ℕ)),
        (∀ E ∈ T, E ⊆ (Finset.Ico 1 256).erase d ∧ E.card = 3 ∧
          ∃ a : Fin 3 → ℕ, Finset.univ.image a = E ∧ profile z d a = τ) →
        (∑ E ∈ T, pairCharge (E.image (fun i => z ^ i)) (1 : F) (z ^ d)) ≤ 8)
    {U Hf : Finset F} (hU : ∀ x ∈ U, ∃ i < 256, x = z ^ i)
    (hHfU : Hf ⊆ U) (a : ℕ) :
    PairChargeCapEight U Hf a := by
  intro S hS p hp q hq hanti τ
  have hS_sub : S ⊆ Hf := (Finset.mem_powersetCard.mp hS).1
  have hS_mu : ∀ x ∈ S, ∃ i < 256, x = z ^ i := fun x hx => hU x (hHfU (hS_sub hx))
  have hpU : p ∈ U := (Finset.mem_sdiff.mp hp).1
  have hpHf : p ∉ Hf := (Finset.mem_sdiff.mp hp).2
  have hqp_ne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqU : q ∈ U := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).1
  have hqHf : q ∉ Hf := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).2
  have hpS : p ∉ S := fun h => hpHf (hS_sub h)
  have hqS : q ∉ S := fun h => hqHf (hS_sub h)
  obtain ⟨ip, hip, hpeq⟩ := hU p hpU
  obtain ⟨iq, hiq, hqeq⟩ := hU q hqU
  have hp0 : p ≠ 0 := hpeq ▸ pow_ne_zero ip (hz.ne_zero (by decide))
  have hq0 : q ≠ 0 := hqeq ▸ pow_ne_zero iq (hz.ne_zero (by decide))
  set d := (iq + 256 - ip) % 256
  have hd_lt : d < 256 := Nat.mod_lt _ (by decide)
  have hqp_eq : q * p⁻¹ = z ^ d := by rw [hqeq, hpeq, pow_mul_inv_256 hz hiq hip]
  have hd_ne0 : d ≠ 0 := fun h0 => by
    have : q * p⁻¹ = 1 := by rw [hqp_eq, h0, pow_zero]
    exact hqp_ne (by
      have := congrArg (· * p) this
      simpa [inv_mul_cancel_right₀ hp0] using this)
  have hd_ne128 : d ≠ 128 := fun h128 => by
    have : q * p⁻¹ = -1 := by
      rw [hqp_eq, h128, show (128 : ℕ) = (0 + 128) % 256 by decide,
        ← neg_eq_pow_add_128 hz 0, pow_zero]
    exact hanti (by
      have := congrArg (· * p) this
      simpa [inv_mul_cancel_right₀ hp0] using this)
  by_cases hle : d ≤ 127
  · obtain ⟨T, hT, _, hsum⟩ := reduce_oriented_256 hz hS_mu ⟨ip, hip, hpeq⟩ ⟨iq, hiq, hqeq⟩
      hpS hqS (by omega) hd_lt hqp_eq τ
    rw [hsum]
    exact hrows d (by omega) hle τ T hT
  · -- Swap p and q: p * q⁻¹ = z ^ (256 - d) with 1 ≤ 256 - d ≤ 127, and τ ↦ τ⁻¹.
    set d' := 256 - d
    have hd'1 : 1 ≤ d' := by omega
    have hd'2 : d' ≤ 127 := by omega
    have hpq_eq : p * q⁻¹ = z ^ d' := by
      have hinv : p * q⁻¹ = (q * p⁻¹)⁻¹ := by field_simp [hp0, hq0]
      rw [hinv, hqp_eq]
      have := pow_mul_inv_256 hz (by decide : 0 < 256) hd_lt
      simpa [d', Nat.mod_eq_of_lt (by omega : 256 - d < 256)] using this
    have hfilt_eq :
        (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p) / (x - q) = τ) =
        (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - q) / (x - p) = τ⁻¹) := by
      ext D3; simp only [Finset.mem_filter]
      refine and_congr_right fun hD3 => ?_
      have hsub : D3 ⊆ S := (Finset.mem_powersetCard.mp hD3).1
      rw [prod_ratio_swap D3 p q (fun h => hpS (hsub h)) (fun h => hqS (hsub h))]
      exact ⟨fun h => by rw [h], fun h => inv_injective h⟩
    obtain ⟨T, hT, _, hsum⟩ := reduce_oriented_256 hz hS_mu ⟨iq, hiq, hqeq⟩ ⟨ip, hip, hpeq⟩
      hqS hpS hd'1 (by omega) hpq_eq τ⁻¹
    calc ∑ D3 ∈ (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p) / (x - q) = τ),
            pairCharge D3 p q
        = ∑ D3 ∈ (S.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - q) / (x - p) = τ⁻¹),
            pairCharge D3 q p := by
          rw [hfilt_eq]
          exact Finset.sum_congr rfl fun D3 _ => pairCharge_symm D3 p q
      _ = ∑ E ∈ T, pairCharge (E.image (fun i => z ^ i)) 1 (z ^ d') := hsum
      _ ≤ 8 := hrows d' hd'1 hd'2 τ⁻¹ T hT

/-- For every prime `p > 2 ^ 448` (`256 ∣ p - 1`) and any field `K` (`[NeZero (256 : K)]`)
with a primitive 256th root `w : K`, bounding `pairCharge` sum `≤ 8` on the `7` nonantipodal
Galois orbits `2 ^ j` (`j < 7`) at `w` proves `ExchangeChargeBridge.PairChargeCapEight U Hf a`
for every `U ⊆ μ_256`, `Hf ⊆ U`, and `a : ℕ`. -/
theorem pairCharge_cap_eight_of_seven_orbits_256
    {p : ℕ} [Fact p.Prime] [NeZero (256 : ZMod p)]
    {K : Type*} [Field K] [DecidableEq K] [NeZero (256 : K)]
    (hp : 2 ^ 448 < p)
    {z : ZMod p} {w : K} (hz : IsPrimitiveRoot z 256) (hw : IsPrimitiveRoot w 256)
    (horbit : ∀ j : ℕ, j < 7 →
      ∀ (τ : K) (T : Finset (Finset ℕ)),
        (∀ E ∈ T, E ⊆ (Finset.Ico 1 256).erase (2 ^ j) ∧ E.card = 3 ∧
          ∃ a : Fin 3 → ℕ, Finset.univ.image a = E ∧ profile w (2 ^ j) a = τ) →
        (∑ E ∈ T, pairCharge (E.image (fun i => w ^ i)) (1 : K) (w ^ (2 ^ j))) ≤ 8)
    {U Hf : Finset (ZMod p)} (hU : ∀ x ∈ U, ∃ i < 256, x = z ^ i)
    (hHfU : Hf ⊆ U) (a : ℕ) :
    PairChargeCapEight U Hf a := by
  refine pairCharge_cap_eight_of_127_rows_256 hz ?_ hU hHfU a
  intro d hd1 hd2 τ T hT
  have h := pairCharge_cap_of_seven_orbits_256 hp hz hw 8 (by
    intro j hj τ' T' hT'
    convert horbit j hj τ' T' hT') hd1 (by omega) (by omega) τ T hT
  convert h

/-- End-to-end composition from the `7` nonantipodal `μ_256` Galois orbits at any field `K`
(`h2 : (2 : ZMod p) ≠ 0`, `[NeZero (256 : K)]`) directly to `NonfullFamily.fullExactQ` for every
prime `p > 2 ^ 448` (`256 ∣ p - 1`). -/
theorem sum_excess_le_fullExactQ_of_seven_orbits_256
    {μ : Type*} [DecidableEq μ]
    {p : ℕ} [Fact p.Prime] [NeZero (256 : ZMod p)]
    {K : Type*} [Field K] [DecidableEq K] [NeZero (256 : K)]
    (hp : 2 ^ 448 < p) (h2 : (2 : ZMod p) ≠ 0)
    {z : ZMod p} {w : K} (hz : IsPrimitiveRoot z 256) (hw : IsPrimitiveRoot w 256)
    (horbit : ∀ j : ℕ, j < 7 →
      ∀ (τ : K) (T : Finset (Finset ℕ)),
        (∀ E ∈ T, E ⊆ (Finset.Ico 1 256).erase (2 ^ j) ∧ E.card = 3 ∧
          ∃ a : Fin 3 → ℕ, Finset.univ.image a = E ∧ profile w (2 ^ j) a = τ) →
        (∑ E ∈ T, pairCharge (E.image (fun i => w ^ i)) (1 : K) (w ^ (2 ^ j))) ≤ 8)
    (U : Finset (ZMod p)) (M : Finset μ) (H : μ → Finset (ZMod p))
    (g : μ → Polynomial (ZMod p)) (y : ZMod p → ZMod p) (j extra : ℕ)
    (hj : 1 ≤ j) (hU : ∀ x ∈ U, ∃ i < 256, x = z ^ i)
    (hHU : ∀ m ∈ M, H m ⊆ U)
    (hsize : ∀ m ∈ M, j + 2 ≤ (H m).card)
    (hagree : ∀ m ∈ M, ∀ x ∈ H m, (g m).eval x = y x)
    (hginj : Set.InjOn g (M : Set μ))
    (hinter_eq : ∀ m ∈ M, ∀ m' ∈ M.erase m,
      (nearCols U (j + 2) (H m) ∩ nearCols U (j + 2) (H m')).Nonempty →
      (H m ∩ H m').card = j - 1)
    (hdiff : ∀ m ∈ M, ∀ m' ∈ M.erase m, (H m ∩ H m').card = j - 1 →
      ∃ c : ZMod p, c ≠ 0 ∧ g m' - g m = Polynomial.C c * locator (H m ∩ H m'))
    (hle : j + 2 + extra ≤ U.card) :
    ∑ m ∈ M, (if j + 2 + extra ≤ (H m).card then (((H m).card - (j + 2) - extra + 1 : ℕ) : ℚ)
              else 0) ≤
      fullExactQ j U.card extra := by
  have hU0 : (0 : ZMod p) ∉ U := by
    intro h0
    obtain ⟨i, _, hi⟩ := hU 0 h0
    exact pow_ne_zero i (hz.ne_zero (by decide)) hi.symm
  exact sum_excess_le_fullExactQ_of_charge_cap U M H g y j extra h2 hj hU0 hHU hsize hagree hginj
    hinter_eq hdiff
    (fun m hm => pairCharge_cap_eight_of_seven_orbits_256 hp hz hw horbit hU (hHU m hm) (j + 2))
    hle

/-- Antipodal (`d = 128`) triple-count transfer for arbitrary `S ⊆ μ_256` and `p0 ∈ μ_256`:
for every prime `p > 2 ^ 448` (`256 ∣ p - 1`), bounding triple classes at `(w, 128)` by `B`
bounds the number of `3`-subsets `D3 ⊆ S \ {p0, -p0}` with `∏ x ∈ D3, (x - p0) / (x + p0) = τ`
by `B`. -/
theorem antipodal_triple_cap_of_orbit7_256
    {p : ℕ} [Fact p.Prime] [NeZero (256 : ZMod p)]
    {K : Type*} [Field K] [NeZero (256 : K)]
    (hp : 2 ^ 448 < p)
    {z : ZMod p} {w : K} (hz : IsPrimitiveRoot z 256) (hw : IsPrimitiveRoot w 256)
    (B : ℕ)
    (horbit : ∀ (τ : K) (T : Finset (Finset ℕ)),
      (∀ E ∈ T, E ⊆ (Finset.Ico 1 256).erase 128 ∧ E.card = 3 ∧
        ∃ a : Fin 3 → ℕ, Finset.univ.image a = E ∧ profile w 128 a = τ) →
      T.card ≤ B)
    {S : Finset (ZMod p)} (hS : ∀ x ∈ S, ∃ i < 256, x = z ^ i)
    {p0 : ZMod p} (hp0_mu : ∃ i < 256, p0 = z ^ i) (τ : ZMod p) :
    ((((S.erase p0).erase (-p0)).powersetCard 3).filter
      (fun D3 => ∏ x ∈ D3, (x - p0) / (x + p0) = τ)).card ≤ B := by
  set S' := (S.erase p0).erase (-p0)
  have hS'_mu : ∀ x ∈ S', ∃ i < 256, x = z ^ i := fun x hx =>
    hS x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  obtain ⟨ip, hip, hpeq⟩ := hp0_mu
  have hp0_ne : p0 ≠ 0 := hpeq ▸ pow_ne_zero ip (hz.ne_zero (by decide))
  have hnp0_mu : ∃ i < 256, -p0 = z ^ i :=
    ⟨(ip + 128) % 256, Nat.mod_lt _ (by decide), by rw [hpeq, neg_eq_pow_add_128 hz ip]⟩
  have hqp : (-p0) * p0⁻¹ = z ^ 128 := by
    rw [neg_mul, mul_inv_cancel₀ hp0_ne,
      show (128 : ℕ) = (0 + 128) % 256 by decide, ← neg_eq_pow_add_128 hz 0, pow_zero]
  have hfilt : (S'.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p0) / (x + p0) = τ) =
      (S'.powersetCard 3).filter (fun D3 => ∏ x ∈ D3, (x - p0) / (x - (-p0)) = τ) := by
    simp only [sub_neg_eq_add]
  rw [hfilt]
  obtain ⟨T, hT, hcard, _⟩ := reduce_oriented_256 hz hS'_mu ⟨ip, hip, hpeq⟩ hnp0_mu
    (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl)
    (fun h => (Finset.mem_erase.mp h).1 rfl)
    (by decide : 1 ≤ 128) (by decide : 128 < 256) hqp τ
  rw [← hcard]
  exact antipodal_cap_of_orbit7_256 hp hz hw B horbit τ T hT

end ScalingAndSwap

end ProximityGap.Phi256ChargeCapBridge
