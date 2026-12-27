/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.RatioProductNorm
import ArkLib.Research.ProximityGap.Frontier.ExchangedHitsCharge

/-!
# Order-256 cyclotomic transfer and 8-orbit Galois reduction for exchange charges

Stacks on `RatioProductNorm.lean` (on `main`) and `ExchangedHitsCharge.lean` (PR X, `#5247`).
Formalizes the `n = 256, s = 3` transfer theorem and the 8-orbit Galois reduction covering
all `255` nonzero displacements `d ∈ {1, …, 255}` of `μ_256` via the `8` representatives
`2^j ∈ {1, 2, 4, 8, 16, 32, 64, 128}`:

1. **`height256` & `transfer256`:** since `φ(256) = 128`, `2 ^ ((2 * 3 + 1) * 128) = 2 ^ 896`,
   so for every prime `p > 2 ^ 448` (`[NeZero (256 : ZMod p)]`) and any primitive 256th roots
   `z : ZMod p` and `w : K`, every triple-product equality `profile z d a = profile z d b`
   transfers verbatim to `profile w d a = profile w d b`.
2. **`exists_odd_galois_orbit_256`:** every `1 ≤ d < 256` admits `j ≤ 6` (when `d ≠ 128`) or
   `j = 7` (when `d = 128`) and odd `u < 256` (`Nat.Coprime u 256`) with `(d * u) % 256 = 2 ^ j`.
3. **`profile_pow_odd_256` & `pairCharge_pow_odd_256`:** for any odd `u` and primitive 256th
   root `w : K` (`char K ≠ 2`), `w ^ u` is primitive of order `256`, raising sites by `u`
   maps `profile (w ^ u) d a` to `profile w ((d * u) % 256) (fun r => (a r * u) % 256)`, and
   `ExchangedHitsCharge.pairCharge` is strictly invariant under `x ↦ x ^ u`.
4. **`pairCharge_cap_of_seven_orbits_256` & `antipodal_cap_of_orbit7_256`:** for every prime
   `p > 2 ^ 448` (`256 ∣ p - 1`) and any field `K` (`[NeZero (256 : K)]`, `char K ≠ 2`) with
   a primitive 256th root `w : K`, checking any charge bound `B` on the `7` nonantipodal orbits
   `d ∈ {1, 2, 4, 8, 16, 32, 64}` at `w` implies the same bound `B` on all `254` nonantipodal
   displacements `d ∈ {1, …, 255} \ {128}` at `z : ZMod p`; likewise checking the unweighted
   antipodal triple count bound `B` at `d = 128` transfers directly to `ZMod p`.

Note: Because BLS12-381 has `p < 2 ^ 448` (`255` bits), `height256` applies to all primes
`p > 2 ^ 448` (`256 ∣ p - 1`), not to BLS12-381 itself (which requires the direct `P_BLS`
computation). Formalizing a Lean kernel `decide` check of the `8` orbits on a `61`-bit
auxiliary prime and connecting to `RankReview.listAnswer` remain open.
-/

set_option autoImplicit false

namespace ProximityGap.Phi256GaloisOrbits

open Finset
open ProximityGap.RatioProductNorm ProximityGap.ExchangedHitsCharge
open scoped BigOperators

section HeightAndTransfer

/-- In order `256`, the triple-product cyclotomic height test `2 ^ (7 * φ(256)) < p ^ 2`
is satisfied for every `p > 2 ^ 448`. -/
theorem height256 {p : ℕ} (hp : 2 ^ 448 < p) :
    2 ^ ((2 * 3 + 1) * Nat.totient 256) < p ^ 2 := by
  have hphi : Nat.totient 256 = 128 := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num,
      Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 8)]
    norm_num
  rw [hphi, show (2 : ℕ) ^ ((2 * 3 + 1) * 128) = (2 ^ 448) ^ 2 by rw [← pow_mul]]
  exact Nat.pow_lt_pow_left hp (by decide)

/-- Triple-product equality transfers from any prime `p > 2 ^ 448` (`[NeZero (256 : ZMod p)]`)
to any field `K` (`[NeZero (256 : K)]`) containing a primitive 256th root `w`. -/
theorem transfer256 {p : ℕ} [Fact p.Prime] [NeZero (256 : ZMod p)]
    {K : Type*} [Field K] [NeZero (256 : K)]
    (hp : 2 ^ 448 < p)
    {z : ZMod p} {w : K} (hz : IsPrimitiveRoot z 256) (hw : IsPrimitiveRoot w 256)
    (d : ℕ) (a b : Fin 3 → ℕ)
    (ha : ∀ r, z ^ (a r) ≠ z ^ d) (hb : ∀ r, z ^ (b r) ≠ z ^ d)
    (ha' : ∀ r, w ^ (a r) ≠ w ^ d) (hb' : ∀ r, w ^ (b r) ≠ w ^ d)
    (same : profile z d a = profile z d b) :
    profile w d a = profile w d b :=
  transfer (by decide : 2 < 256) hz hw d a b ha hb ha' hb' same (height256 hp)

end HeightAndTransfer

section GaloisOrbits

/-- Every `1 ≤ d < 256` lies in the odd-multiplication orbit of `2 ^ j` (`j ≤ 7`, with
`j = 7 ↔ d = 128`). -/
theorem exists_odd_galois_orbit_256 {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < 256) :
    ∃ j u : ℕ, j ≤ 7 ∧ (j = 7 ↔ d = 128) ∧ u % 2 = 1 ∧ (d * u) % 256 = 2 ^ j := by
  have hpadic : ∀ k : ℕ, ∀ x : ℕ, 1 ≤ x → x < 2 ^ k →
      ∃ j t : ℕ, j < k ∧ t % 2 = 1 ∧ x = 2 ^ j * t := by
    intro k
    induction k with
    | zero => intro x hx1 hx2; omega
    | succ k' ih =>
      intro x hx1 hx2
      by_cases heven : x % 2 = 0
      · have h2 : 1 ≤ x / 2 ∧ x / 2 < 2 ^ k' := by
          have : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
          omega
        obtain ⟨j, t, hj, ht, heq⟩ := ih (x / 2) h2.1 h2.2
        exact ⟨j + 1, t, by omega, ht, by rw [pow_succ', mul_assoc]; omega⟩
      · exact ⟨0, x, by omega, by omega, by simp⟩
  obtain ⟨j, t, hj, ht, rfl⟩ := hpadic 8 d hd1 (by simpa using hd2)
  have hcop : Nat.Coprime t 256 := by
    have ht2 : Nat.Coprime t 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    exact show Nat.Coprime t (2 ^ 8) from ht2.pow_right 8
  set u := (Nat.gcdA t 256 % (256 : ℤ)).toNat
  have hinv : (t * u) % 256 = 1 := by
    have hbez : (1 : ℤ) = t * Nat.gcdA t 256 + 256 * Nat.gcdB t 256 := by
      have := Nat.gcd_eq_gcd_ab t 256
      rw [hcop.gcd_eq_one] at this; exact this
    have hmod : ((t : ℤ) * (Nat.gcdA t 256 % 256)) % 256 = 1 := by
      have h1 : (t : ℤ) * Nat.gcdA t 256 % 256 = 1 := by omega
      calc (t : ℤ) * (Nat.gcdA t 256 % 256) % 256
          = ((t : ℤ) * Nat.gcdA t 256) % 256 := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        _ = 1 := h1
    have hnn : 0 ≤ Nat.gcdA t 256 % (256 : ℤ) := Int.emod_nonneg _ (by decide)
    have hu_cast : (u : ℤ) = Nat.gcdA t 256 % 256 := Int.toNat_of_nonneg hnn
    have hz : ((t * u : ℕ) : ℤ) % 256 = 1 := by rw [Nat.cast_mul, hu_cast, hmod]
    exact_mod_cast hz
  have hu_odd : u % 2 = 1 := by
    have h2m : (t * u) % 2 = 1 := by
      rw [← Nat.mod_mod_of_dvd (t * u) (by decide : 2 ∣ 256), hinv]
    by_contra he
    have hu0 : u % 2 = 0 := by omega
    rw [Nat.mul_mod, hu0, mul_zero, Nat.zero_mod] at h2m
    omega
  have hmul : (2 ^ j * t * u) % 256 = 2 ^ j := by
    rw [mul_assoc, Nat.mul_mod, hinv, mul_one, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)
  have hj7 : j = 7 ↔ 2 ^ j * t = 128 := by
    constructor
    · rintro rfl
      have ht1 : t = 1 := by omega
      rw [ht1]; norm_num
    · intro h128
      have heq128 : 2 ^ j * t = 2 ^ 7 := by norm_num at h128 ⊢; exact h128
      by_contra hne
      have hdvd : 2 ^ (j + 1) ∣ 2 ^ 7 := Nat.pow_dvd_pow 2 (by omega)
      rw [← heq128, pow_succ] at hdvd
      have : 2 ∣ t := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ j)).mp hdvd
      omega
  exact ⟨j, u, by omega, hj7, hu_odd, hmul⟩

/-- Helper: `w ^ (x * u) = w ^ ((x * u) % 256)` when `w ^ 256 = 1`. -/
private lemma pow_mod_256 {K : Type*} [Field K] {w : K} (hw : w ^ 256 = 1) (n : ℕ) :
    w ^ n = w ^ (n % 256) := by
  have := Nat.div_add_mod n 256
  conv_lhs => rw [← this, pow_add, pow_mul, hw, one_pow, one_mul]

/-- Raising a primitive 256th root to an odd power gives a primitive 256th root. -/
lemma isPrimitiveRoot_pow_odd_256 {K : Type*} [Field K] {w : K}
    (hw : IsPrimitiveRoot w 256) {u : ℕ} (hu : u % 2 = 1) :
    IsPrimitiveRoot (w ^ u) 256 := by
  have hcop : Nat.Coprime u 256 := by
    have h2 : Nat.Coprime u 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    exact show Nat.Coprime u (2 ^ 8) from h2.pow_right 8
  exact hw.pow_of_coprime u hcop

/-- Rewriting `profile (w ^ u) d a` in terms of `w` and the multiplied exponents. -/
theorem profile_pow_odd_256 {K : Type*} [Field K] {w : K}
    (hw : IsPrimitiveRoot w 256) (d u : ℕ) (a : Fin 3 → ℕ) :
    profile (w ^ u) d a = profile w ((d * u) % 256) (fun r => (a r * u) % 256) := by
  unfold profile
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm u (a r), mul_comm u d,
    pow_mod_256 hw.pow_eq_one (a r * u), pow_mod_256 hw.pow_eq_one (d * u)]

/-- Exact invariance of `ExchangedHitsCharge.pairCharge` under the Galois map `x ↦ x ^ u`
for odd `u` on `μ_256`. -/
theorem pairCharge_pow_odd_256 {K : Type*} [Field K] {u : ℕ} (hu : u % 2 = 1)
    {D : Finset K} {v : K}
    (hD : ∀ x ∈ D, x ^ 256 = 1) (hv : v ^ 256 = 1) :
    open scoped Classical in
    pairCharge (D.image (· ^ u)) (1 : K) (v ^ u) =
      pairCharge D (1 : K) v := by
  classical
  have hcop : Nat.Coprime u 256 := by
    have h2 : Nat.Coprime u 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    exact show Nat.Coprime u (2 ^ 8) from h2.pow_right 8
  set u' : ℕ := (Nat.gcdA u 256 % (256 : ℤ)).toNat
  have hinv : (u * u') % 256 = 1 := by
    have hbez : (1 : ℤ) = u * Nat.gcdA u 256 + 256 * Nat.gcdB u 256 := by
      have := Nat.gcd_eq_gcd_ab u 256
      rw [hcop.gcd_eq_one] at this; exact this
    have hmod : ((u : ℤ) * (Nat.gcdA u 256 % 256)) % 256 = 1 := by
      have h1 : (u : ℤ) * Nat.gcdA u 256 % 256 = 1 := by omega
      calc (u : ℤ) * (Nat.gcdA u 256 % 256) % 256
          = ((u : ℤ) * Nat.gcdA u 256) % 256 := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        _ = 1 := h1
    have hnn : 0 ≤ Nat.gcdA u 256 % (256 : ℤ) := Int.emod_nonneg _ (by decide)
    have hu'c : (u' : ℤ) = Nat.gcdA u 256 % 256 := Int.toNat_of_nonneg hnn
    have hz : ((u * u' : ℕ) : ℤ) % 256 = 1 := by rw [Nat.cast_mul, hu'c, hmod]
    exact_mod_cast hz
  have hpow_inv : ∀ x : K, x ^ 256 = 1 → (x ^ u) ^ u' = x := by
    intro x hx
    rw [← pow_mul]
    have := Nat.div_add_mod (u * u') 256
    rw [← this, hinv, pow_add, pow_mul, hx, one_pow, one_mul, pow_one]
  have hinj : ∀ x y : K, x ^ 256 = 1 → y ^ 256 = 1 → x ^ u = y ^ u → x = y := by
    intro x y hx hy hxy
    rw [← hpow_inv x hx, ← hpow_inv y hy, hxy]
  have hneg_pow : ∀ x : K, (-x) ^ u = -(x ^ u) := fun x =>
    Odd.neg_pow ⟨u / 2, by omega⟩ x
  have hneg_mem : ∀ x : K, x ^ 256 = 1 → (-(x ^ u) ∈ D.image (· ^ u) ↔ -x ∈ D) := by
    intro x hx
    constructor
    · intro hm
      obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp hm
      have hy256 : y ^ 256 = 1 := hD y hy
      have hnx256 : (-x) ^ 256 = 1 := by rw [Even.neg_pow (by decide : Even 256), hx]
      have : y = -x := hinj y (-x) hy256 hnx256 (by rw [hyu, hneg_pow])
      rwa [← this]
    · intro hm
      exact Finset.mem_image.mpr ⟨-x, hm, hneg_pow x⟩
  have hanti_eq : (v ^ u = -(1 : K)) ↔ (v = -1) := by
    constructor
    · intro h
      exact hinj v (-1) hv (by rw [Even.neg_pow (by decide : Even 256), one_pow])
        (by rw [h, hneg_pow, one_pow])
    · intro h; rw [h, hneg_pow, one_pow]
  have hrefl_eq : isReflected (D.image (· ^ u)) 1 (v ^ u) ↔ isReflected D 1 v := by
    constructor
    · rintro ⟨a', ha', b', hb', hab', hp'⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      refine ⟨a, ha, b, hb, fun h => hab' (by rw [h]), ?_⟩
      have hab256 : (a * b) ^ 256 = 1 := by rw [mul_pow, hD a ha, hD b hb, one_mul]
      exact hinj (a * b) (1 * v) hab256 (by simpa using hv)
        (by rw [mul_pow, one_mul]; exact by simpa [one_mul] using hp')
    · rintro ⟨a, ha, b, hb, hab, hp⟩
      refine ⟨a ^ u, Finset.mem_image_of_mem _ ha, b ^ u, Finset.mem_image_of_mem _ hb,
        fun h => hab (hinj a b (hD a ha) (hD b hb) h), ?_⟩
      rw [← mul_pow, hp, one_mul, one_mul]
  have hhasAnti_eq : hasAntipodal (D.image (· ^ u)) ↔ hasAntipodal D := by
    constructor
    · rintro ⟨a', ha', hna'⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      exact ⟨a, ha, (hneg_mem a (hD a ha)).mp hna'⟩
    · rintro ⟨a, ha, hna⟩
      exact ⟨a ^ u, Finset.mem_image_of_mem _ ha, (hneg_mem a (hD a ha)).mpr hna⟩
  have hneg_uv_eq : (-(1 : K) ∈ D.image (· ^ u) ∧ -(v ^ u) ∈ D.image (· ^ u)) ↔
      (-(1 : K) ∈ D ∧ -v ∈ D) := by
    have h1 := hneg_mem 1 (one_pow 256)
    rw [one_pow] at h1
    rw [h1, hneg_mem v hv]
  have hrat_eq : hasRatioOrNegProd (D.image (· ^ u)) 1 (v ^ u) ↔ hasRatioOrNegProd D 1 v := by
    constructor
    · rintro ⟨a', ha', b', hb', hab', hdisj⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      refine ⟨a, ha, b, hb, fun h => hab' (by rw [h]), ?_⟩
      rcases hdisj with h1 | h2 | h3
      · left
        have hav : (a * v) ^ 256 = 1 := by rw [mul_pow, hD a ha, hv, one_mul]
        exact hinj (a * v) (b * 1) hav (by simpa using hD b hb)
          (by rw [mul_pow, mul_pow, one_pow]; exact h1)
      · right; left
        have hbv : (b * v) ^ 256 = 1 := by rw [mul_pow, hD b hb, hv, one_mul]
        exact hinj (a * 1) (b * v) (by simpa using hD a ha) hbv
          (by rw [mul_pow, mul_pow, one_pow]; exact h2)
      · right; right
        have hab256 : (a * b) ^ 256 = 1 := by rw [mul_pow, hD a ha, hD b hb, one_mul]
        have hnv256 : (-(1 * v)) ^ 256 = 1 := by
          rw [Even.neg_pow (by decide : Even 256), one_mul, hv]
        exact hinj (a * b) (-(1 * v)) hab256 hnv256
          (by rw [mul_pow, hneg_pow, one_mul]; exact by simpa [one_mul] using h3)
    · rintro ⟨a, ha, b, hb, hab, hdisj⟩
      refine ⟨a ^ u, Finset.mem_image_of_mem _ ha, b ^ u, Finset.mem_image_of_mem _ hb,
        fun h => hab (hinj a b (hD a ha) (hD b hb) h), ?_⟩
      rcases hdisj with h1 | h2 | h3
      · left; rw [← mul_pow, h1, mul_pow, one_pow]
      · right; left; rw [mul_one] at h2; rw [mul_one, h2, mul_pow]
      · right; right
        rw [one_mul] at h3
        rw [← mul_pow, h3, hneg_pow, one_mul]
  unfold pairCharge
  simp only [hanti_eq, hrefl_eq, hhasAnti_eq, hneg_uv_eq, hrat_eq]

/-- Helper: `-(r ^ x) = r ^ ((x + 128) % 256)` for any primitive 256th root `r`. -/
private lemma neg_pow_eq_add_128 {R : Type*} [Field R] {r : R}
    (hr : IsPrimitiveRoot r 256) (x : ℕ) : -(r ^ x) = r ^ ((x + 128) % 256) := by
  have h128 : r ^ 128 = -1 := by
    have hsq : r ^ 128 * r ^ 128 = 1 := by
      rw [← pow_add, show 128 + 128 = 256 by decide, hr.pow_eq_one]
    have hne1 : r ^ 128 ≠ 1 := hr.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have hfac : (r ^ 128 - 1) * (r ^ 128 + 1) = 0 := by linear_combination hsq
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1))
  rw [← pow_mod_256 hr.pow_eq_one (x + 128), pow_add, h128]; ring

/-- Index-level form of `pairCharge` on exponent sets `S ⊆ {1..255} \ {d}`, independent of the
ambient field or primitive 256th root (and of the `DecidableEq` instance on `R`). -/
private lemma pairCharge_eq_idx {R : Type*} [Field R] [DecidableEq R]
    {r : R} (hr : IsPrimitiveRoot r 256)
    {S : Finset ℕ} {d : ℕ} (hd2 : d < 256) (hS_sub : S ⊆ (Finset.Ico 1 256).erase d) :
    pairCharge (S.image (fun i => r ^ i)) (1 : R) (r ^ d) =
      if d = 128 then 0
      else if (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (x + y) % 256 = d % 256) then
        if (∃ x ∈ S, (x + 128) % 256 ∈ S) ∨ (128 ∈ S ∧ (d + 128) % 256 ∈ S) then 1 else 0
      else if (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
          ((x + d) % 256 = y % 256 ∨ (x + 0) % 256 = (y + d) % 256 ∨
            (x + y) % 256 = (d + 128) % 256)) then 2 else 1 := by
  classical
  have hmem_neg : ∀ x : ℕ, (-(r ^ x) ∈ S.image (fun i => r ^ i) ↔ (x + 128) % 256 ∈ S) := by
    intro x
    rw [neg_pow_eq_add_128 hr x]
    constructor
    · intro hm
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
      have hy_lt : y < 256 := (Finset.mem_Ico.mp (Finset.mem_erase.mp (hS_sub hy)).2).2
      rwa [← hr.pow_inj hy_lt (Nat.mod_lt _ (by decide)) hyx]
    · intro hm; exact Finset.mem_image_of_mem _ hm
  have hmem_neg1 : -(1 : R) ∈ S.image (fun i => r ^ i) ↔ 128 ∈ S := by
    simpa using hmem_neg 0
  have hanti : r ^ d = -(1 : R) ↔ d = 128 := by
    have h := neg_pow_eq_add_128 hr 0
    simp only [pow_zero, zero_add, Nat.mod_eq_of_lt (by decide : 128 < 256)] at h
    rw [h]; exact ⟨fun he => hr.pow_inj hd2 (by decide) he, fun he => by rw [he]⟩
  have hmul_eq : ∀ x y c : ℕ, (r ^ x * r ^ y = r ^ c ↔ (x + y) % 256 = c % 256) := by
    intro x y c
    rw [← pow_add, pow_mod_256 hr.pow_eq_one (x + y), pow_mod_256 hr.pow_eq_one c]
    exact ⟨fun he => hr.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) he,
      fun he => by rw [he]⟩
  have hrefl : isReflected (S.image (fun i => r ^ i)) 1 (r ^ d) ↔
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (x + y) % 256 = d % 256 := by
    constructor
    · rintro ⟨a', ha', b', hb', hab', hp'⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb'
      rw [one_mul] at hp'
      exact ⟨x, hx, y, hy, fun h => hab' (by rw [h]), (hmul_eq x y d).mp hp'⟩
    · rintro ⟨x, hx, y, hy, hxy, hsum⟩
      have hx_lt : x < 256 := (Finset.mem_Ico.mp (Finset.mem_erase.mp (hS_sub hx)).2).2
      have hy_lt : y < 256 := (Finset.mem_Ico.mp (Finset.mem_erase.mp (hS_sub hy)).2).2
      exact ⟨r ^ x, Finset.mem_image_of_mem _ hx, r ^ y, Finset.mem_image_of_mem _ hy,
        fun h => hxy (hr.pow_inj hx_lt hy_lt h),
        by rw [one_mul]; exact (hmul_eq x y d).mpr hsum⟩
  have hha : hasAntipodal (S.image (fun i => r ^ i)) ↔ ∃ x ∈ S, (x + 128) % 256 ∈ S := by
    constructor
    · rintro ⟨a', ha', hna'⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
      exact ⟨x, hx, (hmem_neg x).mp hna'⟩
    · rintro ⟨x, hx, hnx⟩
      exact ⟨r ^ x, Finset.mem_image_of_mem _ hx, (hmem_neg x).mpr hnx⟩
  have hrat : hasRatioOrNegProd (S.image (fun i => r ^ i)) 1 (r ^ d) ↔
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
        ((x + d) % 256 = y % 256 ∨ (x + 0) % 256 = (y + d) % 256 ∨
          (x + y) % 256 = (d + 128) % 256) := by
    constructor
    · rintro ⟨a', ha', b', hb', hab', hdisj⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb'
      refine ⟨x, hx, y, hy, fun h => hab' (by rw [h]), ?_⟩
      rcases hdisj with h1 | h2 | h3
      · left; rw [mul_one] at h1; exact (hmul_eq x d y).mp h1
      · right; left; rw [mul_one] at h2
        have : r ^ x * r ^ 0 = r ^ y * r ^ d := by simpa using h2
        rw [← pow_add r y d] at this
        exact (hmul_eq x 0 (y + d)).mp (by simpa [pow_add] using this)
      · right; right; rw [one_mul, neg_pow_eq_add_128 hr d] at h3
        simpa [Nat.mod_mod] using (hmul_eq x y ((d + 128) % 256)).mp h3
    · rintro ⟨x, hx, y, hy, hxy, hdisj⟩
      have hx_lt : x < 256 := (Finset.mem_Ico.mp (Finset.mem_erase.mp (hS_sub hx)).2).2
      have hy_lt : y < 256 := (Finset.mem_Ico.mp (Finset.mem_erase.mp (hS_sub hy)).2).2
      refine ⟨r ^ x, Finset.mem_image_of_mem _ hx, r ^ y, Finset.mem_image_of_mem _ hy,
        fun h => hxy (hr.pow_inj hx_lt hy_lt h), ?_⟩
      rcases hdisj with h1 | h2 | h3
      · left; rw [mul_one]; exact (hmul_eq x d y).mpr h1
      · right; left; rw [mul_one]
        have := (hmul_eq x 0 (y + d)).mpr h2
        rwa [pow_zero, mul_one, pow_add] at this
      · right; right; rw [one_mul, neg_pow_eq_add_128 hr d]
        exact (hmul_eq x y ((d + 128) % 256)).mpr (by simpa [Nat.mod_mod] using h3)
  have himg : @Finset.image ℕ R _ (fun i => r ^ i) S = S.image (fun i => r ^ i) := by
    convert rfl
  rw [himg]
  unfold pairCharge
  simp only [hanti, hrefl, hha, hmem_neg1, hmem_neg d, hrat]

/-- Helper: `pairCharge` on exponent sets `S ⊆ {1..255} \ {d}` depends only on `S, d`,
not on the ambient field or primitive 256th root. -/
private lemma pairCharge_root_eq {R1 R2 : Type*} [Field R1] [Field R2]
    [DecidableEq R1] [DecidableEq R2]
    {r1 : R1} {r2 : R2} (hr1 : IsPrimitiveRoot r1 256) (hr2 : IsPrimitiveRoot r2 256)
    {S : Finset ℕ} {d : ℕ} (hd2 : d < 256) (hS_sub : S ⊆ (Finset.Ico 1 256).erase d) :
    pairCharge (S.image (fun i => r1 ^ i)) (1 : R1) (r1 ^ d) =
    pairCharge (S.image (fun i => r2 ^ i)) (1 : R2) (r2 ^ d) :=
  (pairCharge_eq_idx hr1 hd2 hS_sub).trans (pairCharge_eq_idx hr2 hd2 hS_sub).symm

/-- For every prime `p > 2 ^ 448` (`256 ∣ p - 1`) and any field `K` (`[NeZero (256 : K)]`)
with a primitive 256th root `w : K`, verifying a charge bound `B` on the `7` nonantipodal
Galois-orbit representatives `d_rep = 2 ^ j` (`j < 7`) at `w` implies the same bound `B`
on ALL `254` nonantipodal displacements `d ∈ {1, …, 255} \ {128}` at `z : ZMod p`. -/
theorem pairCharge_cap_of_seven_orbits_256
    {p : ℕ} [Fact p.Prime] [NeZero (256 : ZMod p)]
    {K : Type*} [Field K] [NeZero (256 : K)]
    (hp : 2 ^ 448 < p)
    {z : ZMod p} {w : K} (hz : IsPrimitiveRoot z 256) (hw : IsPrimitiveRoot w 256)
    (B : ℕ)
    (horbit : ∀ j : ℕ, j < 7 →
      ∀ (τ : K) (T : Finset (Finset ℕ)),
        (∀ S ∈ T, S ⊆ (Finset.Ico 1 256).erase (2 ^ j) ∧ S.card = 3 ∧
          ∃ a : Fin 3 → ℕ, Finset.univ.image a = S ∧ profile w (2 ^ j) a = τ) →
        open scoped Classical in
        (∑ S ∈ T, pairCharge (S.image (fun i => w ^ i)) (1 : K) (w ^ (2 ^ j))) ≤ B)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < 256) (hd_ne : d ≠ 128)
    (τ : ZMod p) (T : Finset (Finset ℕ))
    (hT : ∀ S ∈ T, S ⊆ (Finset.Ico 1 256).erase d ∧ S.card = 3 ∧
      ∃ a : Fin 3 → ℕ, Finset.univ.image a = S ∧ profile z d a = τ) :
    open scoped Classical in
    (∑ S ∈ T, pairCharge (S.image (fun i => z ^ i)) (1 : ZMod p) (z ^ d)) ≤ B := by
  classical
  by_cases hTe : T = ∅
  · subst hTe; simp
  obtain ⟨S0, hS0⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
  obtain ⟨hS0_sub, _, a0, ha0_img, ha0_prof⟩ := hT S0 hS0
  obtain ⟨j, u, hj7, h128, hu_odd, hdu⟩ := exists_odd_galois_orbit_256 hd1 hd2
  have hj_lt : j < 7 := by
    have : j ≠ 7 := fun h => hd_ne (h128.mp h); omega
  have hwu : IsPrimitiveRoot (w ^ u) 256 := isPrimitiveRoot_pow_odd_256 hw hu_odd
  -- Map each S ∈ T to S.image (fun i => (i * u) % 256).
  let φ : Finset ℕ → Finset ℕ := fun S => S.image (fun i => (i * u) % 256)
  have hm_inj : Set.InjOn (fun i : ℕ => (i * u) % 256) (Finset.Ico 1 256 : Set ℕ) := by
    intro i hi k hk hik
    simp only [Finset.mem_coe, Finset.mem_Ico] at hi hk
    have hpow : (w ^ u) ^ i = (w ^ u) ^ k := by
      dsimp only at hik
      rw [← pow_mul, ← pow_mul, mul_comm u i, mul_comm u k,
        pow_mod_256 hw.pow_eq_one (i * u), pow_mod_256 hw.pow_eq_one (k * u), hik]
    exact hwu.pow_inj (by omega) (by omega) hpow
  have hφ_inj : Set.InjOn φ (T : Set (Finset ℕ)) := by
    intro S1 h1 S2 h2 heq
    have hsub1 : S1 ⊆ Finset.Ico 1 256 := (hT S1 h1).1.trans (Finset.erase_subset _ _)
    have hsub2 : S2 ⊆ Finset.Ico 1 256 := (hT S2 h2).1.trans (Finset.erase_subset _ _)
    ext x; constructor
    · intro hx
      have hm : (x * u) % 256 ∈ φ S2 := heq ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
      rwa [← hm_inj (hsub2 hy) (hsub1 hx) hyx]
    · intro hx
      have hm : (x * u) % 256 ∈ φ S1 := heq.symm ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
      rwa [← hm_inj (hsub1 hy) (hsub2 hx) hyx]
  -- Helper: exponents in S ∈ T are distinct from d mod 256.
  have hne_d : ∀ {S : Finset ℕ}, S ∈ T → ∀ x ∈ S, z ^ x ≠ z ^ d ∧ (w ^ u) ^ x ≠ (w ^ u) ^ d := by
    intro S hS x hx
    have hmem := (hT S hS).1 hx
    have hxd : x ≠ d := (Finset.mem_erase.mp hmem).1
    have hx_lt : x < 256 := (Finset.mem_Ico.mp (Finset.mem_erase.mp hmem).2).2
    exact ⟨fun h => hxd (hz.pow_inj hx_lt hd2 h), fun h => hxd (hwu.pow_inj hx_lt hd2 h)⟩
  set τ' : K := profile w (2 ^ j) (fun r => (a0 r * u) % 256)
  have hT'_ok : ∀ S' ∈ T.image φ,
      S' ⊆ (Finset.Ico 1 256).erase (2 ^ j) ∧ S'.card = 3 ∧
        ∃ a : Fin 3 → ℕ, Finset.univ.image a = S' ∧ profile w (2 ^ j) a = τ' := by
    intro S' hS'
    obtain ⟨S, hST, rfl⟩ := Finset.mem_image.mp hS'
    obtain ⟨hS_sub, hS_card, a, ha_img, ha_prof⟩ := hT S hST
    have hS_Ico : S ⊆ Finset.Ico 1 256 := hS_sub.trans (Finset.erase_subset _ _)
    have ha_mem : ∀ r, a r ∈ S := fun r => ha_img ▸ Finset.mem_image_of_mem a (Finset.mem_univ r)
    have ha0_mem : ∀ r, a0 r ∈ S0 := fun r =>
      ha0_img ▸ Finset.mem_image_of_mem a0 (Finset.mem_univ r)
    refine ⟨?_, ?_, fun r => (a r * u) % 256, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hx_e := Finset.mem_erase.mp (hS_sub hx)
      have hx_i := Finset.mem_Ico.mp hx_e.2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by decide)⟩⟩
      · intro heq
        have hpow : (w ^ u) ^ x = (w ^ u) ^ d := by
          rw [← pow_mul, ← pow_mul, mul_comm u x, mul_comm u d,
            pow_mod_256 hw.pow_eq_one (x * u), pow_mod_256 hw.pow_eq_one (d * u), heq, hdu]
        exact (hne_d hST x hx).2 hpow
      · by_contra h0
        have hm0 : (x * u) % 256 = 0 := by omega
        have hpow : (w ^ u) ^ x = (w ^ u) ^ 0 := by
          rw [pow_zero, ← pow_mul, mul_comm u x, pow_mod_256 hw.pow_eq_one (x * u), hm0, pow_zero]
        have hx0 : x = 0 := hwu.pow_inj hx_i.2 (by decide) hpow
        omega
    · rw [show φ S = S.image (fun i => (i * u) % 256) from rfl,
        Finset.card_image_of_injOn (hm_inj.mono hS_Ico), hS_card]
    · ext y; simp only [φ, ← ha_img, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨a r, ⟨r, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r, rfl⟩
    · have htr := transfer256 hp hz hwu d a a0
        (fun r => (hne_d hST (a r) (ha_mem r)).1)
        (fun r => (hne_d hS0 (a0 r) (ha0_mem r)).1)
        (fun r => (hne_d hST (a r) (ha_mem r)).2)
        (fun r => (hne_d hS0 (a0 r) (ha0_mem r)).2)
        (ha_prof.trans ha0_prof.symm)
      rw [profile_pow_odd_256 hw d u a, profile_pow_odd_256 hw d u a0, hdu] at htr
      exact htr
  -- Pairwise charge equality via Galois map x ↦ x^u (between z^i and w^((i*u)%256))!
  have hcharge_eq : ∀ S ∈ T,
      pairCharge (S.image (fun i => z ^ i)) (1 : ZMod p) (z ^ d) =
      pairCharge ((φ S).image (fun i => w ^ i)) (1 : K) (w ^ (2 ^ j)) := by
    intro S hST
    have hS_sub : S ⊆ (Finset.Ico 1 256).erase d := (hT S hST).1
    have hstep1 : pairCharge (S.image (fun i => z ^ i)) (1 : ZMod p) (z ^ d) =
        pairCharge (S.image (fun i => w ^ i)) (1 : K) (w ^ d) := by
      convert pairCharge_root_eq hz hw hd2 hS_sub
    have hstep2 : pairCharge (S.image (fun i => w ^ i)) (1 : K) (w ^ d) =
        pairCharge ((φ S).image (fun i => w ^ i)) (1 : K) (w ^ (2 ^ j)) := by
      have himg : (φ S).image (fun i => w ^ i) =
          (S.image (fun i => w ^ i)).image (· ^ u) := by
        ext x; simp only [φ, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨w ^ i, ⟨i, hi, rfl⟩, by rw [← pow_mul, pow_mod_256 hw.pow_eq_one (i * u)]⟩
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨(i * u) % 256, ⟨i, hi, rfl⟩, by rw [← pow_mul, pow_mod_256 hw.pow_eq_one (i * u)]⟩
      have hvd : (w ^ d) ^ u = w ^ (2 ^ j) := by
        rw [← pow_mul, pow_mod_256 hw.pow_eq_one (d * u), hdu]
      rw [himg, ← hvd]
      exact (pairCharge_pow_odd_256 hu_odd
        (fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          rw [← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow])
        (by rw [← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow])).symm
    exact hstep1.trans hstep2
  calc ∑ S ∈ T, pairCharge (S.image (fun i => z ^ i)) (1 : ZMod p) (z ^ d)
      = ∑ S ∈ T, pairCharge ((φ S).image (fun i => w ^ i)) (1 : K) (w ^ (2 ^ j)) :=
        Finset.sum_congr rfl hcharge_eq
    _ = ∑ S' ∈ T.image φ, pairCharge (S'.image (fun i => w ^ i)) (1 : K) (w ^ (2 ^ j)) := by
        rw [Finset.sum_image hφ_inj]
    _ ≤ B := horbit j hj_lt τ' (T.image φ) hT'_ok

/-- Antipodal (`d = 128`) triple-count transfer: for every prime `p > 2 ^ 448` (`256 ∣ p - 1`)
and any field `K` (`[NeZero (256 : K)]`) with a primitive 256th root `w : K`, bounding the
cardinality of every triple product class at `(w, 128)` by `B` gives the same bound `B`
at `(z, 128)` in `ZMod p`. -/
theorem antipodal_cap_of_orbit7_256
    {p : ℕ} [Fact p.Prime] [NeZero (256 : ZMod p)]
    {K : Type*} [Field K] [NeZero (256 : K)]
    (hp : 2 ^ 448 < p)
    {z : ZMod p} {w : K} (hz : IsPrimitiveRoot z 256) (hw : IsPrimitiveRoot w 256)
    (B : ℕ)
    (horbit : ∀ (τ : K) (T : Finset (Finset ℕ)),
      (∀ S ∈ T, S ⊆ (Finset.Ico 1 256).erase 128 ∧ S.card = 3 ∧
        ∃ a : Fin 3 → ℕ, Finset.univ.image a = S ∧ profile w 128 a = τ) →
      T.card ≤ B)
    (τ : ZMod p) (T : Finset (Finset ℕ))
    (hT : ∀ S ∈ T, S ⊆ (Finset.Ico 1 256).erase 128 ∧ S.card = 3 ∧
      ∃ a : Fin 3 → ℕ, Finset.univ.image a = S ∧ profile z 128 a = τ) :
    T.card ≤ B := by
  by_cases hTe : T = ∅
  · subst hTe; simp
  obtain ⟨S0, hS0⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
  obtain ⟨_, _, a0, ha0_img, ha0_prof⟩ := hT S0 hS0
  have hne : ∀ {S : Finset ℕ}, S ∈ T → ∀ x ∈ S, z ^ x ≠ z ^ 128 ∧ w ^ x ≠ w ^ 128 := by
    intro S hS x hx
    have hmem := (hT S hS).1 hx
    have hxd : x ≠ 128 := (Finset.mem_erase.mp hmem).1
    have hx_lt : x < 256 := (Finset.mem_Ico.mp (Finset.mem_erase.mp hmem).2).2
    exact ⟨fun h => hxd (hz.pow_inj hx_lt (by decide) h),
      fun h => hxd (hw.pow_inj hx_lt (by decide) h)⟩
  refine horbit (profile w 128 a0) T fun S hST => ?_
  obtain ⟨hS_sub, hS_card, a, ha_img, ha_prof⟩ := hT S hST
  have ha_mem : ∀ r, a r ∈ S := fun r => ha_img ▸ Finset.mem_image_of_mem a (Finset.mem_univ r)
  have ha0_mem : ∀ r, a0 r ∈ S0 := fun r =>
    ha0_img ▸ Finset.mem_image_of_mem a0 (Finset.mem_univ r)
  exact ⟨hS_sub, hS_card, a, ha_img,
    transfer256 hp hz hw 128 a a0
      (fun r => (hne hST (a r) (ha_mem r)).1)
      (fun r => (hne hS0 (a0 r) (ha0_mem r)).1)
      (fun r => (hne hST (a r) (ha_mem r)).2)
      (fun r => (hne hS0 (a0 r) (ha0_mem r)).2)
      (ha_prof.trans ha0_prof.symm)⟩

end GaloisOrbits

end ProximityGap.Phi256GaloisOrbits

