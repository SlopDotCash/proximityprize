/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SmoothTwoHeadProduction
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-! # The exact two-head MCA threshold window at every large dyadic length

`SmoothTwoHeadProduction.curve` proves at the single length `n = 2^30` that the first
failing MCA error count at tolerance `2^-128` is `min(B, max(a, ⌊B/2⌋))`, where
`B = ⌊|F| / 2^128⌋`, `a = (n - k)/2`, on every smooth domain over every finite field,
for every budget up to the interpolation cap. This file removes the length restriction.

The two analytic inputs of that proof are already length-generic:
`ApolarAllFieldPlateau.classification` (spike and plateau, `B ≤ 2a + 1`, every field and every
domain) and `DoubleQuadraticThreshold.classification` (two-head regime, every `n ≥ 65536`).
The only steps that used the numeric value `n = 2^30` are

* the field-size bound `|F| < 2^256`, and
* `SmoothCubicCharacteristic.characteristic`, a two-adic argument plus a 64-candidate
  certificate at `ν = 30` that forces the characteristic above the length.

Here the characteristic step is re-proved for every `ν ≥ 30` (`dyadic_characteristic`): if
`2^ν ∣ p^e - 1` and `2^(ν+129)/3 < p^e < 2^(ν+129)` then `p ≥ 2^ν - 1`. Odd degrees give
`p ≡ 1 (mod 2^ν)`; lifting the exponent bounds `p` below for even degrees; the field-size
window leaves only the degrees `e = 2` (`ν ∈ [128, 132]`) and `e = 4` (`ν ∈ [43, 46]`), whose
finitely many candidates `c·2^(ν-v) ± 1` are outside the window or composite
(`2^43 ± 1`, `2^129 ± 1`, `2^130 - 1`).

## Main results

* `uniform_window`: every injective domain of length `n ≥ 65536`, every finite field whose
  characteristic exceeds `n - k` (needed only for budgets `B ≥ 2a + 2`), every tolerance `1/Q`
  with `Q ≥ 2`, every budget with `⌊B/2⌋ + agreements n k ≤ n + 1`: `mcaDeltaStar = first/n`
  and the safe radii are exactly `δ < first/n`.
* `uniform_mass`: the exact worst-pair probabilities `(e+1)/|F|` below `a` and
  `min(|F|, 2(e+1))/|F|` from `a` through the cap.
* `prime_uniform_window`: the same over every prime field with no characteristic hypothesis.
* `smooth_uniform_window`, `smooth_uniform_rank_answer`: on every smooth domain of length
  `2^ν ≥ 2^30` over EVERY finite field at tolerance `2^-128`, with no characteristic hypothesis.
* `rate_uniform_window`, `smooth_rate_uniform_window`: rates `1/4, 1/8, 1/16`, every budget
  `0 ≤ B ≤ W(n,k) = 2(n - k - ⌊(n-1)/3⌋) + 1`. The endpoint is the linear form of
  `twoHeadLastCount_closed`: `12 J = 5n + 4 + 4r`, `24 J = 13n + 8 + 8r`, `48 J = 29n + 16 + 16r`
  with `r = (n - 1) mod 3` (`= ν mod 2` for `n = 2^ν`), `W = 2J + 1`.
* `production_endpoints`: at `n = 2^30` these are `894784855`, `1163220311`, `1297438039`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.UniformTwoHeadThreshold

open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger ProximityPrize
open scoped NNReal ENNReal

/-! ## Two-adic lifting and the characteristic of a dyadic field -/

/-- Lifting the exponent at `2`: for odd `x > 1` and even `m`, a power `2^ν` dividing `x^m - 1`
forces `2^w ∣ x - 1` or `2^w ∣ x + 1` whenever `v₂(m) + w ≤ ν`. -/
private theorem two_adic_even_lift {x m ν w : ℕ} (hx : 1 < x) (ho : ¬2 ∣ x) (hm : m ≠ 0)
    (hev : Even m) (hd : 2 ^ ν ∣ x ^ m - 1) (hw : multiplicity 2 m + w ≤ ν) :
    2 ^ w ∣ x - 1 ∨ 2 ^ w ∣ x + 1 := by
  have hn : x ^ m - 1 ≠ 0 := by
    have := Nat.one_lt_pow hm hx
    omega
  have hbig := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hn).mp hd
  have hLTE := Nat.multiplicity_pow_two_sub_one hx ho hm hev
  have hm1 : x - 1 ≠ 0 := by omega
  have hs1 : x + 1 ≠ 0 := by omega
  have hlow : multiplicity 2 (x - 1) ≤ 1 ∨ multiplicity 2 (x + 1) ≤ 1 := by
    by_contra! h
    have h1 := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hm1).mpr h.1
    have h2 := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hs1).mpr h.2
    change 4 ∣ x - 1 at h1
    change 4 ∣ x + 1 at h2
    omega
  rcases hlow with h | h
  · exact Or.inr ((Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hs1).mpr (by omega))
  · exact Or.inl ((Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hm1).mpr (by omega))

/-- For an odd exponent, `2^ν ∣ x^m - 1` already forces `2^ν ∣ x - 1`: the order of `x`
modulo `2^ν` divides both `m` and `φ(2^ν) = 2^(ν-1)`. -/
private theorem two_adic_odd_lift {x m ν : ℕ} (hx : 1 ≤ x) (ho : Odd x) (hm : Odd m)
    (hd : 2 ^ ν ∣ x ^ m - 1) : 2 ^ ν ∣ x - 1 := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simp
  have h1 : (x : ZMod (2 ^ ν)) ^ m = 1 := by
    have hmod : 1 ≡ x ^ m [MOD 2 ^ ν] :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr hd
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
    rw [Nat.cast_pow, Nat.cast_one] at h
    exact h
  have hcop : Nat.Coprime x (2 ^ ν) := Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ho)
  have h2 : (x : ZMod (2 ^ ν)) ^ Nat.totient (2 ^ ν) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
    rw [Nat.cast_pow, Nat.cast_one] at h
    exact h
  have h3 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
  have hg : m.gcd (Nat.totient (2 ^ ν)) = 1 := by
    rw [Nat.totient_prime_pow Nat.prime_two hν, show (2 : ℕ) - 1 = 1 from rfl, mul_one]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hm)
  rw [hg, pow_one] at h3
  have hmod : x ≡ 1 [MOD 2 ^ ν] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
    exact h3
  exact (Nat.modEq_iff_dvd' hx).mp hmod.symm

-- The concrete degree-two candidates compare powers `2^(ν+129)` with `ν ≤ 132`.
set_option exponentiation.threshold 512 in
/-- **The characteristic of a field with a large dyadic subgroup.** Let `p` be prime, `e ≥ 1`,
`ν ≥ 30`, and suppose `2^ν ∣ p^e - 1` (a multiplicative subgroup of order `2^ν` in a field of
order `p^e`) while `2^(ν+129) / 3 < p^e < 2^(ν+129)`. Then `p ≥ 2^ν - 1`.

This is the length-uniform replacement for `SmoothCubicCharacteristic.characteristic`, which
treats only `ν = 30`. The window is the one met by `|F|` in the two-head regime. -/
theorem dyadic_characteristic {p e ν : ℕ} (hp : p.Prime) (he : 0 < e) (hν : 30 ≤ ν)
    (hd : 2 ^ ν ∣ p ^ e - 1) (hu : p ^ e < 2 ^ (ν + 129))
    (hl : 2 ^ (ν + 129) < 3 * p ^ e) : 2 ^ ν - 1 ≤ p := by
  by_contra! hsmall
  have hp2 := hp.two_le
  have ho : ¬2 ∣ p := by
    intro h2
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    subst h
    have hpar := dvd_pow_self 2 he.ne'
    have hprev := dvd_trans (dvd_pow_self 2 (by omega : ν ≠ 0)) hd
    have hpos := Nat.pow_pos (by decide : 0 < 2) (n := e)
    omega
  have hp3 : 3 ≤ p := by omega
  have s1 : 2 ^ ν = 2 * 2 ^ (ν - 1) := by rw [← pow_succ']; congr 1; omega
  have s2 : 2 ^ (ν - 1) = 2 * 2 ^ (ν - 2) := by rw [← pow_succ']; congr 1; omega
  have s3 : 2 ^ (ν - 2) = 2 * 2 ^ (ν - 3) := by rw [← pow_succ']; congr 1; omega
  have s4 : 2 ^ (ν - 3) = 2 * 2 ^ (ν - 4) := by rw [← pow_succ']; congr 1; omega
  have s5 : 0 < 2 ^ (ν - 4) := Nat.pow_pos (by decide)
  by_cases hodd : Odd e
  · have h := two_adic_odd_lift (by omega) (Nat.odd_iff.mpr (by omega)) hodd hd
    have := Nat.le_of_dvd (by omega) h
    omega
  have hev : Even e := Nat.not_odd_iff_even.mp hodd
  have he2' : e % 2 = 0 := Nat.even_iff.mp hev
  by_cases h4 : e % 4 = 2
  · -- `v₂(e) = 1`: `2^(ν-1)` divides `p ∓ 1`.
    have hv : multiplicity 2 e ≤ 1 := by
      by_contra! hh
      have h := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) (by omega : e ≠ 0)).mpr hh
      change 4 ∣ e at h
      omega
    have hlift := two_adic_even_lift (w := ν - 1) (by omega : 1 < p) ho (by omega : e ≠ 0) hev
      hd (by omega)
    have hlo : 2 ^ (ν - 2) ≤ p := by
      rcases hlift with h | h
      · have := Nat.le_of_dvd (by omega) h
        omega
      · have := Nat.le_of_dvd (by omega) h
        omega
    by_cases he2 : e = 2
    · subst he2
      have hpv : p = 2 ^ (ν - 1) + 1 ∨ p = 2 ^ (ν - 1) - 1 := by
        rcases hlift with h | h
        · have := Nat.eq_of_dvd_of_lt_two_mul (by omega : p - 1 ≠ 0) h (by omega)
          omega
        · have := Nat.eq_of_dvd_of_lt_two_mul (by omega : p + 1 ≠ 0) h (by omega)
          omega
      have hup : p < 2 ^ ν := by omega
      have hνu : ν ≤ 132 := by
        by_contra! hh
        have : 2 ^ (ν + 129) ≤ p ^ 2 := calc
          2 ^ (ν + 129) ≤ 2 ^ ((ν - 2) * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = (2 ^ (ν - 2)) ^ 2 := pow_mul 2 (ν - 2) 2
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hlo 2
        omega
      have hνl : 128 ≤ ν := by
        by_contra! hh
        have h1 : p ^ 2 < (2 ^ ν) ^ 2 := Nat.pow_lt_pow_left hup (by norm_num)
        have h2 : 4 * (2 ^ ν) ^ 2 = 2 ^ (ν * 2 + 2) := by rw [pow_add, pow_mul]; ring
        have h3 : 2 ^ (ν * 2 + 2) ≤ 2 ^ (ν + 129) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases ν <;> rcases hpv with rfl | rfl <;>
        first
        | (norm_num at hl; done)
        | (norm_num at hu; done)
        | norm_num at hp
    · have he6 : 6 ≤ e := by omega
      have : 2 ^ (ν + 129) ≤ p ^ e := calc
        2 ^ (ν + 129) ≤ 2 ^ ((ν - 2) * 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ (ν - 2)) ^ 6 := pow_mul 2 (ν - 2) 6
        _ ≤ p ^ 6 := Nat.pow_le_pow_left hlo 6
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he6
      omega
  by_cases h8 : e % 8 = 4
  · -- `v₂(e) = 2`: `2^(ν-2)` divides `p ∓ 1`.
    have hv : multiplicity 2 e ≤ 2 := by
      by_contra! hh
      have h := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) (by omega : e ≠ 0)).mpr hh
      change 8 ∣ e at h
      omega
    have hlift := two_adic_even_lift (w := ν - 2) (by omega : 1 < p) ho (by omega : e ≠ 0) hev
      hd (by omega)
    have hlo : 2 ^ (ν - 3) ≤ p := by
      rcases hlift with h | h
      · have := Nat.le_of_dvd (by omega) h
        omega
      · have := Nat.le_of_dvd (by omega) h
        omega
    by_cases he4 : e = 4
    · subst he4
      have hup : p < 2 ^ ν := by omega
      have hνu : ν ≤ 46 := by
        by_contra! hh
        have : 2 ^ (ν + 129) ≤ p ^ 4 := calc
          2 ^ (ν + 129) ≤ 2 ^ ((ν - 3) * 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = (2 ^ (ν - 3)) ^ 4 := pow_mul 2 (ν - 3) 4
          _ ≤ p ^ 4 := Nat.pow_le_pow_left hlo 4
        omega
      have hνl : 43 ≤ ν := by
        by_contra! hh
        have h1 : p ^ 4 < (2 ^ ν) ^ 4 := Nat.pow_lt_pow_left hup (by norm_num)
        have h2 : 4 * (2 ^ ν) ^ 4 = 2 ^ (ν * 4 + 2) := by rw [pow_add, pow_mul]; ring
        have h3 : 2 ^ (ν * 4 + 2) ≤ 2 ^ (ν + 129) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨c, hc3, hpv⟩ :
          ∃ c, c ≤ 3 ∧ (p = 2 ^ (ν - 2) * c + 1 ∨ p = 2 ^ (ν - 2) * c - 1) := by
        rcases hlift with ⟨c, hc⟩ | ⟨c, hc⟩
        · refine ⟨c, ?_, Or.inl (by omega)⟩
          by_contra! hc4
          have := Nat.mul_le_mul_left (2 ^ (ν - 2)) (by omega : 4 ≤ c)
          omega
        · refine ⟨c, ?_, Or.inr (by omega)⟩
          by_contra! hc4
          have := Nat.mul_le_mul_left (2 ^ (ν - 2)) (by omega : 4 ≤ c)
          omega
      interval_cases ν <;> interval_cases c <;> rcases hpv with rfl | rfl <;>
        first
        | (norm_num at hp3; done)
        | (norm_num at hl; done)
        | (norm_num at hu; done)
        | norm_num at hp
    · have he12 : 12 ≤ e := by omega
      have : 2 ^ (ν + 129) ≤ p ^ e := calc
        2 ^ (ν + 129) ≤ 2 ^ ((ν - 3) * 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ (ν - 3)) ^ 12 := pow_mul 2 (ν - 3) 12
        _ ≤ p ^ 12 := Nat.pow_le_pow_left hlo 12
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he12
      omega
  · -- `8 ∣ e`: apply the lift to `x = p^(e/8)` and the exponent `8`.
    obtain ⟨f, rfl⟩ : ∃ f, e = 8 * f := ⟨e / 8, by omega⟩
    have hf : 0 < f := by omega
    have hx1 : 1 < p ^ f := Nat.one_lt_pow hf.ne' (by omega)
    have hxo : ¬2 ∣ p ^ f := fun h => ho (Nat.prime_two.dvd_of_dvd_pow h)
    have hdx : 2 ^ ν ∣ (p ^ f) ^ 8 - 1 := by
      rw [← pow_mul, mul_comm f 8]
      exact hd
    have hv8 : multiplicity 2 8 ≤ 3 := by
      by_contra! hh
      exact (by decide : ¬2 ^ 4 ∣ 8)
        ((Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mpr hh)
    have hlift := two_adic_even_lift (w := ν - 3) hx1 hxo (by decide : (8 : ℕ) ≠ 0)
      ⟨4, rfl⟩ hdx (by omega)
    have hlo : 2 ^ (ν - 4) ≤ p ^ f := by
      rcases hlift with h | h
      · have := Nat.le_of_dvd (by omega) h
        omega
      · have := Nat.le_of_dvd (by omega) h
        omega
    have : 2 ^ (ν + 129) ≤ p ^ (8 * f) := calc
      2 ^ (ν + 129) ≤ 2 ^ ((ν - 4) * 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ (ν - 4)) ^ 8 := pow_mul 2 (ν - 4) 8
      _ ≤ (p ^ f) ^ 8 := Nat.pow_le_pow_left hlo 8
      _ = p ^ (8 * f) := by rw [← pow_mul, mul_comm f 8]
    omega

variable {F I : Type} [Field F] [DecidableEq F] [Fintype F] [Fintype I] [Nonempty I]

omit [Nonempty I] in
/-- On a smooth domain of length `2^ν ≥ 2^30` the field order in the two-head window forces
the characteristic up to `2^ν - 1`, over every finite field (prime or not). -/
theorem smooth_dyadic_characteristic (D : I ↪ F) [ReedSolomon.Smooth D] {ν : ℕ}
    (hn : Fintype.card I = 2 ^ ν) (hν : 30 ≤ ν)
    (hu : Fintype.card F < 2 ^ (ν + 129)) (hl : 2 ^ (ν + 129) < 3 * Fintype.card F) :
    2 ^ ν - 1 ≤ ringChar F := by
  classical
  obtain ⟨equiv, _⟩ := _root_.ProximityGap.SmoothDomainMcaEquivalence.coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let _ : Fintype H := Fintype.ofEquiv I equiv
  have hd : 2 ^ ν ∣ Fintype.card F - 1 := by
    rw [← hn, Fintype.card_congr equiv]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_units] using
      Subgroup.card_subgroup_dvd_card H
  obtain ⟨e, hp, hq⟩ := FiniteField.card F (ringChar F)
  rw [hq] at hd hu hl
  exact dyadic_characteristic hp e.pos hν hd hu hl

/-! ## The window on every injective domain -/

/-- The two-interpolant agreement count is at least `k + 2`. -/
theorem agreements_lower {n k : ℕ} (hn : 4 ≤ n) :
    k + 2 ≤ DoubleQuadraticThreshold.agreements n k := by
  unfold DoubleQuadraticThreshold.agreements DoubleQuadraticThreshold.margin
  split_ifs <;> omega

/-- **The uniform two-head window on every injective domain.** For every length `n ≥ 65536`,
dimension `k ≥ 2` with `k + 2a = n` and `3k < n`, tolerance `1/Q` with `Q ≥ 2`, budget
`B = ⌊|F|/Q⌋` with `⌊B/2⌋ + agreements n k ≤ n + 1`, and characteristic above `n - k` whenever
`B ≥ 2a + 2`, the operational MCA radius is `min(B, max(a, ⌊B/2⌋)) / n` at every positive
interleaving width, and the safe radii are exactly the smaller ones. -/
theorem uniform_window (D : I ↪ F) {n k a B Q : ℕ} (hn : Fintype.card I = n)
    (large : 65536 ≤ n) (hk : 2 ≤ k) (shape : k + 2 * a = n) (low : n < 3 * a)
    (hQ : 2 ≤ Q) (hB : Fintype.card F / Q = B)
    (cap : B / 2 + DoubleQuadraticThreshold.agreements n k ≤ n + 1)
    (hchar : 2 * a + 2 ≤ B → n - k < ringChar F) (m : ℕ) [NeZero m] :
    let C := ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin m))
    let r := ((SmoothTwoHeadProduction.first a B : ℕ) : ℝ≥0) / n
    mcaDeltaStar (F := F) C (1 / (Q : ℝ≥0∞)) = r ∧
      ∀ δ, epsMCA (F := F) C δ ≤ 1 / (Q : ℝ≥0∞) ↔ δ < r := by
  classical
  dsimp only
  by_cases small : B ≤ 2 * a + 1
  · have h := ApolarAllFieldPlateau.classification D hk (shape.trans hn.symm) (hn ▸ low)
        (Q := Q) (by omega) hB small m
    simpa only [SmoothTwoHeadProduction.first, max_eq_left (by omega : B / 2 ≤ a), hn] using h
  · have hp := hchar (by omega)
    have tmin := agreements_lower (n := n) (k := k) (by omega)
    have : NeZero n := ⟨by omega⟩
    let e := (Fintype.equivFinOfCardEq hn).symm
    let E := e.toEmbedding.trans D
    have h := DoubleQuadraticThreshold.classification (n := n) (k := k) (j := B / 2) E
      (Q := Q) hQ (by rw [hB]) hk (by omega) large (by omega) (by omega) (by omega) (by
        intro i hi hi' hz
        have dv := Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff F (ringChar F) i).mp hz)
        omega) m
    dsimp only at h
    rw [mcaDeltaStar_interleaved_eq] at h ⊢
    simp_rw [epsMCA_interleaved_eq] at h ⊢
    rw [MCAReindexThresholdEquiv.mcaDeltaStar_reindex_reedSolomon_eq e E D (fun _ => rfl)]
    simp_rw [MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq e E D (fun _ => rfl)]
    simpa only [SmoothTwoHeadProduction.first, max_eq_right (by omega : a ≤ B / 2),
      min_eq_right (by omega : B / 2 ≤ B)] using h

/-- **The uniform exact probability curve.** Under the hypotheses of `uniform_window`, at every
error count `e` with `e + agreements n k ≤ n` the worst-pair MCA probability is `(e+1)/|F|`
below `a` and `min(|F|, 2(e+1))/|F|` from `a` on (the characteristic hypothesis is used only
from `a` on). -/
theorem uniform_mass (D : I ↪ F) {n k a e : ℕ} (hn : Fintype.card I = n)
    (large : 65536 ≤ n) (hk : 2 ≤ k) (shape : k + 2 * a = n) (low : n < 3 * a)
    (enough : e + DoubleQuadraticThreshold.agreements n k ≤ n)
    (hchar : a ≤ e → n - k < ringChar F) (m : ℕ) [NeZero m] :
    epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin m)) ((e : ℝ≥0) / n) =
      ((if e < a then e + 1 else min (Fintype.card F) (2 * (e + 1)) : ℕ) : ℝ≥0∞) /
        Fintype.card F := by
  classical
  rw [epsMCA_interleaved_eq]
  by_cases below : e < a
  · rw [ite_eq_left below]
    have h := ApolarAllFieldPlateau.preunique_mass D hk (shape.trans hn.symm) (hn ▸ low) below
    rw [hn] at h
    exact h
  · rw [ite_eq_right below]
    have hp := hchar (by omega)
    have tmin := agreements_lower (n := n) (k := k) (by omega)
    have : NeZero n := ⟨by omega⟩
    let eqv := (Fintype.equivFinOfCardEq hn).symm
    let E := eqv.toEmbedding.trans D
    have h := DoubleQuadraticThreshold.exact_mass (e := e) E hk (by omega) large (by omega)
      (by omega) (by omega) (by
        intro i hi hi' hz
        have dv := Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff F (ringChar F) i).mp hz)
        omega)
    rw [MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv E D (fun _ => rfl)]
    exact h

/-- **Prime fields need no characteristic hypothesis**: on every injective domain over
`ZMod p`, the two-head budget itself forces `p > n - k`. -/
theorem prime_uniform_window {p : ℕ} [Fact p.Prime] (D : I ↪ ZMod p) {n k a B Q : ℕ}
    (hn : Fintype.card I = n) (large : 65536 ≤ n) (hk : 2 ≤ k) (shape : k + 2 * a = n)
    (low : n < 3 * a) (hQ : 2 ≤ Q) (hB : p / Q = B)
    (cap : B / 2 + DoubleQuadraticThreshold.agreements n k ≤ n + 1) (m : ℕ) [NeZero m] :
    let C := ((ReedSolomon.code D k : Set (I → ZMod p)) ^⋈ (Fin m))
    let r := ((SmoothTwoHeadProduction.first a B : ℕ) : ℝ≥0) / n
    mcaDeltaStar (F := ZMod p) C (1 / (Q : ℝ≥0∞)) = r ∧
      ∀ δ, epsMCA (F := ZMod p) C δ ≤ 1 / (Q : ℝ≥0∞) ↔ δ < r := by
  refine uniform_window D hn large hk shape low hQ (by rw [ZMod.card]; exact hB) cap ?_ m
  intro hB2
  rw [ZMod.ringChar_zmod_n]
  have hge := Nat.div_mul_le_self p Q
  rw [hB] at hge
  have hmul := Nat.mul_le_mul_left B hQ
  omega

/-! ## Smooth domains of every dyadic length `2^ν ≥ 2^30`, over every finite field -/

/-- **The uniform two-head window on smooth domains.** On every smooth domain of length
`n = 2^ν ≥ 2^30` over every finite field, at tolerance `2^-128` and every positive width, the
operational MCA radius is `min(B, max(a, ⌊B/2⌋)) / n` throughout the window. No
characteristic hypothesis is needed: `smooth_dyadic_characteristic` supplies it. At `ν = 30`
this is `SmoothTwoHeadProduction.curve`. -/
theorem smooth_uniform_window (D : I ↪ F) [ReedSolomon.Smooth D] {ν n k a B : ℕ}
    (hn : Fintype.card I = n) (hdy : n = 2 ^ ν) (hν : 30 ≤ ν)
    (hk : 2 ≤ k) (shape : k + 2 * a = n) (low : n < 3 * a)
    (hB : Fintype.card F / 2 ^ 128 = B)
    (cap : B / 2 + DoubleQuadraticThreshold.agreements n k ≤ n + 1) (m : ℕ) [NeZero m] :
    let C := ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin m))
    let r := ((SmoothTwoHeadProduction.first a B : ℕ) : ℝ≥0) / n
    mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) = r ∧
      ∀ δ, epsMCA (F := F) C δ ≤ 1 / (2 : ℝ≥0∞) ^ 128 ↔ δ < r := by
  have h30 : 2 ^ 30 ≤ 2 ^ ν := Nat.pow_le_pow_right (by norm_num) hν
  have large : 65536 ≤ n := by omega
  have tmin := agreements_lower (n := n) (k := k) (by omega)
  have h := uniform_window (Q := 2 ^ 128) D hn large hk shape low (by norm_num) hB cap
    (fun hB2 => by
      have hlt := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2 ^ 128)).mp
        (hB.trans_lt (Nat.lt_succ_self B))
      have hge := Nat.div_mul_le_self (Fintype.card F) (2 ^ 128)
      rw [hB] at hge
      have hpow : 2 ^ (ν + 129) = 2 ^ ν * 2 ^ 129 := pow_add 2 ν 129
      have hc := smooth_dyadic_characteristic D (hn.trans hdy) hν (by omega) (by omega)
      omega) m
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- The support-rank evaluator returns the same first failing count at every dyadic length
`2^ν ≥ 2^30`, over every finite field. -/
theorem smooth_uniform_rank_answer (D : I ↪ F) [ReedSolomon.Smooth D] {ν n k a B : ℕ}
    (hn : Fintype.card I = n) (hdy : n = 2 ^ ν) (hν : 30 ≤ ν)
    (hk : 2 ≤ k) (shape : k + 2 * a = n) (low : n < 3 * a)
    (hB : Fintype.card F / 2 ^ 128 = B)
    (cap : B / 2 + DoubleQuadraticThreshold.agreements n k ≤ n + 1) :
    (RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) k).map Fin.val =
      some (SmoothTwoHeadProduction.first a B) := by
  classical
  have hs := (smooth_uniform_window D hn hdy hν hk shape low hB cap 1).1
  rw [mcaDeltaStar_interleaved_eq] at hs
  have tmin := agreements_lower (n := n) (k := k) (by omega)
  have ins : SmoothTwoHeadProduction.first a B < Fintype.card I := by
    unfold SmoothTwoHeadProduction.first
    omega
  let ix : Fin (Fintype.card I + 1) := ⟨SmoothTwoHeadProduction.first a B, by omega⟩
  have hv : ix.val = SmoothTwoHeadProduction.first a B := rfl
  have h := SecondPrimeRankReview.rankAnswer_of_interior_supremum D (prizeThreshold : ℝ≥0) k ix
    ins (by rw [hv, hn]; simpa [prizeThreshold] using hs)
  exact congrArg (Option.map Fin.val) h

/-! ## The three prize rates with explicit endpoints -/

/-- `J(n,k) = n - k - ⌊(n-1)/3⌋`, the largest first failing count of the window at the three
rates (it equals `n + 1 - agreements n k` there). -/
def twoHeadLastCount (n k : ℕ) : ℕ := n - k - (n - 1) / 3

/-- `W(n,k) = 2 J(n,k) + 1`, the largest budget of the window. -/
def twoHeadLastBudget (n k : ℕ) : ℕ := 2 * twoHeadLastCount n k + 1

/-- At the three rates the interpolation margin is three. -/
theorem agreements_of_rate {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h : 11 * n ≤ 54 * k ∨ 128 ≤ k ∧ 186 * k ≤ 29 * n) :
    DoubleQuadraticThreshold.agreements n k = k + (n - 1) / 3 + 1 := by
  unfold DoubleQuadraticThreshold.agreements DoubleQuadraticThreshold.margin
  rw [ite_eq_left h]
  omega

/-- The endpoint as a linear form in `n`: with `r = (n - 1) mod 3`,
`12 J = 5n + 4 + 4r`, `24 J = 13n + 8 + 8r`, `48 J = 29n + 16 + 16r` at rates `1/4, 1/8, 1/16`. -/
theorem twoHeadLastCount_closed {n : ℕ} (h32 : 32 ∣ n) (hn : 1 ≤ n) :
    12 * twoHeadLastCount n (n / 4) = 5 * n + 4 + 4 * ((n - 1) % 3) ∧
    24 * twoHeadLastCount n (n / 8) = 13 * n + 8 + 8 * ((n - 1) % 3) ∧
    48 * twoHeadLastCount n (n / 16) = 29 * n + 16 + 16 * ((n - 1) % 3) := by
  unfold twoHeadLastCount
  omega

theorem two_pow_sub_one_mod_three (ν : ℕ) : (2 ^ ν - 1) % 3 = ν % 2 := by
  induction ν with
  | zero => rfl
  | succ j ih =>
    have hpos : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
    rw [pow_succ]
    generalize 2 ^ j = c at ih hpos ⊢
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · rw [hj] at ih
      rw [show (j + 1) % 2 = 1 by omega]
      omega
    · rw [hj] at ih
      rw [show (j + 1) % 2 = 0 by omega]
      omega

/-- At `n = 2^ν` the residue is the parity of `ν`. -/
theorem twoHeadLastCount_dyadic {ν : ℕ} (hν : 5 ≤ ν) :
    12 * twoHeadLastCount (2 ^ ν) (2 ^ ν / 4) = 5 * 2 ^ ν + 4 + 4 * (ν % 2) ∧
    24 * twoHeadLastCount (2 ^ ν) (2 ^ ν / 8) = 13 * 2 ^ ν + 8 + 8 * (ν % 2) ∧
    48 * twoHeadLastCount (2 ^ ν) (2 ^ ν / 16) = 29 * 2 ^ ν + 16 + 16 * (ν % 2) := by
  have h32 : 32 ∣ 2 ^ ν := by
    obtain ⟨j, rfl⟩ : ∃ j, ν = j + 5 := ⟨ν - 5, by omega⟩
    exact ⟨2 ^ j, by ring⟩
  have h := twoHeadLastCount_closed h32 Nat.one_le_two_pow
  rw [two_pow_sub_one_mod_three] at h
  exact h

/-- The literal endpoints at the production length `2^30`. -/
theorem production_endpoints :
    twoHeadLastBudget (2 ^ 30) (2 ^ 28) = 894784855 ∧
      twoHeadLastBudget (2 ^ 30) (2 ^ 27) = 1163220311 ∧
      twoHeadLastBudget (2 ^ 30) (2 ^ 26) = 1297438039 := by
  decide

/-- **Three rates, every injective domain.** For `32 ∣ n`, `n ≥ 2^16`, `k = n/4, n/8, n/16`,
characteristic above `n - k`, `Q ≥ 2` and every budget `0 ≤ B ≤ W(n,k)`, the operational MCA
radius at tolerance `1/Q` is `min(B, max((n-k)/2, ⌊B/2⌋)) / n`. -/
theorem rate_uniform_window (D : I ↪ F) {n k B Q : ℕ} (hn : Fintype.card I = n)
    (h32 : 32 ∣ n) (large : 65536 ≤ n) (rate : n = 4 * k ∨ n = 8 * k ∨ n = 16 * k)
    (hchar : n - k < ringChar F) (hQ : 2 ≤ Q) (hB : Fintype.card F / Q = B)
    (hBu : B ≤ twoHeadLastBudget n k) (m : ℕ) [NeZero m] :
    let C := ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin m))
    let r := ((SmoothTwoHeadProduction.first ((n - k) / 2) B : ℕ) : ℝ≥0) / n
    mcaDeltaStar (F := F) C (1 / (Q : ℝ≥0∞)) = r ∧
      ∀ δ, epsMCA (F := F) C δ ≤ 1 / (Q : ℝ≥0∞) ↔ δ < r := by
  have hag := agreements_of_rate (n := n) (k := k) (by omega) (by omega) (by omega)
  unfold twoHeadLastBudget twoHeadLastCount at hBu
  exact uniform_window (a := (n - k) / 2) D hn large (by omega) (by omega) (by omega) hQ hB
    (by omega) (fun _ => hchar) m

/-- **Three rates, every smooth dyadic domain, every finite field.** For `n = 2^ν ≥ 2^30`,
`k = n/4, n/8, n/16` and every budget `0 ≤ B = ⌊|F|/2^128⌋ ≤ W(n,k)`, the first failing MCA
count is `min(B, max((n-k)/2, ⌊B/2⌋))`. -/
theorem smooth_rate_uniform_window (D : I ↪ F) [ReedSolomon.Smooth D] {ν n k B : ℕ}
    (hn : Fintype.card I = n) (hdy : n = 2 ^ ν) (hν : 30 ≤ ν)
    (rate : n = 4 * k ∨ n = 8 * k ∨ n = 16 * k)
    (hB : Fintype.card F / 2 ^ 128 = B) (hBu : B ≤ twoHeadLastBudget n k) (m : ℕ) [NeZero m] :
    let C := ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin m))
    let r := ((SmoothTwoHeadProduction.first ((n - k) / 2) B : ℕ) : ℝ≥0) / n
    mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) = r ∧
      ∀ δ, epsMCA (F := F) C δ ≤ 1 / (2 : ℝ≥0∞) ^ 128 ↔ δ < r := by
  have h32 : 32 ∣ n := by
    obtain ⟨j, rfl⟩ : ∃ j, ν = j + 5 := ⟨ν - 5, by omega⟩
    exact ⟨2 ^ j, by rw [hdy]; ring⟩
  have h30 : 2 ^ 30 ≤ 2 ^ ν := Nat.pow_le_pow_right (by norm_num) hν
  have hag := agreements_of_rate (n := n) (k := k) (by omega) (by omega) (by omega)
  unfold twoHeadLastBudget twoHeadLastCount at hBu
  exact smooth_uniform_window (a := (n - k) / 2) D hn hdy hν (by omega) (by omega) (by omega)
    hB (by omega) m

/-! ## Smooth domains with only a length lower bound -/

/-- A length of the form `2^ν` that is at least `2^30` has `ν ≥ 30`. -/
private theorem dyadic_exponent {n ν : ℕ} (hdy : n = 2 ^ ν) (hlen : 2 ^ 30 ≤ n) : 30 ≤ ν := by
  by_contra! h
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) h
  omega

/-- **Every smooth domain of length at least `2^30`, every finite field.** Smoothness forces a
dyadic length, so the window of `smooth_uniform_window` holds with no further hypothesis on the
length, the field or its characteristic. -/
theorem smooth_uniform_window_of_length (D : I ↪ F) [ReedSolomon.Smooth D] {n k a B : ℕ}
    (hn : Fintype.card I = n) (hlen : 2 ^ 30 ≤ n)
    (hk : 2 ≤ k) (shape : k + 2 * a = n) (low : n < 3 * a)
    (hB : Fintype.card F / 2 ^ 128 = B)
    (cap : B / 2 + DoubleQuadraticThreshold.agreements n k ≤ n + 1) (m : ℕ) [NeZero m] :
    let C := ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin m))
    let r := ((SmoothTwoHeadProduction.first a B : ℕ) : ℝ≥0) / n
    mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) = r ∧
      ∀ δ, epsMCA (F := F) C δ ≤ 1 / (2 : ℝ≥0∞) ^ 128 ↔ δ < r := by
  obtain ⟨ν, hν⟩ := ReedSolomon.Smooth.h_card_pow2 (domain := D)
  have hdy : n = 2 ^ ν := hn.symm.trans hν
  exact smooth_uniform_window D hn hdy (dyadic_exponent hdy hlen) hk shape low hB cap m

/-- **Three rates on every smooth domain of length at least `2^30`, every finite field.**
For `k = n/4, n/8, n/16` and every budget `0 ≤ B = ⌊|F|/2^128⌋ ≤ W(n,k)`, the first failing
MCA count is `min(B, max((n-k)/2, ⌊B/2⌋))` at every positive interleaving width. -/
theorem smooth_rate_uniform_window_of_length (D : I ↪ F) [ReedSolomon.Smooth D] {n k B : ℕ}
    (hn : Fintype.card I = n) (hlen : 2 ^ 30 ≤ n)
    (rate : n = 4 * k ∨ n = 8 * k ∨ n = 16 * k)
    (hB : Fintype.card F / 2 ^ 128 = B) (hBu : B ≤ twoHeadLastBudget n k) (m : ℕ) [NeZero m] :
    let C := ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin m))
    let r := ((SmoothTwoHeadProduction.first ((n - k) / 2) B : ℕ) : ℝ≥0) / n
    mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) = r ∧
      ∀ δ, epsMCA (F := F) C δ ≤ 1 / (2 : ℝ≥0∞) ^ 128 ↔ δ < r := by
  obtain ⟨ν, hν⟩ := ReedSolomon.Smooth.h_card_pow2 (domain := D)
  have hdy : n = 2 ^ ν := hn.symm.trans hν
  exact smooth_rate_uniform_window D hn hdy (dyadic_exponent hdy hlen) rate hB hBu m

/-- The support-rank evaluator returns `min(B, max((n-k)/2, ⌊B/2⌋))` at the three rates on
every smooth domain of length at least `2^30`, over every finite field. -/
theorem smooth_rate_uniform_rank_answer (D : I ↪ F) [ReedSolomon.Smooth D] {n k B : ℕ}
    (hn : Fintype.card I = n) (hlen : 2 ^ 30 ≤ n)
    (rate : n = 4 * k ∨ n = 8 * k ∨ n = 16 * k)
    (hB : Fintype.card F / 2 ^ 128 = B) (hBu : B ≤ twoHeadLastBudget n k) :
    (RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) k).map Fin.val =
      some (SmoothTwoHeadProduction.first ((n - k) / 2) B) := by
  obtain ⟨ν, hν⟩ := ReedSolomon.Smooth.h_card_pow2 (domain := D)
  have hdy : n = 2 ^ ν := hn.symm.trans hν
  have h30 := dyadic_exponent hdy hlen
  have h32 : 32 ∣ n := by
    obtain ⟨j, rfl⟩ : ∃ j, ν = j + 5 := ⟨ν - 5, by omega⟩
    exact ⟨2 ^ j, by rw [hdy]; ring⟩
  have hag := agreements_of_rate (n := n) (k := k) (by omega) (by omega) (by omega)
  unfold twoHeadLastBudget twoHeadLastCount at hBu
  exact smooth_uniform_rank_answer (a := (n - k) / 2) D hn hdy h30 (by omega) (by omega)
    (by omega) hB (by omega)

#print axioms dyadic_characteristic
#print axioms smooth_dyadic_characteristic
#print axioms uniform_window
#print axioms uniform_mass
#print axioms prime_uniform_window
#print axioms smooth_uniform_window
#print axioms smooth_uniform_rank_answer
#print axioms twoHeadLastCount_closed
#print axioms twoHeadLastCount_dyadic
#print axioms production_endpoints
#print axioms rate_uniform_window
#print axioms smooth_rate_uniform_window
#print axioms smooth_uniform_window_of_length
#print axioms smooth_rate_uniform_window_of_length
#print axioms smooth_rate_uniform_rank_answer

end ArkLib.ProximityGap.Frontier.UniformTwoHeadThreshold
