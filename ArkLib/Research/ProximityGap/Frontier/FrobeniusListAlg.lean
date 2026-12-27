/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import ArkLib.Research.ProximityGap.Frontier.ShiftedPowerLift
import ArkLib.Research.ProximityGap.Frontier.MixedJetDescent
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertSound

/-!
# Algebraic helpers for Frobenius jet compression factorization

Provides exact integer degree bounds, denominator clearing over `RatFunc`,
coprimality preservation under field extensions (Gauss's lemma) and shifted
power pullbacks (finite cyclic norm), squarefree derivative coprimality,
principal minimal primes in UFDs, and the `fromPolyMv`/`dropTop`/`iterPDeriv`
bridges into `DifferentialPolynomial`.
-/

set_option autoImplicit false

namespace ProximityGap.FrobeniusListAlg

open Finset MvPolynomial PolynomialDifferential
open ProximityGap.ShiftedPowerLift ProximityGap.MixedJetDescent
open ProximityGap.TiltedHilbertSound
open scoped Polynomial

noncomputable section

/-! ## 1. Exact integer bounds for Frobenius compression -/

/-- Exact integer bound for compression exponent `a = 4 * (p - 1) / l + 1`. -/
lemma frob_deg_bound {p l B d : ℕ} (hl : 0 < l) (hB : l * B < p)
    (ha : p * d ≤ (4 * (p - 1) / l + 1) * B) : d ≤ 4 * B / l := by
  have h1 : l * (4 * (p - 1) / l) ≤ 4 * (p - 1) := Nat.mul_div_le _ _
  have h2 : l * (p * d) ≤ (4 * (p - 1) + l) * B := by
    calc l * (p * d) ≤ l * ((4 * (p - 1) / l + 1) * B) := Nat.mul_le_mul_left l ha
      _ = (l * (4 * (p - 1) / l) + l) * B := by ring
      _ ≤ (4 * (p - 1) + l) * B := Nat.mul_le_mul_right B (by omega)
  have h3 : (4 * (p - 1) + l) * B < p * (4 * B + l) := by
    have h4 : 4 * (p - 1) * B + l * B ≤ 4 * p * B + l * B := by
      have : 4 * (p - 1) ≤ 4 * p := by omega
      nlinarith
    have h5 : l * B < p * l := hB.trans_le (Nat.le_mul_of_pos_right p hl)
    have h6 : (4 * (p - 1) + l) * B = 4 * (p - 1) * B + l * B := by ring
    have h7 : p * (4 * B + l) = 4 * p * B + p * l := by ring
    linarith
  have hld_lt : l * d < 4 * B + l := by
    have hmul : p * (l * d) < p * (4 * B + l) := by
      calc p * (l * d) = l * (p * d) := by ring
        _ ≤ (4 * (p - 1) + l) * B := h2
        _ < p * (4 * B + l) := h3
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hld_le : l * d ≤ 4 * B := by
    by_cases h4l : l ≤ 4
    · have : (4 * (p - 1) + l) * B ≤ 4 * p * B := by
        have : 4 * (p - 1) + l ≤ 4 * p := by omega
        exact Nat.mul_le_mul_right B this
      have : p * (l * d) ≤ p * (4 * B) := by
        calc p * (l * d) = l * (p * d) := by ring
          _ ≤ (4 * (p - 1) + l) * B := h2
          _ ≤ 4 * p * B := this
          _ = p * (4 * B) := by ring
      have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) hB
      exact Nat.le_of_mul_le_mul_left this hp_pos
    · have h4B_sub : (l - 4) * B < p :=
        (Nat.mul_le_mul_right B (by omega : l - 4 ≤ l)).trans_lt hB
      have h5' : (4 * (p - 1) + l) * B < p * (4 * B + 1) := by
        have h6 : (4 * (p - 1) + l) * B ≤ 4 * p * B + (l - 4) * B := by
          have : 4 * (p - 1) + l ≤ 4 * p + (l - 4) := by omega
          calc (4 * (p - 1) + l) * B ≤ (4 * p + (l - 4)) * B := Nat.mul_le_mul_right B this
            _ = 4 * p * B + (l - 4) * B := by ring
        have h7 : p * (4 * B + 1) = 4 * p * B + p := by ring
        linarith
      have : p * (l * d) < p * (4 * B + 1) := by
        calc p * (l * d) = l * (p * d) := by ring
          _ ≤ (4 * (p - 1) + l) * B := h2
          _ < p * (4 * B + 1) := h5'
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
  exact (Nat.le_div_iff_mul_le hl).mpr (by simpa [mul_comm] using hld_le)

lemma frob_power_guard {p l : ℕ} (hl : 0 < l) :
    4 * (p - 1) < (4 * (p - 1) / l + 1) * l := by
  have h := Nat.div_add_mod (4 * (p - 1)) l
  have hm := Nat.mod_lt (4 * (p - 1)) hl
  nlinarith

/-! ## 2. Basic UFD helpers -/

lemma exists_irred_dvd {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {x : R} (hnu : ¬ IsUnit x) (hne : x ≠ 0) :
    ∃ p : R, Irreducible p ∧ p ∣ x := by
  have hfac := UniqueFactorizationMonoid.factors_prod hne
  have hfs_ne : UniqueFactorizationMonoid.factors x ≠ 0 := by
    intro h0
    rw [h0, Multiset.prod_zero] at hfac
    exact hnu (hfac.isUnit_iff.mp isUnit_one)
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hfs_ne
  exact ⟨p, UniqueFactorizationMonoid.irreducible_of_factor p hp,
    UniqueFactorizationMonoid.dvd_of_mem_factors hp⟩

private lemma multiset_rel_card_eq {α β : Type*} {r : α → β → Prop} {s : Multiset α}
    {t : Multiset β} (h : Multiset.Rel r s t) : s.card = t.card := by
  induction h with
  | zero => rfl
  | cons _ _ ih => simp [ih]

private lemma poly_coeff_sum {R α : Type*} [Semiring R] (s : Finset α) (f : α → Polynomial R)
    (i : ℕ) : (∑ a ∈ s, f a).coeff i = ∑ a ∈ s, (f a).coeff i :=
  map_sum (Polynomial.lcoeff R i) f s

private lemma poly_isPrimitive_mul {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {p q : Polynomial R} (hp : p.IsPrimitive) (hq : q.IsPrimitive) :
    (p * q).IsPrimitive := by
  classical
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  by_contra hnu
  have hr_ne : r ≠ 0 := fun h0 => by
    rw [h0, map_zero, zero_dvd_iff] at hr
    rcases mul_eq_zero.mp hr with h | h
    · exact hp.ne_zero h
    · exact hq.ne_zero h
  obtain ⟨π, hπ_irr, hπ_r⟩ := exists_irred_dvd hnu hr_ne
  let Iπ : Ideal R := Ideal.span {π}
  have : Iπ.IsPrime := (Ideal.span_singleton_prime hπ_irr.ne_zero).mpr hπ_irr.prime
  let red : Polynomial R →+* Polynomial (R ⧸ Iπ) := Polynomial.mapRingHom (Ideal.Quotient.mk Iπ)
  have hzero : red p * red q = 0 := by
    rw [← map_mul]
    obtain ⟨u, hu⟩ := (map_dvd Polynomial.C hπ_r).trans hr
    rw [hu, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C]
    have : Ideal.Quotient.mk Iπ π = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
    simp [this]
  have hdvd_of_red : ∀ f : Polynomial R, red f = 0 → Polynomial.C π ∣ f := fun f hf =>
    (Polynomial.C_dvd_iff_dvd_coeff π f).mpr fun i => by
      have hc := congrArg (fun g : Polynomial (R ⧸ Iπ) => g.coeff i) hf
      simp only [red, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact hπ_irr.not_isUnit
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hp π (hdvd_of_red p h1))
  · exact hπ_irr.not_isUnit
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hq π (hdvd_of_red q h2))

private lemma mv_C_dvd_of_red_eq_zero {F σ : Type*} [Field F] {π : Polynomial F}
    (p : MvPolynomial σ (Polynomial F))
    (hp : MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {π})) p = 0) :
    C π ∣ p := by
  classical
  have hd : ∀ e : σ →₀ ℕ, π ∣ p.coeff e := fun e => by
    have h1 := congrArg (fun q => q.coeff e) hp
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h1
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  refine ⟨∑ e ∈ p.support, monomial e (hd e).choose, ?_⟩
  apply MvPolynomial.ext; intro e
  rw [coeff_C_mul, coeff_sum]
  by_cases he : e ∈ p.support
  · rw [sum_eq_single e (fun e' _ hne => by rw [coeff_monomial, ite_eq_right hne])
        (fun hn => absurd he hn), coeff_monomial, ite_eq_left rfl]
    exact (hd e).choose_spec
  · rw [sum_eq_zero fun e' he' => by
        rw [coeff_monomial, ite_eq_right (fun h : e' = e => he (by rw [← h]; exact he'))],
      mul_zero, notMem_support_iff.mp he]

/-- Every nonzero polynomial over a UFD factors as `C c * q` with `c ≠ 0` and `q` primitive. -/
lemma exists_primitive_factor {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (p : Polynomial R) (hp : p ≠ 0) :
    ∃ (c : R) (q : Polynomial R), c ≠ 0 ∧ q.IsPrimitive ∧ p = Polynomial.C c * q := by
  -- Induction on the number of prime factors of some nonzero coefficient of `p`.
  have hex_i : ∃ i : ℕ, p.coeff i ≠ 0 := by
    by_contra h; push Not at h
    exact hp (AddMonoidAlgebra.ext (Finsupp.ext fun i => by
      change p.coeff i = 0; exact h i))
  obtain ⟨i0, hi0⟩ := hex_i
  have hgo : ∀ n : ℕ, ∀ (f : Polynomial R), f ≠ 0 →
      (∃ i : ℕ, f.coeff i ≠ 0 ∧ (UniqueFactorizationMonoid.factors (f.coeff i)).card ≤ n) →
      ∃ (c : R) (q : Polynomial R), c ≠ 0 ∧ q.IsPrimitive ∧ f = Polynomial.C c * q := by
    intro n
    induction n with
    | zero =>
      intro f hf ⟨i, hfi, hcard⟩
      refine ⟨1, f, one_ne_zero, ?_, by simp⟩
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r hr
      rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
      have hri : r ∣ f.coeff i := hr i
      have hunit : IsUnit (f.coeff i) := by
        have hfac := UniqueFactorizationMonoid.factors_prod hfi
        rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), Multiset.prod_zero] at hfac
        exact hfac.isUnit_iff.mp isUnit_one
      exact isUnit_of_dvd_unit hri hunit
    | succ n ih =>
      intro f hf ⟨i, hfi, hcard⟩
      by_cases hprim : f.IsPrimitive
      · exact ⟨1, f, one_ne_zero, hprim, by simp⟩
      · rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hprim
        push Not at hprim
        obtain ⟨r, hr_dvd, hr_nu⟩ := hprim
        have hr_ne : r ≠ 0 := fun h0 => by
          rw [h0, map_zero, zero_dvd_iff] at hr_dvd; exact hf hr_dvd
        obtain ⟨π, hπ_irr, hπ_r⟩ := exists_irred_dvd hr_nu hr_ne
        have hπ_dvd : Polynomial.C π ∣ f := (map_dvd Polynomial.C hπ_r).trans hr_dvd
        obtain ⟨g, hg⟩ := hπ_dvd
        have hg_ne : g ≠ 0 := fun h0 => hf (by rw [hg, h0, mul_zero])
        have hgi : f.coeff i = π * g.coeff i := by
          rw [hg, Polynomial.coeff_C_mul]
        have hgi_ne : g.coeff i ≠ 0 := fun h0 => hfi (by rw [hgi, h0, mul_zero])
        have hlt : (UniqueFactorizationMonoid.factors (g.coeff i)).card <
            (UniqueFactorizationMonoid.factors (f.coeff i)).card := by
          have h1 := UniqueFactorizationMonoid.factors_mul hπ_irr.ne_zero hgi_ne
          have h2 : (UniqueFactorizationMonoid.factors (f.coeff i)).card =
              (UniqueFactorizationMonoid.factors π).card +
              (UniqueFactorizationMonoid.factors (g.coeff i)).card := by
            rw [hgi, ← Multiset.card_add]
            exact multiset_rel_card_eq h1
          have hπ_pos : 0 < (UniqueFactorizationMonoid.factors π).card := by
            by_contra h0; push Not at h0
            have hfπ := UniqueFactorizationMonoid.factors_prod hπ_irr.ne_zero
            rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0), Multiset.prod_zero] at hfπ
            exact hπ_irr.not_isUnit (hfπ.isUnit_iff.mp isUnit_one)
          omega
        obtain ⟨c, q, hc, hq, hqg⟩ := ih g hg_ne ⟨i, hgi_ne, by omega⟩
        exact ⟨π * c, q, mul_ne_zero hπ_irr.ne_zero hc, hq, by
          rw [hg, hqg, map_mul, mul_assoc]⟩
  exact hgo (UniqueFactorizationMonoid.factors (p.coeff i0)).card p hp ⟨i0, hi0, le_rfl⟩

/-- Gauss's lemma for division over `FractionRing R` without needing `NormalizedGCDMonoid`. -/
lemma primitive_dvd_of_map_frac_dvd {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {p q : Polynomial R} (hp : p.IsPrimitive)
    (hdvd : Polynomial.map (algebraMap R (FractionRing R)) p ∣
      Polynomial.map (algebraMap R (FractionRing R)) q) :
    p ∣ q := by
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  obtain ⟨r, hr⟩ := hdvd
  by_cases hr0 : r = 0
  · have hq0 : q = 0 := Polynomial.map_injective ι hι (by
      rw [Polynomial.map_zero]; simpa [hr0] using hr)
    rw [hq0]; exact dvd_zero p
  -- Clear denominators of `r` into `dR ∈ R \ {0}` and `r0 : Polynomial R`.
  classical
  let ds : Finset (nonZeroDivisors R) :=
    r.support.image fun i => (IsLocalization.surj (nonZeroDivisors R) (r.coeff i)).choose.2
  let dR : R := ∏ s ∈ ds, s.val
  have hdR_ne : dR ≠ 0 := prod_ne_zero_iff.mpr fun s _ => nonZeroDivisors.ne_zero s.property
  let r0 : Polynomial R := ∑ i ∈ r.support, Polynomial.monomial i (
    if hi : i ∈ r.support then
      let s := (IsLocalization.surj (nonZeroDivisors R) (r.coeff i)).choose
      s.1 * ∏ t ∈ ds.erase s.2, t.val
    else 0)
  have hμr0 : Polynomial.map ι r0 = Polynomial.C (ι dR) * r := by
    ext i
    rw [Polynomial.coeff_map, poly_coeff_sum, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ r.support
    · rw [sum_eq_single_of_mem i hi (fun j _ hne => by
          rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne.symm),
        Polynomial.coeff_monomial, Finsupp.single_eq_same, dite_eq_left hi, map_mul, map_prod]
      set s := (IsLocalization.surj (nonZeroDivisors R) (r.coeff i)).choose
      have hs_mem : s.2 ∈ ds := mem_image.mpr ⟨i, hi, rfl⟩
      have hspec : r.coeff i * ι s.2.val = ι s.1 :=
        (IsLocalization.surj (nonZeroDivisors R) (r.coeff i)).choose_spec
      have hprod := Finset.mul_prod_erase ds (fun t : nonZeroDivisors R => t.val) hs_mem
      dsimp only [dR]; rw [← hprod, map_mul, map_prod]
      calc ι s.1 * ∏ t ∈ ds.erase s.2, ι t.val
          = (r.coeff i * ι s.2.val) * ∏ t ∈ ds.erase s.2, ι t.val := by rw [hspec]
        _ = (ι s.2.val * ∏ t ∈ ds.erase s.2, ι t.val) * r.coeff i := by ring
    · rw [sum_eq_zero fun j hj => by
          have hne : j ≠ i := fun h => hi (by rwa [← h])
          rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne.symm,
        map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
  have heq : Polynomial.C dR * q = p * r0 := by
    apply Polynomial.map_injective ι hι
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hμr0, hr]; ring
  have hr0_ne : r0 ≠ 0 := fun h0 => by
    have : Polynomial.C dR * q = 0 := by rw [heq, h0, mul_zero]
    have hq0 : q = 0 := (mul_eq_zero.mp this).resolve_left (by simpa using hdR_ne)
    exact hr0 (by
      have h1 : Polynomial.map ι q = 0 := by rw [hq0, Polynomial.map_zero]
      rw [hr] at h1
      have hp_ne : Polynomial.map ι p ≠ 0 := fun hz =>
        hp.ne_zero (Polynomial.map_injective ι hι (hz.trans (Polynomial.map_zero ι).symm))
      exact (mul_eq_zero.mp h1).resolve_left hp_ne)
  -- Factor `r0 = C c * r1` with `r1` primitive; `p * r1` is primitive!
  obtain ⟨c, r1, hc_ne, hr1_prim, hr0_fac⟩ := exists_primitive_factor r0 hr0_ne
  rw [hr0_fac] at heq
  have hpr1_prim : (p * r1).IsPrimitive := poly_isPrimitive_mul hp hr1_prim
  -- Cancel every prime factor of `dR` from `c` (since `p * r1` is primitive!).
  have hcd : dR ∣ c := by
    have hstep : ∀ (n : ℕ) (a b : R), a ≠ 0 →
        (UniqueFactorizationMonoid.factors a).card ≤ n →
        Polynomial.C a * q = Polynomial.C b * (p * r1) → a ∣ b := by
      intro n; induction n with
      | zero =>
        intro a b ha hcard _
        have hfac := UniqueFactorizationMonoid.factors_prod ha
        rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), Multiset.prod_zero] at hfac
        exact (hfac.isUnit_iff.mp isUnit_one).dvd
      | succ n ih =>
        intro a b ha hcard hab
        by_cases hau : IsUnit a
        · exact hau.dvd
        · obtain ⟨π, hπ_irr, a', ha'⟩ := exists_irred_dvd hau ha
          have ha'_ne : a' ≠ 0 := fun h0 => ha (by rw [ha', h0, mul_zero])
          have hπ_b : π ∣ b := by
            by_contra hnb
            have hprime := hπ_irr.prime
            have hπ_dvd : Polynomial.C π ∣ Polynomial.C b * (p * r1) :=
              ⟨Polynomial.C a' * q, by rw [← hab, ha', map_mul]; ring⟩
            rw [Polynomial.C_dvd_iff_dvd_coeff] at hπ_dvd
            have hpr_dvd : ∀ i : ℕ, π ∣ (p * r1).coeff i := fun i => by
              have := hπ_dvd i; rw [Polynomial.coeff_C_mul] at this
              exact (hprime.dvd_or_dvd this).resolve_left hnb
            exact hπ_irr.not_isUnit (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hpr1_prim π
              ((Polynomial.C_dvd_iff_dvd_coeff π (p * r1)).mpr hpr_dvd))
          obtain ⟨b', hb'⟩ := hπ_b
          have hlt : (UniqueFactorizationMonoid.factors a').card <
              (UniqueFactorizationMonoid.factors a).card := by
            have h1 := UniqueFactorizationMonoid.factors_mul hπ_irr.ne_zero ha'_ne
            have h2 := multiset_rel_card_eq h1
            rw [Multiset.card_add] at h2
            have hpos : 0 < (UniqueFactorizationMonoid.factors π).card := by
              by_contra h0; push Not at h0
              have hf := UniqueFactorizationMonoid.factors_prod hπ_irr.ne_zero
              rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0), Multiset.prod_zero] at hf
              exact hπ_irr.not_isUnit (hf.isUnit_iff.mp isUnit_one)
            rw [ha']; omega
          have hab' : Polynomial.C a' * q = Polynomial.C b' * (p * r1) := by
            have hCne : (Polynomial.C π : Polynomial R) ≠ 0 := by simpa using hπ_irr.ne_zero
            apply mul_left_cancel₀ hCne
            calc Polynomial.C π * (Polynomial.C a' * q)
                = Polynomial.C a * q := by rw [ha', map_mul]; ring
              _ = Polynomial.C b * (p * r1) := hab
              _ = Polynomial.C π * (Polynomial.C b' * (p * r1)) := by rw [hb', map_mul]; ring
          exact hb' ▸ ha' ▸ mul_dvd_mul_left π (ih a' b' ha'_ne (by omega) hab')
    exact hstep (UniqueFactorizationMonoid.factors dR).card dR c hdR_ne le_rfl (by
      rw [heq]; ring)
  obtain ⟨u, hu⟩ := hcd
  refine ⟨Polynomial.C u * r1, ?_⟩
  have hCne : (Polynomial.C dR : Polynomial R) ≠ 0 := by simpa using hdR_ne
  apply mul_left_cancel₀ hCne
  calc Polynomial.C dR * q = p * (Polynomial.C c * r1) := heq
    _ = Polynomial.C dR * (p * (Polynomial.C u * r1)) := by rw [hu, map_mul]; ring

/-- In a UFD, every minimal prime over `Ideal.span {f}` (`f ≠ 0`) is principal, generated
by an irreducible divisor of `f`. -/
lemma eq_span_irred_of_minimalPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f : R} (hf : f ≠ 0) {P : Ideal R}
    (hP : P ∈ (Ideal.span {f}).minimalPrimes) :
    ∃ q : R, Irreducible q ∧ q ∣ f ∧ P = Ideal.span {q} := by
  have : P.IsPrime := hP.isPrime
  have hf_mem : f ∈ P := hP.1.2 (Ideal.subset_span (Set.mem_singleton f))
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hf
  have hprod_mem : (UniqueFactorizationMonoid.factors f).prod ∈ P := by
    have hm : (UniqueFactorizationMonoid.factors f).prod * (u : R) ∈ P := hu.symm ▸ hf_mem
    rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h | h
    · exact h
    · exfalso; exact (Ideal.IsPrime.ne_top inferInstance)
        (Ideal.eq_top_of_isUnit_mem P h u.isUnit)
  have hgo : ∀ m : Multiset R, m.prod ∈ P → ∃ q ∈ m, q ∈ P := by
    intro m; induction m using Multiset.induction_on with
    | empty =>
      intro h1; simp only [Multiset.prod_zero] at h1
      exact absurd (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one) (Ideal.IsPrime.ne_top inferInstance)
    | cons a s ih =>
      intro h; rw [Multiset.prod_cons] at h
      rcases Ideal.IsPrime.mem_or_mem inferInstance h with ha | hs
      · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
      · obtain ⟨q, hq, hqP⟩ := ih hs; exact ⟨q, Multiset.mem_cons_of_mem hq, hqP⟩
  obtain ⟨q, hq_mem, hq_P⟩ := hgo _ hprod_mem
  have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_mem
  have hq_dvd : q ∣ f := UniqueFactorizationMonoid.dvd_of_mem_factors hq_mem
  have hq_prime : (Ideal.span {q}).IsPrime :=
    (Ideal.span_singleton_prime hq_irr.ne_zero).mpr hq_irr.prime
  have hle : Ideal.span {q} ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_P)
  have hge : Ideal.span {f} ≤ Ideal.span {q} :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr hq_dvd))
  exact ⟨q, hq_irr, hq_dvd, le_antisymm (hP.2 ⟨hq_prime, hge⟩ hle) hle⟩

/-! ## 3. Clearing denominators from `RatFunc F` to `Polynomial F` -/

lemma clear_ratFunc_denom {F σ : Type*} [Field F] (H : MvPolynomial σ (RatFunc F))
    (hH : H ≠ 0) :
    ∃ H_F : MvPolynomial σ (Polynomial F), H_F ≠ 0 ∧
      H_F.support ⊆ H.support ∧
      ∃ d : Polynomial F, d ≠ 0 ∧
        MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) H_F =
          C (algebraMap (Polynomial F) (RatFunc F) d) * H := by
  classical
  let θ := algebraMap (Polynomial F) (RatFunc F)
  have hθ_inj : Function.Injective θ := IsFractionRing.injective (Polynomial F) (RatFunc F)
  let d : Polynomial F := ∏ e ∈ H.support, (H.coeff e).denom
  have hd_ne : d ≠ 0 := prod_ne_zero_iff.mpr fun e _ => RatFunc.denom_ne_zero (H.coeff e)
  let coeffF : (σ →₀ ℕ) → Polynomial F := fun e =>
    if e ∈ H.support then
      (H.coeff e).num * ∏ e' ∈ H.support.erase e, (H.coeff e').denom
    else 0
  let H_F : MvPolynomial σ (Polynomial F) := ∑ e ∈ H.support, monomial e (coeffF e)
  have hmap : MvPolynomial.map θ H_F = C (θ d) * H := by
    ext e
    rw [coeff_map, coeff_C_mul]
    dsimp only [H_F]
    rw [coeff_sum]
    by_cases he : e ∈ H.support
    · rw [sum_eq_single e (fun e' _ hne => by rw [coeff_monomial, ite_eq_right hne])
          (fun h => absurd he h), coeff_monomial, ite_eq_left rfl]
      dsimp only [coeffF, d]
      rw [ite_eq_left he, map_mul, map_prod, map_prod,
        ← Finset.mul_prod_erase H.support (fun e' => θ (H.coeff e').denom) he]
      have hden_ne : θ (H.coeff e).denom ≠ 0 := fun hz =>
        RatFunc.denom_ne_zero (H.coeff e) (hθ_inj (hz.trans (map_zero θ).symm))
      have hden : θ (H.coeff e).denom * H.coeff e = θ (H.coeff e).num := by
        have h := RatFunc.num_div_denom (H.coeff e)
        rw [mul_comm]
        exact ((div_eq_iff hden_ne).mp h).symm
      calc θ (H.coeff e).num * ∏ e' ∈ H.support.erase e, θ (H.coeff e').denom
          = (θ (H.coeff e).denom * H.coeff e) *
              ∏ e' ∈ H.support.erase e, θ (H.coeff e').denom := by rw [hden]
        _ = (θ (H.coeff e).denom *
              ∏ e' ∈ H.support.erase e, θ (H.coeff e').denom) * H.coeff e := by ring
    · rw [sum_eq_zero fun e' he' => by
          rw [coeff_monomial, ite_eq_right (fun h : e' = e => he (by rw [← h]; exact he'))],
        map_zero, notMem_support_iff.mp he, mul_zero]
  have hHF_ne : H_F ≠ 0 := by
    intro h0; rw [h0, map_zero] at hmap
    have hdθ : θ d ≠ 0 := fun hz => hd_ne (hθ_inj (hz.trans (map_zero θ).symm))
    have hCne : (C (θ d) : MvPolynomial σ (RatFunc F)) ≠ 0 := fun hz =>
      hdθ (by simpa [coeff_C] using congrArg (fun p => p.coeff 0) hz)
    exact mul_ne_zero hCne hH hmap.symm
  have hsupp : H_F.support ⊆ H.support := fun e he => by
    rw [mem_support_iff] at he; dsimp only [H_F] at he; rw [coeff_sum] at he
    by_contra hn; apply he
    exact sum_eq_zero fun e' he' => by
      rw [coeff_monomial, ite_eq_right (fun h : e' = e => hn (by rw [← h]; exact he'))]
  exact ⟨H_F, hHF_ne, hsupp, d, hd_ne, hmap⟩

/-! ## 4. Coprimality under field extensions and shifted power pullbacks -/

/-- A finite family in `K[X_0, ..., X_{n-1}]` with no common non-unit divisor retains
that property over every field extension `L / K`. -/
lemma coprime_family_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) :
    ∀ {n : ℕ} (S : Finset (MvPolynomial (Fin n) K)),
      (∀ q : MvPolynomial (Fin n) K, (∀ f ∈ S, q ∣ f) → IsUnit q) →
      ∀ q : MvPolynomial (Fin n) L, (∀ f ∈ S, q ∣ MvPolynomial.map φ f) → IsUnit q
  | 0, S, hS, q, hq => by
    have hne : ∃ f ∈ S, f ≠ 0 := by
      by_contra hall; push Not at hall
      exact not_isUnit_zero (hS 0 fun f hf => by rw [hall f hf])
    obtain ⟨f, hf, hf0⟩ := hne
    have hfeq : f = C (f.coeff 0) := by
      ext e; have : e = 0 := Subsingleton.elim _ _; subst this; simp
    have hc : f.coeff 0 ≠ 0 := fun h => hf0 (by rw [hfeq, h, map_zero])
    have hfu : IsUnit (MvPolynomial.map φ f) := by
      rw [hfeq, map_C]
      exact (isUnit_iff_ne_zero.mpr (fun h => hc (φ.injective (by simpa using h)))).map C
    exact isUnit_of_dvd_unit (hq f hf) hfu
  | n + 1, S, hS, q, hq => by
    classical
    let R := MvPolynomial (Fin n) K
    let RL := MvPolynomial (Fin n) L
    let eK := finSuccEquiv K n
    let eL := finSuccEquiv L n
    let ψ : Polynomial R →+* Polynomial RL := Polynomial.mapRingHom (MvPolynomial.map φ)
    have hcomm : ∀ f : MvPolynomial (Fin (n + 1)) K, eL (MvPolynomial.map φ f) = ψ (eK f) := by
      have hhom : eL.toRingHom.comp (MvPolynomial.map φ) = ψ.comp eK.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          have hL : (finSuccEquiv L n).toRingHom (C (φ a)) = Polynomial.C (C (φ a)) :=
            (finSuccEquiv L n).commutes (φ a)
          have hK : (finSuccEquiv K n).toRingHom (C a) = Polynomial.C (C a) :=
            (finSuccEquiv K n).commutes a
          simp only [RingHom.comp_apply, map_C, eL, eK, ψ, Polynomial.coe_mapRingHom]
          change (finSuccEquiv L n).toRingHom (C (φ a)) =
            Polynomial.map (MvPolynomial.map φ) ((finSuccEquiv K n).toRingHom (C a))
          rw [hL, hK, Polynomial.map_C, map_C]
        · intro i
          refine Fin.cases ?_ ?_ i
          · simp only [RingHom.comp_apply, map_X, eL, eK, ψ, Polynomial.coe_mapRingHom]
            change (finSuccEquiv L n) (X 0) =
              Polynomial.map (MvPolynomial.map φ) ((finSuccEquiv K n) (X 0))
            rw [finSuccEquiv_X_zero, finSuccEquiv_X_zero, Polynomial.map_X]
          · intro j
            simp only [RingHom.comp_apply, map_X, eL, eK, ψ, Polynomial.coe_mapRingHom]
            change (finSuccEquiv L n) (X j.succ) =
              Polynomial.map (MvPolynomial.map φ) ((finSuccEquiv K n) (X j.succ))
            rw [finSuccEquiv_X_succ, finSuccEquiv_X_succ, Polynomial.map_C, map_X]
      exact fun f => congrArg (fun g => g f) hhom
    have hne : ∃ f ∈ S, f ≠ 0 := by
      by_contra hall; push Not at hall
      exact not_isUnit_zero (hS 0 fun f hf => by rw [hall f hf])
    obtain ⟨f0, hf0, hf0_ne⟩ := hne
    by_cases hdeg0 : (eL q).natDegree = 0
    · set q0 : RL := (eL q).coeff 0
      have hq_eq : eL q = Polynomial.C q0 := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      let S' : Finset R := S.biUnion fun f =>
        (range ((eK f).natDegree + 1)).image fun i => (eK f).coeff i
      have hS'_cop : ∀ r : R, (∀ g ∈ S', r ∣ g) → IsUnit r := by
        intro r hr
        have hdvd : ∀ f ∈ S, eK.symm (Polynomial.C r) ∣ f := fun f hf => by
          apply (map_dvd_iff eK).mp
          rw [eK.apply_symm_apply, Polynomial.C_dvd_iff_dvd_coeff]
          intro i
          by_cases hi : i ≤ (eK f).natDegree
          · exact hr _ (mem_biUnion.mpr ⟨f, hf,
              mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩⟩)
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero r
        have hu : IsUnit (eK (eK.symm (Polynomial.C r))) := (hS _ hdvd).map eK.toRingHom
        rw [eK.apply_symm_apply] at hu
        simpa using hu.map (Polynomial.evalRingHom 0)
      have hq0_dvd : ∀ g ∈ S', q0 ∣ MvPolynomial.map φ g := by
        intro g hg
        obtain ⟨f, hf, hg'⟩ := mem_biUnion.mp hg
        obtain ⟨i, _, rfl⟩ := mem_image.mp hg'
        have hd := map_dvd eL (hq f hf)
        rw [hq_eq, hcomm f, Polynomial.C_dvd_iff_dvd_coeff] at hd
        simpa [ψ, Polynomial.coeff_map] using hd i
      have hqu := (coprime_family_map φ S' hS'_cop q0 hq0_dvd).map (Polynomial.C (R := RL))
      rw [← hq_eq] at hqu
      have h1 : IsUnit (eL.symm (eL q)) := hqu.map eL.symm.toRingHom
      rwa [eL.symm_apply_apply] at h1
    · exfalso
      let FR := FractionRing R
      let ι : R →+* FR := algebraMap R FR
      have hι : Function.Injective ι := IsFractionRing.injective R FR
      let μ : Polynomial R →+* Polynomial FR := Polynomial.mapRingHom ι
      let I : Ideal (Polynomial FR) := Ideal.span (μ '' (eK '' (S : Set _)))
      let g : Polynomial FR := Submodule.IsPrincipal.generator I
      have hg_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
      have hg_ne : g ≠ 0 := by
        intro h0
        have hm : μ (eK f0) ∈ I := Ideal.subset_span ⟨eK f0, ⟨f0, hf0, rfl⟩, rfl⟩
        rw [hg_span, h0, Ideal.span_singleton_zero, Ideal.mem_bot] at hm
        exact hf0_ne (eK.injective (by
          rw [map_zero]
          exact Polynomial.map_injective ι hι (hm.trans (Polynomial.map_zero ι).symm)))
      by_cases hg_deg : g.natDegree = 0
      · have hg_unit : IsUnit g := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg]
          have hc : g.coeff 0 ≠ 0 := fun h =>
            hg_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg, h, map_zero])
          exact (isUnit_iff_ne_zero.mpr hc).map Polynomial.C
        have h1_mem : (1 : Polynomial FR) ∈ I := by
          rw [hg_span, Ideal.mem_span_singleton]; exact hg_unit.dvd
        have hex : ∃ (a : MvPolynomial (Fin (n + 1)) K → Polynomial FR),
            ∑ f ∈ S, a f * μ (eK f) = 1 := by
          rw [Submodule.mem_span_iff_exists_finset_subset] at h1_mem
          obtain ⟨a, t, ht_sub, _, hsum⟩ := h1_mem
          have hchoose : ∀ x ∈ t, ∃ f ∈ S, μ (eK f) = x := by
            intro x hx
            obtain ⟨y, ⟨f, hf, rfl⟩, rfl⟩ := ht_sub hx
            exact ⟨f, hf, rfl⟩
          choose! ff hff_mem hff_eq using hchoose
          refine ⟨fun f => ∑ x ∈ t.filter (fun x => ff x = f), a x, ?_⟩
          calc ∑ f ∈ S, (∑ x ∈ t.filter (fun x => ff x = f), a x) * μ (eK f)
              = ∑ f ∈ S, ∑ x ∈ t.filter (fun x => ff x = f), a x * x :=
                sum_congr rfl fun f _ => by
                  rw [sum_mul]; exact sum_congr rfl fun x hx => by
                    rw [← hff_eq x (mem_filter.mp hx).1, (mem_filter.mp hx).2]
            _ = ∑ x ∈ t, a x * x := by
                rw [← sum_biUnion]
                · congr 1; ext x; simp only [mem_biUnion, mem_filter]
                  exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨ff x, hff_mem x hx, hx, rfl⟩⟩
                · intro f1 _ f2 _ hne'
                  exact Finset.disjoint_left.mpr fun x h1 h2 =>
                    hne' ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
            _ = 1 := by simpa [smul_eq_mul] using hsum
        obtain ⟨a, ha⟩ := hex
        let denoms : Finset (nonZeroDivisors R) :=
          S.biUnion fun f => (a f).support.image fun i =>
            (IsLocalization.surj (nonZeroDivisors R) ((a f).coeff i)).choose.2
        let dR : R := ∏ s ∈ denoms, s.val
        have hdR_ne : dR ≠ 0 := prod_ne_zero_iff.mpr fun s _ => nonZeroDivisors.ne_zero s.property
        have hlift : ∀ f ∈ S, ∃ b : Polynomial R, μ b = Polynomial.C (ι dR) * a f := by
          intro f hf
          let bf : ℕ → R := fun i =>
            if i ∈ (a f).support then
              let s := (IsLocalization.surj (nonZeroDivisors R) ((a f).coeff i)).choose
              s.1 * ∏ t ∈ denoms.erase s.2, t.val
            else 0
          refine ⟨∑ i ∈ (a f).support, Polynomial.monomial i (bf i), ?_⟩
          ext i
          change (Polynomial.map ι _).coeff i = _
          rw [Polynomial.coeff_map, poly_coeff_sum, Polynomial.coeff_C_mul]
          by_cases hi : i ∈ (a f).support
          · rw [sum_eq_single_of_mem i hi (fun j _ hne' => by
                rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne'.symm),
              Polynomial.coeff_monomial, Finsupp.single_eq_same]
            dsimp only [bf, dR]; rw [ite_eq_left hi, map_mul, map_prod]
            set s := (IsLocalization.surj (nonZeroDivisors R) ((a f).coeff i)).choose
            have hs_mem : s.2 ∈ denoms :=
              mem_biUnion.mpr ⟨f, hf, mem_image.mpr ⟨i, hi, rfl⟩⟩
            have hspec : (a f).coeff i * ι s.2.val = ι s.1 :=
              (IsLocalization.surj (nonZeroDivisors R) ((a f).coeff i)).choose_spec
            have hprod := Finset.mul_prod_erase denoms (fun t : nonZeroDivisors R => t.val) hs_mem
            rw [← hprod, map_mul, map_prod]
            calc ι s.1 * ∏ t ∈ denoms.erase s.2, ι t.val
                = ((a f).coeff i * ι s.2.val) * ∏ t ∈ denoms.erase s.2, ι t.val := by rw [hspec]
              _ = (ι s.2.val * ∏ t ∈ denoms.erase s.2, ι t.val) * (a f).coeff i := by ring
          · rw [sum_eq_zero fun j hj => by
                have hne' : j ≠ i := fun h => hi (by rwa [← h])
                rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne'.symm,
              map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
        choose! b hb using hlift
        have hcomb : ∑ f ∈ S, b f * eK f = Polynomial.C dR := by
          apply Polynomial.map_injective ι hι
          change μ _ = μ _
          rw [map_sum]
          calc ∑ f ∈ S, μ (b f * eK f)
              = ∑ f ∈ S, (Polynomial.C (ι dR) * a f) * μ (eK f) :=
                sum_congr rfl fun f hf => by rw [map_mul, hb f hf]
            _ = Polynomial.C (ι dR) * ∑ f ∈ S, a f * μ (eK f) := by
                rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
            _ = Polynomial.C (ι dR) := by rw [ha, mul_one]
            _ = μ (Polynomial.C dR) := by simp [μ]
        have hdvd_c : eL q ∣ Polynomial.C (MvPolynomial.map φ dR) := by
          have h1 : eL q ∣ ψ (Polynomial.C dR) := by
            rw [← hcomb, map_sum]
            exact Finset.dvd_sum fun f hf => by
              rw [map_mul, ← hcomm f]; exact dvd_mul_of_dvd_right (map_dvd eL (hq f hf)) _
          simpa [ψ] using h1
        have hdR_L : MvPolynomial.map φ dR ≠ 0 := fun h0 =>
          hdR_ne (MvPolynomial.map_injective φ φ.injective (h0.trans (map_zero _).symm))
        have hle := Polynomial.natDegree_le_of_dvd hdvd_c (by simpa using hdR_L)
        rw [Polynomial.natDegree_C] at hle
        exact hdeg0 (Nat.eq_zero_of_le_zero hle)
      · -- `g` has positive degree: clear denominators, extract primitive part via UFD!
        let dgs : Finset (nonZeroDivisors R) :=
          g.support.image fun i => (IsLocalization.surj (nonZeroDivisors R) (g.coeff i)).choose.2
        let dG : R := ∏ s ∈ dgs, s.val
        have hdG_ne : dG ≠ 0 := prod_ne_zero_iff.mpr fun s _ => nonZeroDivisors.ne_zero s.property
        let g0 : Polynomial R := ∑ i ∈ g.support, Polynomial.monomial i (
          if i ∈ g.support then
            let s := (IsLocalization.surj (nonZeroDivisors R) (g.coeff i)).choose
            s.1 * ∏ t ∈ dgs.erase s.2, t.val
          else 0)
        have hμg0 : μ g0 = Polynomial.C (ι dG) * g := by
          ext i
          change (Polynomial.map ι g0).coeff i = _
          rw [Polynomial.coeff_map, poly_coeff_sum, Polynomial.coeff_C_mul]
          by_cases hi : i ∈ g.support
          · rw [sum_eq_single_of_mem i hi (fun j _ hne' => by
                rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne'.symm),
              Polynomial.coeff_monomial, Finsupp.single_eq_same, ite_eq_left hi, map_mul, map_prod]
            set s := (IsLocalization.surj (nonZeroDivisors R) (g.coeff i)).choose
            have hs_mem : s.2 ∈ dgs := mem_image.mpr ⟨i, hi, rfl⟩
            have hspec : g.coeff i * ι s.2.val = ι s.1 :=
              (IsLocalization.surj (nonZeroDivisors R) (g.coeff i)).choose_spec
            have hprod := Finset.mul_prod_erase dgs (fun t : nonZeroDivisors R => t.val) hs_mem
            dsimp only [dG]; rw [← hprod, map_mul, map_prod]
            calc ι s.1 * ∏ t ∈ dgs.erase s.2, ι t.val
                = (g.coeff i * ι s.2.val) * ∏ t ∈ dgs.erase s.2, ι t.val := by rw [hspec]
              _ = (ι s.2.val * ∏ t ∈ dgs.erase s.2, ι t.val) * g.coeff i := by ring
          · rw [sum_eq_zero fun j hj => by
                have hne' : j ≠ i := fun h => hi (by rwa [← h])
                rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hne'.symm,
              map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
        have hg0_ne : g0 ≠ 0 := fun h0 => by
          rw [h0, map_zero] at hμg0
          have hιd : ι dG ≠ 0 := fun h => hdG_ne (hι (h.trans (map_zero ι).symm))
          exact mul_ne_zero (by simpa using hιd) hg_ne hμg0.symm
        obtain ⟨c0, gR, hc0_ne, hgR_prim, hg0_fac⟩ := exists_primitive_factor g0 hg0_ne
        have hμgR : μ gR = Polynomial.C (ι dG * (ι c0)⁻¹) * g := by
          have hc_ne' : ι c0 ≠ 0 := fun h => hc0_ne (hι (h.trans (map_zero ι).symm))
          have h1 : Polynomial.C (ι c0) * μ gR = Polynomial.C (ι dG) * g := by
            rw [← hμg0, hg0_fac, map_mul]; simp [μ]
          calc μ gR = Polynomial.C (ι c0)⁻¹ * (Polynomial.C (ι c0) * μ gR) := by
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne', map_one, one_mul]
            _ = Polynomial.C (ι c0)⁻¹ * (Polynomial.C (ι dG) * g) := by rw [h1]
            _ = Polynomial.C (ι dG * (ι c0)⁻¹) * g := by
                rw [← mul_assoc, ← map_mul, mul_comm (ι c0)⁻¹]
        have hc_ne : ι dG * (ι c0)⁻¹ ≠ 0 :=
          mul_ne_zero (fun h => hdG_ne (hι (h.trans (map_zero ι).symm)))
            (inv_ne_zero fun h => hc0_ne (hι (h.trans (map_zero ι).symm)))
        have hgR_deg : gR.natDegree = g.natDegree := by
          rw [← Polynomial.natDegree_map_eq_of_injective hι]
          change (μ gR).natDegree = g.natDegree
          rw [hμgR, Polynomial.natDegree_C_mul hc_ne]
        have hdvd_all : ∀ f ∈ S, eK.symm gR ∣ f := fun f hf => by
          apply (map_dvd_iff eK).mp; rw [eK.apply_symm_apply]
          have hm : μ (eK f) ∈ I := Ideal.subset_span ⟨eK f, ⟨f, hf, rfl⟩, rfl⟩
          rw [hg_span, Ideal.mem_span_singleton] at hm
          obtain ⟨u, hu⟩ := hm
          refine primitive_dvd_of_map_frac_dvd hgR_prim ⟨Polynomial.C (ι dG * (ι c0)⁻¹)⁻¹ * u, ?_⟩
          change μ (eK f) = μ gR * _
          rw [hu, hμgR, mul_assoc, mul_left_comm g, ← mul_assoc (Polynomial.C _),
            ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
        have hu : IsUnit (eK (eK.symm gR)) := (hS _ hdvd_all).map eK.toRingHom
        rw [eK.apply_symm_apply] at hu
        exact hg_deg (hgR_deg.symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))

/-- Two coprime multivariate polynomials over `K` remain coprime over every field extension `L`. -/
lemma coprime_pair_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) {n : ℕ}
    {f g : MvPolynomial (Fin n) K}
    (hcop : ∀ q : MvPolynomial (Fin n) K, q ∣ f → q ∣ g → IsUnit q) :
    ∀ q : MvPolynomial (Fin n) L,
      q ∣ MvPolynomial.map φ f → q ∣ MvPolynomial.map φ g → IsUnit q := by
  classical
  intro q hqf hqg
  exact coprime_family_map φ ({f, g} : Finset _)
    (fun r hr => hcop r (hr f (by simp)) (hr g (by simp))) q
    (fun h hh => by
      simp only [mem_insert, mem_singleton] at hh; rcases hh with rfl | rfl <;> assumption)

/-- Gauss's lemma for a pair over `F[X]` → `RatFunc F` when `f` is primitive in `F[X]`. -/
lemma coprime_pair_map_frac {F : Type*} [Field F] {n : ℕ}
    {f g : MvPolynomial (Fin n) (Polynomial F)} (hf_prim : ∀ c : Polynomial F, C c ∣ f → IsUnit c)
    (hcop : ∀ q : MvPolynomial (Fin n) (Polynomial F), q ∣ f → q ∣ g → IsUnit q) :
    ∀ q : MvPolynomial (Fin n) (RatFunc F),
      q ∣ MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) f →
      q ∣ MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) g → IsUnit q := by
  classical
  let θ := algebraMap (Polynomial F) (RatFunc F)
  have hθ : Function.Injective θ := IsFractionRing.injective (Polynomial F) (RatFunc F)
  -- Helper: primitive `h ∈ F[X][Y]` dividing `f` over `RatFunc F` divides `f` over `F[X]`.
  have hprim_dvd : ∀ (h p : MvPolynomial (Fin n) (Polynomial F)),
      (∀ c : Polynomial F, C c ∣ h → IsUnit c) →
      MvPolynomial.map θ h ∣ MvPolynomial.map θ p → h ∣ p := by
    intro h p hh hd
    obtain ⟨r, hr⟩ := hd
    by_cases hr0 : r = 0
    · have hp0 : p = 0 := MvPolynomial.map_injective θ hθ (by
        rw [map_zero]; simpa [hr0] using hr)
      rw [hp0]; exact dvd_zero h
    obtain ⟨rF, _, _, dR, hdR_ne, hmap⟩ := clear_ratFunc_denom r hr0
    have heq : C dR * p = h * rF := by
      apply MvPolynomial.map_injective θ hθ
      rw [map_mul, map_mul, map_C, hmap, hr]; ring
    -- Factor out content of `rF` via primes of `Polynomial F`.
    have hcont : ∀ (k : ℕ) (a : Polynomial F) (q : MvPolynomial (Fin n) (Polynomial F)),
        a ≠ 0 → (UniqueFactorizationMonoid.factors a).card ≤ k →
        C a * p = h * q → h ∣ p := by
      intro k; induction k with
      | zero =>
        intro a q ha hcard haq
        have hfac := UniqueFactorizationMonoid.factors_prod ha
        rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), Multiset.prod_zero] at hfac
        have hu : IsUnit (C a : MvPolynomial (Fin n) (Polynomial F)) :=
          (hfac.isUnit_iff.mp isUnit_one).map C
        obtain ⟨v, hv⟩ := hu.exists_left_inv
        exact ⟨v * q, by calc p = v * (C a * p) := by rw [← mul_assoc, hv, one_mul]
          _ = v * (h * q) := by rw [haq]
          _ = h * (v * q) := by ring⟩
      | succ k ih =>
        intro a q ha hcard haq
        by_cases hau : IsUnit a
        · obtain ⟨v, hv⟩ := (hau.map C).exists_left_inv
          exact ⟨v * q, by calc p = v * (C a * p) := by rw [← mul_assoc, hv, one_mul]
            _ = v * (h * q) := by rw [haq]
            _ = h * (v * q) := by ring⟩
        · obtain ⟨π, hπ_irr, a', ha'⟩ := exists_irred_dvd hau ha
          have ha'_ne : a' ≠ 0 := fun h0 => ha (by rw [ha', h0, mul_zero])
          -- Reduce mod `π` into `MvPolynomial (Fin n) (Polynomial F ⧸ Ideal.span {π})` (domain!).
          let Iπ : Ideal (Polynomial F) := Ideal.span {π}
          have : Iπ.IsPrime := (Ideal.span_singleton_prime hπ_irr.ne_zero).mpr hπ_irr.prime
          let red : MvPolynomial (Fin n) (Polynomial F) →+*
              MvPolynomial (Fin n) (Polynomial F ⧸ Iπ) :=
            MvPolynomial.map (Ideal.Quotient.mk Iπ)
          have hred_eq : red h * red q = 0 := by
            rw [← map_mul, ← haq, ha', map_mul, map_mul, map_mul]
            rw [show red (C π) = C (Ideal.Quotient.mk Iπ π) from MvPolynomial.map_C _ _]
            have : Ideal.Quotient.mk Iπ π = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
            simp [this]
          have hred_h : red h ≠ 0 := fun h0 =>
            hπ_irr.not_isUnit (hh π (mv_C_dvd_of_red_eq_zero h h0))
          have hred_q : red q = 0 := (mul_eq_zero.mp hred_eq).resolve_left hred_h
          have hπ_q : C π ∣ q := mv_C_dvd_of_red_eq_zero q hred_q
          obtain ⟨q', hq'⟩ := hπ_q
          have hlt : (UniqueFactorizationMonoid.factors a').card <
              (UniqueFactorizationMonoid.factors a).card := by
            have h1 := UniqueFactorizationMonoid.factors_mul hπ_irr.ne_zero ha'_ne
            have h2 := multiset_rel_card_eq h1
            rw [Multiset.card_add] at h2
            have hpos : 0 < (UniqueFactorizationMonoid.factors π).card := by
              by_contra h0; push Not at h0
              have hf := UniqueFactorizationMonoid.factors_prod hπ_irr.ne_zero
              rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0), Multiset.prod_zero] at hf
              exact hπ_irr.not_isUnit (hf.isUnit_iff.mp isUnit_one)
            rw [ha']; omega
          have hCne : (C π : MvPolynomial (Fin n) (Polynomial F)) ≠ 0 := fun hz =>
            hπ_irr.ne_zero (by simpa [coeff_C] using congrArg (fun p => p.coeff 0) hz)
          have ha'q : C a' * p = h * q' := mul_left_cancel₀ hCne (by
            calc C π * (C a' * p) = C a * p := by rw [ha', map_mul]; ring
              _ = h * q := haq
              _ = C π * (h * q') := by rw [hq']; ring)
          exact ih a' q' ha'_ne (by omega) ha'q
    exact hcont (UniqueFactorizationMonoid.factors dR).card dR rF hdR_ne le_rfl heq
  intro q hqf hqg
  by_contra hnu
  have hq_ne : q ≠ 0 := fun h0 => by
    have hf0 : f = 0 := MvPolynomial.map_injective θ hθ (by
      rw [map_zero]; exact zero_dvd_iff.mp (h0 ▸ hqf))
    exact not_isUnit_zero (hf_prim 0 (by simp [hf0]))
  obtain ⟨qF, hqF_ne, _, d, hd_ne, hqF_map⟩ := clear_ratFunc_denom q hq_ne
  -- Divide out the content of `qF` in `Polynomial F`.
  have hex_prim : ∃ (c : Polynomial F) (qP : MvPolynomial (Fin n) (Polynomial F)),
      c ≠ 0 ∧ (∀ a : Polynomial F, C a ∣ qP → IsUnit a) ∧ qF = C c * qP := by
    obtain ⟨e0, he0⟩ := MvPolynomial.support_nonempty.mpr hqF_ne
    have hgo : ∀ k : ℕ, ∀ h : MvPolynomial (Fin n) (Polynomial F), h ≠ 0 →
        (∃ e ∈ h.support, (UniqueFactorizationMonoid.factors (h.coeff e)).card ≤ k) →
        ∃ (c : Polynomial F) (qP : MvPolynomial (Fin n) (Polynomial F)),
          c ≠ 0 ∧ (∀ a : Polynomial F, C a ∣ qP → IsUnit a) ∧ h = C c * qP := by
      intro k; induction k with
      | zero =>
        intro h hh ⟨e, he, hc⟩
        refine ⟨1, h, one_ne_zero, fun a ha => ?_, by simp⟩
        obtain ⟨u, hu⟩ := ha
        have hda : a ∣ h.coeff e := ⟨u.coeff e, by rw [hu, coeff_C_mul]⟩
        have hfac := UniqueFactorizationMonoid.factors_prod (mem_support_iff.mp he)
        rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc), Multiset.prod_zero] at hfac
        exact isUnit_of_dvd_unit hda (hfac.isUnit_iff.mp isUnit_one)
      | succ k ih =>
        intro h hh ⟨e, he, hc⟩
        by_cases hp : ∀ a : Polynomial F, C a ∣ h → IsUnit a
        · exact ⟨1, h, one_ne_zero, hp, by simp⟩
        · push Not at hp
          obtain ⟨a, ha_dvd, ha_nu⟩ := hp
          have ha_ne : a ≠ 0 := fun h0 => by
            rw [h0, map_zero, zero_dvd_iff] at ha_dvd; exact hh ha_dvd
          obtain ⟨π, hπ_irr, hπ_a⟩ := exists_irred_dvd ha_nu ha_ne
          obtain ⟨h', hh'⟩ := (map_dvd C hπ_a).trans ha_dvd
          have hh'_ne : h' ≠ 0 := fun h0 => hh (by rw [hh', h0, mul_zero])
          have hce : h.coeff e = π * h'.coeff e := by rw [hh', coeff_C_mul]
          have hce' : h'.coeff e ≠ 0 :=
            fun h0 => (mem_support_iff.mp he) (by rw [hce, h0, mul_zero])
          have hlt : (UniqueFactorizationMonoid.factors (h'.coeff e)).card <
              (UniqueFactorizationMonoid.factors (h.coeff e)).card := by
            have h1 := UniqueFactorizationMonoid.factors_mul hπ_irr.ne_zero hce'
            have h2 := multiset_rel_card_eq h1
            rw [Multiset.card_add] at h2
            have hpos : 0 < (UniqueFactorizationMonoid.factors π).card := by
              by_contra h0; push Not at h0
              have hf := UniqueFactorizationMonoid.factors_prod hπ_irr.ne_zero
              rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0), Multiset.prod_zero] at hf
              exact hπ_irr.not_isUnit (hf.isUnit_iff.mp isUnit_one)
            rw [hce]; omega
          obtain ⟨c, qP, hcn, hqp, hfac⟩ := ih h' hh'_ne ⟨e, mem_support_iff.mpr hce', by omega⟩
          exact ⟨π * c, qP, mul_ne_zero hπ_irr.ne_zero hcn, hqp, by
            rw [hh', hfac, map_mul, mul_assoc]⟩
    exact hgo (UniqueFactorizationMonoid.factors (qF.coeff e0)).card qF hqF_ne ⟨e0, he0, le_rfl⟩
  obtain ⟨c0, qP, hc0_ne, hqP_prim, hqF_eq⟩ := hex_prim
  have hdθ_ne : θ d ≠ 0 := fun h => hd_ne (hθ (h.trans (map_zero θ).symm))
  have hcθ_ne : θ c0 ≠ 0 := fun h => hc0_ne (hθ (h.trans (map_zero θ).symm))
  have hq_rel : C (θ d) * q = C (θ c0) * MvPolynomial.map θ qP := by
    rw [← hqF_map, hqF_eq, map_mul, map_C]
  have hq_eq : q = C ((θ d)⁻¹ * θ c0) * MvPolynomial.map θ qP := by
    have hq_eq' : q = C ((θ d)⁻¹ * θ c0) * MvPolynomial.map θ qP := by
      have h1 : C (θ d)⁻¹ * (C (θ d) * q) = C (θ d)⁻¹ * (C (θ c0) * MvPolynomial.map θ qP) :=
        congrArg (C (θ d)⁻¹ * ·) hq_rel
      calc q = (C (θ d)⁻¹ * C (θ d)) * q := by
              rw [← map_mul, inv_mul_cancel₀ hdθ_ne, map_one, one_mul]
        _ = C (θ d)⁻¹ * (C (θ d) * q) := by rw [mul_assoc]
        _ = C (θ d)⁻¹ * (C (θ c0) * MvPolynomial.map θ qP) := h1
        _ = C ((θ d)⁻¹ * θ c0) * MvPolynomial.map θ qP := by rw [← mul_assoc, ← map_mul]
    exact hq_eq'
  have hqP_map_dvd_q : MvPolynomial.map θ qP ∣ q :=
    ⟨C ((θ d)⁻¹ * θ c0), by rw [hq_eq, mul_comm]⟩
  have hqP_f : qP ∣ f := hprim_dvd qP f hqP_prim (hqP_map_dvd_q.trans hqf)
  have hqP_g : qP ∣ g := hprim_dvd qP g hqP_prim (hqP_map_dvd_q.trans hqg)
  have hqP_u : IsUnit qP := hcop qP hqP_f hqP_g
  exact hnu (by
    rw [hq_eq]
    exact ((isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hdθ_ne) hcθ_ne)).map C).mul
      (hqP_u.map (MvPolynomial.map θ)))

/-- Shifted power pullback preserves coprimality over an algebraically closed field when
every coordinate weight is invertible in `E`. -/
lemma coprime_pair_pullback {E : Type*} [Field E] [IsAlgClosed E] {n : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) (hchar : ∀ i, ((w i : ℕ) : E) ≠ 0)
    (γ : Fin n → E) {f g : MvPolynomial (Fin n) E}
    (hcop : ∀ q : MvPolynomial (Fin n) E, q ∣ f → q ∣ g → IsUnit q) :
    ∀ q : MvPolynomial (Fin n) E, q ∣ pullback w γ f → q ∣ pullback w γ g → IsUnit q := by
  classical
  have hprim_ex : ∀ i : Fin n, ∃ ζ : E, IsPrimitiveRoot ζ (w i) := fun i => by
    have : NeZero (w i : E) := ⟨hchar i⟩
    have : NeZero (w i) := ⟨(hw i).ne'⟩
    have : Finite (rootsOfUnity (w i) E) := inferInstance
    let : Fintype (rootsOfUnity (w i) E) := Fintype.ofFinite _
    have hcard : Fintype.card (rootsOfUnity (w i) E) = w i := by
      have hroots := card_coordinateRoots (w i) (hw i) (hchar i) (1 : E) one_ne_zero
      have heq : (Finset.univ : Finset (rootsOfUnity (w i) E)).card =
          (coordinateRoots (w i) (1 : E)).card :=
        Finset.card_bij (fun z _ => (z : Eˣ).val)
          (fun z _ => (mem_coordinateRoots _ (hw i) _ _).mpr (by
            have hz : ((z : Eˣ) : Eˣ) ^ w i = 1 := (mem_rootsOfUnity (w i) z.val).mp z.property
            exact congrArg Units.val hz))
          (fun _ _ _ _ h => Subtype.ext (Units.ext h))
          (fun x hx => by
            have hxpow := (mem_coordinateRoots _ (hw i) _ _).mp hx
            have hxne : x ≠ 0 := fun h0 => by
              rw [h0, zero_pow (hw i).ne'] at hxpow; exact zero_ne_one hxpow
            exact ⟨⟨Units.mk0 x hxne, (mem_rootsOfUnity (w i) _).mpr (Units.ext hxpow)⟩,
              mem_univ _, rfl⟩)
      exact (Finset.card_univ.symm.trans heq).trans hroots
    obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := rootsOfUnity (w i) E)
    refine ⟨(z : Eˣ).val, ?_⟩
    rw [IsPrimitiveRoot.iff_orderOf]
    have ho : orderOf z = w i :=
      (orderOf_eq_card_of_forall_mem_zpowers hz).trans (Nat.card_eq_fintype_card.trans hcard)
    have hval : orderOf (z : Eˣ).val = orderOf z := by
      have h1 : orderOf ((z : Eˣ) : E) = orderOf (z : Eˣ) := orderOf_units
      exact h1.trans (Subgroup.orderOf_coe z)
    exact hval.trans ho
  choose ζ hζ using hprim_ex
  let G : Type := ∀ i : Fin n, Fin (w i)
  let gZero : G := fun i => ⟨0, hw i⟩
  let σ (a : G) : MvPolynomial (Fin n) E →ₐ[E] MvPolynomial (Fin n) E :=
    aeval fun i => C (ζ i ^ (a i).val) * X i
  have hσ_pb : ∀ (a : G) (p : MvPolynomial (Fin n) E), σ a (pullback w γ p) = pullback w γ p := by
    intro a p
    change (σ a).comp (pullback w γ) p = pullback w γ p
    have hcomp : (σ a).comp (pullback w γ) = pullback w γ := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply]
      rw [pullback, aeval_X, map_add, map_pow, show σ a (C (γ i)) = C (γ i) from aeval_C _ _,
        show σ a (X i) = C (ζ i ^ (a i).val) * X i from aeval_X _ _, mul_pow, ← map_pow, ← pow_mul,
        mul_comm (a i).val (w i), pow_mul, (hζ i).pow_eq_one, one_pow, map_one, one_mul]
    exact congrArg (fun φ => φ p) hcomp
  have hσ_mul : ∀ (a b : G) (p : MvPolynomial (Fin n) E),
      σ a (σ b p) = σ (fun i => ⟨((a i).val + (b i).val) % w i, Nat.mod_lt _ (hw i)⟩) p := by
    intro a b p
    let c : G := fun i => ⟨((a i).val + (b i).val) % w i, Nat.mod_lt _ (hw i)⟩
    have hcomp : (σ a).comp (σ b) = σ c := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply]
      have hbX : σ b (X i) = C (ζ i ^ (b i).val) * X i := aeval_X _ _
      have haC : σ a (C (ζ i ^ (b i).val)) = C (ζ i ^ (b i).val) := aeval_C _ _
      have haX : σ a (X i) = C (ζ i ^ (a i).val) * X i := aeval_X _ _
      have hcX : σ c (X i) = C (ζ i ^ (c i).val) * X i := aeval_X _ _
      rw [hbX, map_mul, haC, haX, hcX, ← mul_assoc, ← map_mul, ← pow_add,
        add_comm (b i).val (a i).val]
      have heq : ζ i ^ ((a i).val + (b i).val) = ζ i ^ (c i).val := by
        dsimp only [c]
        conv_lhs => rw [← Nat.div_add_mod ((a i).val + (b i).val) (w i)]
        rw [pow_add, pow_mul, (hζ i).pow_eq_one, one_pow, one_mul]
      rw [heq]
    exact congrArg (fun φ => φ p) hcomp
  have hinv_pb : ∀ (N : MvPolynomial (Fin n) E), (∀ a : G, σ a N = N) →
      ∃ N0 : MvPolynomial (Fin n) E, pullback w γ N0 = N := by
    intro N hN
    have hdvd : ∀ e ∈ N.support, ∀ i : Fin n, w i ∣ e i := by
      intro e he i
      let a : G := fun j =>
        if hj : j = i then ⟨1 % w j, Nat.mod_lt 1 (hw j)⟩ else ⟨0, hw j⟩
      have hcoeff := congrArg (fun p => p.coeff e) (hN a)
      have hσ_mon : ∀ e' : Fin n →₀ ℕ,
          σ a (monomial e' (N.coeff e')) = monomial e' (N.coeff e' * ζ i ^ e' i) := by
        intro e'
        dsimp only [σ]
        rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
          Finsupp.prod_fintype _ _ (by simp)]
        have hprod : ∏ j : Fin n, (C (ζ j ^ (a j).val) * X j) ^ e' j =
            C (ζ i ^ e' i) * ∏ j : Fin n, X j ^ e' j := by
          simp_rw [mul_pow]; rw [prod_mul_distrib]; congr 1
          simp_rw [← map_pow]
          rw [← map_prod, prod_eq_single i]
          · have hai : (a i).val = 1 % w i := by
              change (if hj : i = i then (⟨1 % w i, Nat.mod_lt 1 (hw i)⟩ : Fin (w i))
                else ⟨0, hw i⟩).val = 1 % w i
              simp
            rw [hai, ← pow_mul]
            by_cases h1 : w i = 1
            · rw [h1, Nat.mod_one, zero_mul, pow_zero]
              have hz1 : ζ i = 1 := by simpa [h1] using (hζ i).pow_eq_one
              simp [hz1]
            · rw [Nat.mod_eq_of_lt (by omega : 1 < w i), one_mul]
          · intro j _ hji
            have haj : (a j).val = 0 := by
              change (if hj : j = i then (⟨1 % w j, Nat.mod_lt 1 (hw j)⟩ : Fin (w j))
                else ⟨0, hw j⟩).val = 0
              simp [hji]
            rw [haj, pow_zero, one_pow]
          · intro h; exact absurd (mem_univ i) h
        rw [hprod, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
      have hcoeff' : (σ a (∑ v ∈ N.support, monomial v (N.coeff v))).coeff e = N.coeff e := by
        rw [← N.as_sum]; exact hcoeff
      rw [map_sum, coeff_sum] at hcoeff'
      simp_rw [hσ_mon, coeff_monomial] at hcoeff'
      rw [sum_eq_single e (fun e' _ hne => ite_eq_right hne) (fun h => absurd he h),
        ite_eq_left rfl] at hcoeff'
      have h1 : ζ i ^ e i = 1 :=
        mul_left_cancel₀ (mem_support_iff.mp he) (by rw [mul_one]; exact hcoeff')
      exact ((hζ i).pow_eq_one_iff_dvd (e i)).mp h1
    let divE : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun e =>
      Finsupp.equivFunOnFinite.symm fun i => e i / w i
    let N_raw : MvPolynomial (Fin n) E := ∑ e ∈ N.support, monomial (divE e) (N.coeff e)
    have hraw : aeval (fun i => X i ^ w i) N_raw = N := by
      conv_rhs => rw [N.as_sum]
      dsimp only [N_raw]; rw [map_sum]
      refine sum_congr rfl fun e he => ?_
      rw [aeval_monomial, monomial_eq, MvPolynomial.algebraMap_eq]; congr 1
      rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
      refine prod_congr rfl fun i _ => ?_
      rw [← pow_mul]; congr 1; exact Nat.mul_div_cancel' (hdvd e he i)
    refine ⟨aeval (fun i => X i - C (γ i)) N_raw, ?_⟩
    have hcomp : (pullback w γ).comp (aeval fun i => X i - C (γ i)) =
        aeval (fun i => X i ^ w i) := by ext i; simp [pullback]
    simpa [AlgHom.comp_apply] using (congrArg (fun φ => φ N_raw) hcomp).trans hraw
  intro q hqf hqg
  by_contra hnu
  have hq_ne : q ≠ 0 := fun h0 => by
    have hf0 : f = 0 :=
      pullback_injective w hw γ ((zero_dvd_iff.mp (h0 ▸ hqf)).trans (map_zero _).symm)
    have hg0 : g = 0 :=
      pullback_injective w hw γ ((zero_dvd_iff.mp (h0 ▸ hqg)).trans (map_zero _).symm)
    exact not_isUnit_zero (hcop 0 (by simp [hf0]) (by simp [hg0]))
  let N : MvPolynomial (Fin n) E := ∏ a : G, σ a q
  have hN_inv : ∀ b : G, σ b N = N := fun b => by
    dsimp only [N]; rw [map_prod]
    let shift : G → G := fun a i => ⟨((b i).val + (a i).val) % w i, Nat.mod_lt _ (hw i)⟩
    refine prod_bij (fun a _ => shift a) (fun _ _ => mem_univ _)
      (fun a1 _ a2 _ he => funext fun i => Fin.ext (by
        have hi := congrArg (fun x : G => (x i).val) he
        dsimp only [shift] at hi
        have h1 := (a1 i).isLt; have h2 := (a2 i).isLt; have h3 := (b i).isLt
        by_cases hs1 : (b i).val + (a1 i).val < w i <;>
          by_cases hs2 : (b i).val + (a2 i).val < w i
        · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at hi; omega
        · rw [Nat.mod_eq_of_lt hs1,
            show (b i).val + (a2 i).val = ((b i).val + (a2 i).val - w i) + w i by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hi; omega
        · rw [show (b i).val + (a1 i).val = ((b i).val + (a1 i).val - w i) + w i by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hs2] at hi; omega
        · rw [show (b i).val + (a1 i).val = ((b i).val + (a1 i).val - w i) + w i by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
            show (b i).val + (a2 i).val = ((b i).val + (a2 i).val - w i) + w i by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hi; omega))
      (fun c _ => ⟨fun i => ⟨((c i).val + w i - (b i).val) % w i, Nat.mod_lt _ (hw i)⟩,
        mem_univ _, funext fun i => Fin.ext (by
          dsimp only [shift]
          have h1 := (c i).isLt; have h2 := (b i).isLt
          by_cases hbc : (b i).val ≤ (c i).val
          · have : (c i).val + w i - (b i).val = ((c i).val - (b i).val) + w i := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (c i).val - (b i).val < w i),
              show (b i).val + ((c i).val - (b i).val) = (c i).val by omega, Nat.mod_eq_of_lt h1]
          · rw [Nat.mod_eq_of_lt (by omega : (c i).val + w i - (b i).val < w i),
              show (b i).val + ((c i).val + w i - (b i).val) = (c i).val + w i by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt h1])⟩)
      (fun a _ => hσ_mul b a q)
  obtain ⟨N0, hN0⟩ := hinv_pb N hN_inv
  have hσ0 : σ gZero q = q := by
    change aeval (fun i => C (ζ i ^ 0) * X i) q = q; simp
  have hN_ne : N ≠ 0 := prod_ne_zero_iff.mpr fun a _ h0 => by
    let ain : G := fun i => ⟨(w i - (a i).val) % w i, Nat.mod_lt _ (hw i)⟩
    have h1 := congrArg (σ ain) h0; rw [map_zero, hσ_mul] at h1
    have hidx : (fun i : Fin n => (⟨((ain i).val + (a i).val) % w i, Nat.mod_lt _ (hw i)⟩ :
        Fin (w i))) = gZero := funext fun i => Fin.ext (by
      have hlt := (a i).isLt; dsimp only [ain, gZero]
      by_cases ha0 : (a i).val = 0
      · simp [ha0]
      · rw [Nat.mod_eq_of_lt (by omega : w i - (a i).val < w i),
          show w i - (a i).val + (a i).val = w i by omega, Nat.mod_self])
    rw [hidx, hσ0] at h1; exact hq_ne h1
  have hN_nu : ¬ IsUnit N := fun hu => by
    have h0 : q ∣ N := hσ0 ▸ dvd_prod_of_mem (fun a : G => σ a q) (mem_univ gZero)
    exact hnu (isUnit_of_dvd_unit h0 hu)
  have hN0_nu : ¬ IsUnit N0 := fun hu => hN_nu (hN0 ▸ hu.map (pullback w γ).toRingHom)
  have hdvd_pow : ∀ p : MvPolynomial (Fin n) E, q ∣ pullback w γ p →
      N0 ∣ p ^ Fintype.card G := fun p hp => by
    have hN_dvd : N ∣ pullback w γ (p ^ Fintype.card G) := by
      rw [map_pow, show pullback w γ p ^ Fintype.card G = ∏ _a : G, pullback w γ p by
        rw [prod_const, card_univ]]
      exact prod_dvd_prod_of_dvd _ _ fun a _ => by rw [← hσ_pb a p]; exact map_dvd (σ a) hp
    obtain ⟨R, hR⟩ := hN_dvd
    have hR_inv : ∀ b : G, σ b R = R := fun b => by
      have h1 := congrArg (σ b) hR; rw [hσ_pb, map_mul, hN_inv] at h1
      exact mul_left_cancel₀ hN_ne (h1.symm.trans hR)
    obtain ⟨R0, hR0⟩ := hinv_pb R hR_inv
    exact ⟨R0, pullback_injective w hw γ (by rw [map_mul, hN0, hR0, hR])⟩
  obtain ⟨r, hr_irr, hr_dvd⟩ :=
    exists_irred_dvd hN0_nu (fun h0 => hN_ne (by rw [← hN0, h0, map_zero]))
  exact hr_irr.not_isUnit (hcop r (hr_irr.prime.dvd_of_dvd_pow (hr_dvd.trans (hdvd_pow f hqf)))
    (hr_irr.prime.dvd_of_dvd_pow (hr_dvd.trans (hdvd_pow g hqg))))

/-- `degreeOf i (g * u) = degreeOf i g + degreeOf i u` for nonzero polynomials over a domain. -/
lemma degreeOf_mul_eq_of_ne_zero {K σ : Type*} [CommRing K] [IsDomain K] [DecidableEq σ]
    (i : σ) {g u : MvPolynomial σ K} (hg : g ≠ 0) (hu : u ≠ 0) :
    degreeOf i (g * u) = degreeOf i g + degreeOf i u := by
  let φ : MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
    eval₂Hom (Polynomial.C.comp C) fun j => if j = i then Polynomial.X else Polynomial.C (X j)
  have hcoeff : ∀ (p : MvPolynomial σ K) (k : ℕ),
      (φ p).coeff k = ∑ e ∈ p.support.filter (fun e => e i = k),
        monomial (e.erase i) (p.coeff e) := by
    intro p k
    conv_lhs => rw [p.as_sum, map_sum, poly_coeff_sum]
    have hterm : ∀ e : σ →₀ ℕ,
        (φ (monomial e (p.coeff e))).coeff k =
          if e i = k then monomial (e.erase i) (p.coeff e) else 0 := by
      intro e
      rw [monomial_eq, map_mul, map_finsuppProd]
      have hprod : e.prod (fun j m => φ (X j ^ m)) =
          Polynomial.monomial (e i) (monomial (e.erase i) (1 : K)) := by
        rw [Finsupp.prod_of_support_subset e (s := e.support) (fun _ h => h) _ (by simp)]
        have hsplit : ∏ j ∈ e.support, φ (X j ^ e j) =
            Polynomial.X ^ e i * ∏ j ∈ e.support.erase i, Polynomial.C (X j ^ e j) := by
          by_cases hi : i ∈ e.support
          · rw [← Finset.mul_prod_erase e.support _ hi]
            congr 1
            · simp [φ, map_pow]
            · refine prod_congr rfl fun j hj => ?_
              simp [φ, map_pow, (mem_erase.mp hj).1]
          · have he0 : e i = 0 := Finsupp.notMem_support_iff.mp hi
            rw [he0, pow_zero, one_mul, Finset.erase_eq_of_notMem hi]
            refine prod_congr rfl fun j hj => ?_
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simp [φ, map_pow, hji]
        rw [hsplit, ← map_prod, ← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
        congr 2
        rw [monomial_eq, map_one, one_mul]
        rw [Finsupp.prod_of_support_subset (e.erase i) (s := e.support.erase i)
          (fun j hj => by
            rw [Finsupp.mem_support_iff] at hj
            by_cases hji : j = i
            · subst hji; simp at hj
            · exact mem_erase.mpr ⟨hji, Finsupp.mem_support_iff.mpr (by simpa [hji] using hj)⟩)
          _ (by simp)]
        refine prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := (mem_erase.mp hj).1
        simp [Finsupp.erase_ne hji]
      rw [hprod, show φ (C (p.coeff e)) = Polynomial.C (C (p.coeff e)) by simp [φ]]
      rw [Polynomial.C_mul_monomial, Polynomial.coeff_monomial]
      split_ifs with h
      · subst h
        rw [Finsupp.single_eq_same, mul_comm, monomial_eq, monomial_eq]
        simp [mul_comm]
      · exact Finsupp.single_eq_of_ne (Ne.symm h)
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hdeg : ∀ p : MvPolynomial σ K, p ≠ 0 → (φ p).natDegree = degreeOf i p := by
    intro p hp
    have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨e0, he0, hmax⟩ := Finset.exists_mem_eq_sup p.support hne (fun e => e i)
    rw [degreeOf_eq_sup, hmax]
    have hnz : (φ p).coeff (e0 i) ≠ 0 := by
      rw [hcoeff]
      intro hz
      have hc := congrArg (fun p => p.coeff (e0.erase i)) hz
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      rw [coeff_sum] at hc
      have hsum_eq : ∑ x ∈ p.support.filter (fun e => e i = e0 i),
          (monomial (x.erase i) (p.coeff x)).coeff (e0.erase i) =
          (monomial (e0.erase i) (p.coeff e0)).coeff (e0.erase i) := by
        refine Finset.sum_eq_single_of_mem e0 (Finset.mem_filter.mpr ⟨he0, rfl⟩) ?_
        intro e he hne'
        rw [coeff_monomial, ite_eq_right]
        intro her
        apply hne'
        ext j
        by_cases hj : j = i
        · subst hj; exact (mem_filter.mp he).2
        · have := congrArg (fun m : σ →₀ ℕ => m j) her
          simpa [Finsupp.erase_ne hj] using this
      rw [hsum_eq, coeff_monomial, ite_eq_left rfl] at hc
      exact mem_support_iff.mp he0 hc
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      have hcoeff_eq : ∀ e ∈ p.support.filter (fun e => e i = k), e i = k :=
        fun e he => (mem_filter.mp he).2
      rw [hcoeff]
      exact sum_eq_zero fun e he => by
        exfalso
        have hle := Finset.le_sup (f := fun m => m i) (mem_filter.mp he).1
        have hek := hcoeff_eq e he
        rw [hmax] at hle; omega
    · exact Polynomial.le_natDegree_of_ne_zero hnz
  have hφ_ne : ∀ p : MvPolynomial σ K, p ≠ 0 → φ p ≠ 0 := fun p hp h0 => by
    obtain ⟨e0, he0⟩ := MvPolynomial.support_nonempty.mpr hp
    have hc := congrArg (fun q : Polynomial (MvPolynomial σ K) =>
      (q.coeff (e0 i)).coeff (e0.erase i)) h0
    rw [Polynomial.coeff_zero, hcoeff, coeff_sum] at hc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hsum_eq : ∑ x ∈ p.support.filter (fun e => e i = e0 i),
        (monomial (x.erase i) (p.coeff x)).coeff (e0.erase i) =
        (monomial (e0.erase i) (p.coeff e0)).coeff (e0.erase i) := by
      refine Finset.sum_eq_single_of_mem e0 (Finset.mem_filter.mpr ⟨he0, rfl⟩) ?_
      intro e he hne'
      rw [coeff_monomial, ite_eq_right]
      intro her; apply hne'; ext j
      by_cases hj : j = i
      · subst hj; exact (mem_filter.mp he).2
      · have := congrArg (fun m : σ →₀ ℕ => m j) her
        simpa [Finsupp.erase_ne hj] using this
    rw [hsum_eq, coeff_monomial, ite_eq_left rfl] at hc
    exact mem_support_iff.mp he0 hc
  rw [← hdeg (g * u) (mul_ne_zero hg hu), ← hdeg g hg, ← hdeg u hu,
    map_mul, Polynomial.natDegree_mul (hφ_ne g hg) (hφ_ne u hu)]

/-- Product of distinct irreducible factors from `factors` is squarefree. -/
lemma squarefree_prod_toFinset_factors {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [DecidableEq R] {s : Finset R}
    (hirr : ∀ g ∈ s, Irreducible g)
    (hnd : ∀ g1 ∈ s, ∀ g2 ∈ s, g1 ≠ g2 → ¬ g1 ∣ g2) :
    Squarefree (∏ g ∈ s, g) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have ha_irr : Irreducible a := hirr a (mem_insert_self a s)
    have hsq_s : Squarefree (∏ g ∈ s, g) :=
      ih (fun g hg => hirr g (mem_insert_of_mem hg))
        (fun g1 h1 g2 h2 hne => hnd g1 (mem_insert_of_mem h1) g2 (mem_insert_of_mem h2) hne)
    intro x hx
    by_contra hnu
    have hprod_ne : a * ∏ g ∈ s, g ≠ 0 :=
      mul_ne_zero ha_irr.ne_zero hsq_s.ne_zero
    have hx_ne : x ≠ 0 := fun h0 => hprod_ne (zero_dvd_iff.mp (by simpa [h0] using hx))
    obtain ⟨p, hp_irr, hp_x⟩ := exists_irred_dvd hnu hx_ne
    have hp_dvd : p * p ∣ a * ∏ g ∈ s, g := (mul_dvd_mul hp_x hp_x).trans hx
    by_cases hpa : p ∣ a
    · obtain ⟨u, hu⟩ := hpa
      have huu : IsUnit u := (ha_irr.isUnit_or_isUnit hu).resolve_left hp_irr.not_isUnit
      have hap : a ∣ p := by
        obtain ⟨v, hv⟩ := huu.exists_right_inv
        exact ⟨v, by rw [hu, mul_assoc, hv, mul_one]⟩
      have hpa' : a ∣ ∏ g ∈ s, g :=
        (mul_dvd_mul_iff_left ha_irr.ne_zero).mp
          ((mul_dvd_mul hap hap).trans hp_dvd)
      obtain ⟨g, hg, hdg⟩ := ha_irr.prime.exists_mem_finset_dvd hpa'
      exact hnd a (mem_insert_self a s) g (mem_insert_of_mem hg) (fun h => ha (h ▸ hg)) hdg
    · have hps : p ∣ ∏ g ∈ s, g :=
        (hp_irr.prime.dvd_or_dvd ((dvd_mul_left p p).trans hp_dvd)).resolve_left hpa
      obtain ⟨q, hq⟩ := hps
      rw [hq] at hp_dvd
      have hp_aq : p ∣ a * q := (mul_dvd_mul_iff_left hp_irr.ne_zero).mp (by
        simpa [mul_left_comm, mul_assoc] using hp_dvd)
      have hp_q : p ∣ q := (hp_irr.prime.dvd_or_dvd hp_aq).resolve_left hpa
      exact hp_irr.not_isUnit (hsq_s p (hq ▸ mul_dvd_mul_left p hp_q))

/-- An irreducible element not dividing `Q` is coprime to `Q`. -/
lemma coprime_of_irred_not_dvd {R : Type*} [CommRing R] [IsDomain R] {G Q : R}
    (hG : Irreducible G) (hnd : ¬ G ∣ Q) : ∀ q : R, q ∣ G → q ∣ Q → IsUnit q := by
  intro q hqG hqQ
  obtain ⟨u, hu⟩ := hqG
  rcases hG.isUnit_or_isUnit hu with h | h
  · exact h
  · exfalso; apply hnd
    obtain ⟨v, hv⟩ := h.exists_right_inv
    exact dvd_trans (⟨v, by rw [hu, mul_assoc, hv, mul_one]⟩ : G ∣ q) hqQ

/-- Every irreducible multivariate polynomial over `Polynomial F` of positive degree in some
variable `i` is primitive over `Polynomial F`. -/
lemma isPrimitive_of_irred_pos_deg {F σ : Type*} [Field F] [DecidableEq σ] (i : σ)
    {G : MvPolynomial σ (Polynomial F)} (hG : Irreducible G) (hpos : 0 < degreeOf i G) :
    ∀ c : Polynomial F, C c ∣ G → IsUnit c := by
  intro c hc
  by_contra hnu
  have hc_nu : ¬ IsUnit (C c : MvPolynomial σ (Polynomial F)) := fun hu =>
    hnu (by
      have := hu.map (eval (fun _ => (0 : Polynomial F)))
      simpa using this)
  obtain ⟨u, hu⟩ := hc
  rcases hG.isUnit_or_isUnit hu with h1 | h2
  · exact hc_nu h1
  · have hdeg0 : degreeOf i u = 0 := by
      obtain ⟨v, hv⟩ := h2.exists_right_inv
      have h0 := degreeOf_mul_eq_of_ne_zero i h2.ne_zero
        (show v ≠ 0 from fun hz => by rw [hz, mul_zero] at hv; exact zero_ne_one hv)
      rw [hv, degreeOf_one] at h0; omega
    have hG_deg0 : degreeOf i G = 0 := by
      rw [hu, degreeOf_mul_eq_of_ne_zero i
        (fun hz => hnu (by
          rw [show c = 0 by simpa [coeff_C] using congrArg (fun p => p.coeff 0) hz] at hu
          simp [hu] at hG))
        h2.ne_zero, hdeg0, add_zero]
      simp [degreeOf_C]
    omega

/-- The product of primitive multivariate polynomials over `Polynomial F` is primitive. -/
lemma isPrimitive_mul {F σ : Type*} [Field F]
    {f g : MvPolynomial σ (Polynomial F)}
    (hf : ∀ c : Polynomial F, C c ∣ f → IsUnit c)
    (hg : ∀ c : Polynomial F, C c ∣ g → IsUnit c) :
    ∀ c : Polynomial F, C c ∣ f * g → IsUnit c := by
  intro c hc
  by_contra hnu
  have hc_ne : c ≠ 0 := fun h0 => by
    rw [h0, map_zero, zero_dvd_iff] at hc
    rcases mul_eq_zero.mp hc with h | h
    · exact not_isUnit_zero (hf 0 (by simp [h]))
    · exact not_isUnit_zero (hg 0 (by simp [h]))
  obtain ⟨π, hπ_irr, hπ_c⟩ := exists_irred_dvd hnu hc_ne
  let Iπ : Ideal (Polynomial F) := Ideal.span {π}
  have : Iπ.IsPrime := (Ideal.span_singleton_prime hπ_irr.ne_zero).mpr hπ_irr.prime
  let red : MvPolynomial σ (Polynomial F) →+* MvPolynomial σ (Polynomial F ⧸ Iπ) :=
    MvPolynomial.map (Ideal.Quotient.mk Iπ)
  have hred0 : red f * red g = 0 := by
    rw [← map_mul]
    obtain ⟨u, hu⟩ := (map_dvd C hπ_c).trans hc
    rw [hu, map_mul, map_C]
    have : Ideal.Quotient.mk Iπ π = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
    simp [red, this]
  rcases mul_eq_zero.mp hred0 with hrf | hrg
  · exact hπ_irr.not_isUnit (hf π (mv_C_dvd_of_red_eq_zero f hrf))
  · exact hπ_irr.not_isUnit (hg π (mv_C_dvd_of_red_eq_zero g hrg))

lemma isPrimitive_prod {F σ α : Type*} [Field F] (s : Finset α)
    (f : α → MvPolynomial σ (Polynomial F))
    (hf : ∀ a ∈ s, ∀ c : Polynomial F, C c ∣ f a → IsUnit c) :
    ∀ c : Polynomial F, C c ∣ ∏ a ∈ s, f a → IsUnit c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro c hc
    have := hc.trans (by simp : (∏ a ∈ (∅ : Finset α), f a) ∣ 1)
    have hu := isUnit_of_dvd_one this
    simpa using hu.map (eval fun _ => (0 : Polynomial F))
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact isPrimitive_mul (hf a (mem_insert_self a s))
      (ih fun b hb => hf b (mem_insert_of_mem hb))

/-- Every squarefree polynomial whose irreducible factors all have positive `i`-degree
`< ringChar` is coprime to `pderiv i R`. -/
lemma coprime_pderiv_of_squarefree {K σ : Type*} [Field K] [DecidableEq σ] (i : σ)
    {R : MvPolynomial σ K} (hsq : Squarefree R)
    (hpos_fac : ∀ g : MvPolynomial σ K, Irreducible g → g ∣ R → 0 < degreeOf i g)
    (hchar : ∀ g : MvPolynomial σ K, g ∣ R → 0 < degreeOf i g → (degreeOf i g : K) ≠ 0) :
    ∀ q : MvPolynomial σ K, q ∣ R → q ∣ pderiv i R → IsUnit q := by
  intro q hqR hqd
  by_contra hnu
  obtain ⟨g, hg_irr, hg_q⟩ :=
    exists_irred_dvd hnu (fun h0 => hsq.ne_zero (zero_dvd_iff.mp (h0 ▸ hqR)))
  have hgR : g ∣ R := hg_q.trans hqR
  have hgd : g ∣ pderiv i R := hg_q.trans hqd
  obtain ⟨R', hR'⟩ := hg_q.trans hqR
  have hng : ¬ g ∣ R' := fun h => hg_irr.not_isUnit (hsq g (hR' ▸ mul_dvd_mul_left g h))
  rw [hR', pderiv_mul] at hgd
  have hg_dg : g ∣ pderiv i g :=
    (hg_irr.prime.dvd_or_dvd ((dvd_add_left (dvd_mul_right g _)).mp hgd)).resolve_right hng
  have hpos : 0 < degreeOf i g := hpos_fac g hg_irr hgR
  have hsupp_ne : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg_irr.ne_zero
  obtain ⟨e, he, hdeg⟩ := Finset.exists_mem_eq_sup g.support hsupp_ne (fun m => m i)
  rw [← MvPolynomial.degreeOf_eq_sup] at hdeg
  have hpd_ne : pderiv i g ≠ 0 := fun h0 => by
    have hc := congrArg (fun p => p.coeff (e - Finsupp.single i 1)) h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_pderiv] at hc
    have he_sub : e - Finsupp.single i 1 + Finsupp.single i 1 = e := by
      ext j; by_cases hj : j = i
      · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hj]
    have hnat : (e - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = degreeOf i g := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    have hcast : ((e - Finsupp.single i 1 : σ →₀ ℕ) i : K) + 1 = (degreeOf i g : K) := by
      rw [← hnat, Nat.cast_add, Nat.cast_one]
    rw [he_sub, hcast, mul_comm] at hc
    exact mul_ne_zero (hchar g hgR hpos) (mem_support_iff.mp he) hc
  have hlt : degreeOf i (pderiv i g) < degreeOf i g := by
    rw [degreeOf_lt_iff hpos]
    intro e' he'
    rw [mem_support_iff, coeff_pderiv] at he'
    have hm : e' + Finsupp.single i 1 ∈ g.support :=
      mem_support_iff.mpr fun h0 => he' (by simp [h0])
    have hle : (e' + Finsupp.single i 1 : σ →₀ ℕ) i ≤ degreeOf i g := by
      rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun m => m i) hm
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  obtain ⟨u, hu⟩ := hg_dg
  have hu_ne : u ≠ 0 := fun h0 => hpd_ne (by rw [hu, h0, mul_zero])
  have hge : degreeOf i g ≤ degreeOf i (pderiv i g) := by
    rw [hu, degreeOf_mul_eq_of_ne_zero i hg_irr.ne_zero hu_ne]; omega
  omega

/-! ## 5. Bridges `fromPolyMv`, `dropTop`, `iterPDeriv` -/

def fromPolyMv {F : Type*} [Field F] {d : ℕ} :
    MvPolynomial (Fin (d + 1)) (Polynomial F) →+* DifferentialPolynomial F d :=
  eval₂Hom (Polynomial.eval₂RingHom C (X none)) (fun i => X (some i))

lemma fromPolyMv_toPolyMv {F : Type} [Field F] (Q : DifferentialPolynomial F 3) :
    fromPolyMv (toPolyMv Q) = Q := by
  change (fromPolyMv.comp toPolyMv) Q = Q
  suffices h : fromPolyMv.comp toPolyMv = RingHom.id _ by
    simpa [RingHom.comp_apply] using congrArg (fun φ => φ Q) h
  apply MvPolynomial.ringHom_ext
  · intro a; simp [fromPolyMv, toPolyMv]
  · rintro (_ | i) <;> simp [fromPolyMv, toPolyMv]

lemma fromPolyMv_injective {F : Type*} [Field F] {d : ℕ} :
    Function.Injective (fromPolyMv (F := F) (d := d)) := by
  let invH : DifferentialPolynomial F d →+* MvPolynomial (Fin (d + 1)) (Polynomial F) :=
    eval₂Hom (C.comp Polynomial.C) fun v => match v with
      | none => C Polynomial.X
      | some i => X i
  have hleft : invH.comp fromPolyMv = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [fromPolyMv, invH, map_mul, map_pow]
    · intro i; simp [fromPolyMv, invH]
  exact Function.LeftInverse.injective fun p => by
    simpa [RingHom.comp_apply] using congrArg (fun φ => φ p) hleft

lemma eval_poly_weight_zero {F : Type*} [Field F] {d : ℕ} (wt : JetVariable d → ℕ)
    (hwt_none : wt none = 0) (q : Polynomial F) :
    ∀ m ∈ (Polynomial.eval₂RingHom C (X none) q : DifferentialPolynomial F d).support,
      Finsupp.weight wt m = 0 := by
  induction q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 =>
    intro m hm
    rw [map_add] at hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact h1 m h
    · exact h2 m h
  | monomial k a =>
    intro m hm
    rw [← Polynomial.C_mul_X_pow_eq_monomial] at hm
    simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X] at hm
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := mem_add.mp (support_mul _ _ hm)
    rw [map_add, mem_singleton.mp (support_C_subset hm1), map_zero, zero_add]
    rw [MvPolynomial.X_pow_eq_monomial] at hm2
    rw [mem_singleton.mp (support_monomial_subset hm2)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index, hwt_none]

lemma weight_fromPolyMv_le {F : Type*} [Field F] {d B : ℕ} (wt : JetVariable d → ℕ)
    (hwt_none : wt none = 0) {H : MvPolynomial (Fin (d + 1)) (Polynomial F)}
    (hH : ∀ e ∈ H.support, ∑ i : Fin (d + 1), wt (some i) * e i ≤ B) :
    (fromPolyMv H).weightedTotalDegree wt ≤ B := by
  rw [H.as_sum, map_sum]
  apply Finset.sup_le
  intro u hu
  obtain ⟨e, he, hu'⟩ := mem_biUnion.mp (support_sum hu)
  rw [monomial_eq, map_mul, map_finsuppProd] at hu'
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := mem_add.mp (support_mul _ _ hu')
  rw [map_add, eval_poly_weight_zero wt hwt_none (H.coeff e) m1 (by simpa [fromPolyMv] using hm1),
    zero_add]
  have hprod :
      e.prod (fun i k => fromPolyMv (X i ^ k : MvPolynomial (Fin (d + 1)) (Polynomial F))) =
      monomial (Finsupp.equivFunOnFinite.symm fun v => match v with
        | none => 0
        | some i => e i) 1 := by
    rw [Finsupp.prod_fintype _ _ (by simp), monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (by simp), Fintype.prod_option]
    simp [fromPolyMv]
  rw [hprod] at hm2
  rw [mem_singleton.mp (support_monomial_subset hm2),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
  simpa [hwt_none, smul_eq_mul, mul_comm] using hH e he

lemma jetTotalDegree_fromPolyMv_le {F : Type*} [Field F] {d ν : ℕ}
    {H : MvPolynomial (Fin (d + 1)) (Polynomial F)}
    (hH : ∀ e ∈ H.support, ∑ i, e i ≤ ν) :
    jetTotalDegree (fromPolyMv H) ≤ ν :=
  weight_fromPolyMv_le jetDegreeWeight rfl fun e he => by
    simpa [jetDegreeWeight] using hH e he

lemma indexWeight_fromPolyMv_le {F : Type*} [Field F] {d W : ℕ}
    {H : MvPolynomial (Fin (d + 1)) (Polynomial F)}
    (hH : ∀ e ∈ H.support, ∑ i : Fin (d + 1), i.val * e i ≤ W) :
    (fromPolyMv H).weightedTotalDegree (indexWeight (d + 1)) ≤ W :=
  weight_fromPolyMv_le (indexWeight (d + 1)) rfl fun e he => by
    simpa [indexWeight] using hH e he

lemma eval_jetPoint_eq_spec {F : Type*} [Field F] {d : ℕ}
    (H : MvPolynomial (Fin (d + 1)) (Polynomial F)) (P : Polynomial F) :
    eval (jetPoint d (algebraMap (Polynomial F) (RatFunc F)) P)
      (MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) H) =
      algebraMap (Polynomial F) (RatFunc F) (differentialSpecialization (fromPolyMv H) P) := by
  let θ := algebraMap (Polynomial F) (RatFunc F)
  change (eval (jetPoint d θ P)).comp (MvPolynomial.map θ) H =
    (θ.comp ((differentialSpecializationHom P).toRingHom.comp fromPolyMv)) H
  congr 1; apply MvPolynomial.ringHom_ext
  · intro p
    simp only [RingHom.comp_apply, map_C, eval_C, fromPolyMv, eval₂Hom_C]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [differentialSpecializationHom]
  · intro i
    simp [RingHom.comp_apply, fromPolyMv, jetPoint, differentialSpecializationHom]

/-- Drop top jet variable `Y_{d+1}` from a polynomial of degree 0 in `Y_{d+1}`. -/
def dropTop {F : Type*} [Field F] {d : ℕ} :
    DifferentialPolynomial F (d + 1) →+* DifferentialPolynomial F d :=
  eval₂Hom C (fun v => match v with
    | none => X none
    | some i => if h : i.val < d + 1 then X (some ⟨i.val, h⟩) else 0)

lemma dropTop_spec {F : Type*} [Field F] {d : ℕ} {Q : DifferentialPolynomial F (d + 1)}
    (hd : jetDegree Q (Fin.last (d + 1)) = 0) (P : Polynomial F) :
    differentialSpecialization (dropTop Q) P = differentialSpecialization Q P := by
  have hdrop_sum : dropTop Q = ∑ e ∈ Q.support, dropTop (monomial e (Q.coeff e)) := by
    conv_lhs => rw [Q.as_sum]
    exact map_sum dropTop _ _
  have hQ_sum : Q = ∑ e ∈ Q.support, monomial e (Q.coeff e) := Q.as_sum
  unfold differentialSpecialization
  rw [hdrop_sum, map_sum]
  conv_rhs => rw [hQ_sum, map_sum]
  refine sum_congr rfl fun e he => ?_
  have hlast : e (some (Fin.last (d + 1))) = 0 := by
    have := degreeOf_le_iff.mp hd.le e he; simpa [jetDegree] using this
  rw [monomial_eq, map_mul, map_mul, map_mul, map_finsuppProd, map_finsuppProd, map_finsuppProd]
  congr 1
  · simp [dropTop]
  · refine prod_congr rfl fun v hv => ?_
    cases v with
    | none => simp only [dropTop, map_pow, eval₂Hom_X', differentialSpecializationHom, aeval_X]
    | some i =>
      by_cases hi : i.val < d + 1
      · simp only [dropTop, map_pow, eval₂Hom_X', dite_eq_left hi, differentialSpecializationHom,
          aeval_X]
      · have heq : i = Fin.last (d + 1) := by
          apply Fin.ext; simp only [Fin.val_last]; have := i.isLt; omega
        subst heq; simp [hlast] at hv

/-- Differentiate `Q` `r` times with respect to jet variable `i`. -/
def iterPDeriv {F : Type*} [Field F] {d : ℕ} (i : JetVariable d) :
    ℕ → DifferentialPolynomial F d → DifferentialPolynomial F d
  | 0, Q => Q
  | r + 1, Q => pderiv i (iterPDeriv i r Q)

lemma leibniz_spec_zero {F : Type*} [Field F] {d : ℕ} (i : JetVariable d)
    (G : DifferentialPolynomial F d) (P : Polynomial F)
    (hGP : differentialSpecialization G P = 0) :
    ∀ (r : ℕ) (QG : DifferentialPolynomial F d),
      differentialSpecialization (iterPDeriv i r (G ^ r * QG)) P =
        (r.factorial : Polynomial F) * (differentialSpecialization (pderiv i G) P) ^ r *
          differentialSpecialization QG P := by
  intro r QG
  have hstep : ∀ (k : ℕ) (R : DifferentialPolynomial F d) (m : ℕ),
      ∃ T : DifferentialPolynomial F d,
        iterPDeriv i k (G ^ (m + k) * R) =
          C ((Nat.descFactorial (m + k) k : ℕ) : F) * G ^ m * (pderiv i G) ^ k * R +
            G ^ (m + 1) * T := by
    intro k; induction k with
    | zero => intro R m; exact ⟨0, by simp [iterPDeriv]⟩
    | succ k ihk =>
      intro R m
      rw [show m + (k + 1) = (m + 1) + k by omega]
      obtain ⟨T, hT⟩ := ihk R (m + 1)
      refine ⟨C ((Nat.descFactorial (m + 1 + k) k : ℕ) : F) *
          (C (k : F) * (pderiv i G) ^ (k - 1) * pderiv i (pderiv i G) * R +
            (pderiv i G) ^ k * pderiv i R) +
          C ((m + 2 : ℕ) : F) * pderiv i G * T + G * pderiv i T, ?_⟩
      rw [iterPDeriv, hT, map_add, pderiv_mul, pderiv_mul, pderiv_mul, pderiv_C, zero_mul,
        zero_add, pderiv_pow, pderiv_pow, pderiv_mul, pderiv_pow]
      have hdf : Nat.descFactorial (m + 1 + k) (k + 1) =
          Nat.descFactorial (m + 1 + k) k * (m + 1) := by
        rw [Nat.descFactorial_succ, show m + 1 + k - k = m + 1 by omega, mul_comm]
      rw [hdf, Nat.cast_mul, map_mul]
      cases k with
      | zero =>
        simp only [zero_add, pow_zero, pow_one, mul_one, one_mul, Nat.cast_zero, map_zero,
          zero_mul, Nat.cast_one, add_zero, Nat.descFactorial_zero, Nat.add_sub_cancel,
          Nat.cast_add, map_add, map_one, map_natCast]
        push_cast; rw [pow_succ G m]; ring
      | succ k' =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
        rw [pow_succ (pderiv i G) k', pow_succ G m]
        ring
  obtain ⟨T, hT⟩ := hstep r QG 0
  cases r with
  | zero => simp [iterPDeriv]
  | succ r' =>
    simp only [zero_add, Nat.descFactorial_self, pow_zero, mul_one, pow_one] at hT
    unfold differentialSpecialization
    rw [hT, map_add, map_mul, map_mul, map_mul, map_pow,
      show (differentialSpecializationHom P) G = differentialSpecialization G P from rfl,
      hGP, zero_mul, add_zero]
    congr 1; congr 1
    simp [differentialSpecializationHom]

lemma fromPolyMv_pderiv {F : Type*} [Field F] {d : ℕ} (i : Fin (d + 1))
    (p : MvPolynomial (Fin (d + 1)) (Polynomial F)) :
    fromPolyMv (pderiv i p) = pderiv (some i) (fromPolyMv p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C, map_zero, fromPolyMv, eval₂Hom_C]
    symm
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, map_add]
      exact (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [pderiv_X_of_ne (Option.some_ne_none i).symm]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, pderiv_mul]
    simp only [fromPolyMv, eval₂Hom_X']
    by_cases hji : j = i
    · subst hji; rw [pderiv_X_self, pderiv_X_self, map_one]
    · rw [pderiv_X_of_ne hji, pderiv_X_of_ne (fun h => hji (Option.some.inj h)), map_zero]

lemma fromPolyMv_mixed_replicate {F : Type*} [Field F] {d : ℕ} (i : Fin (d + 1)) :
    ∀ (r : ℕ) (H : MvPolynomial (Fin (d + 1)) (Polynomial F)),
      mixed (List.replicate r i.val) (rename (Fin.val : Fin (d + 1) → ℕ) H) =
        rename (Fin.val : Fin (d + 1) → ℕ) ((pderiv i)^[r] H) := by
  intro r
  have hpd_ren : ∀ p : MvPolynomial (Fin (d + 1)) (Polynomial F),
      pderiv i.val (rename (Fin.val : Fin (d + 1) → ℕ) p) =
        rename (Fin.val : Fin (d + 1) → ℕ) (pderiv i p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ha]
      congr 1; congr 1
      by_cases hj : j = i
      · subst hj; simp
      · simp [pderiv_X_of_ne hj, pderiv_X_of_ne (fun h => hj (Fin.ext h))]
  induction r with
  | zero => intro H; simp [mixed]
  | succ r ih =>
    intro H; rw [List.replicate_succ, mixed, hpd_ren, ih, Function.iterate_succ_apply]

lemma eval_jets_eq_spec {F : Type*} [Field F] {d : ℕ}
    (p : MvPolynomial (Fin (d + 1)) (Polynomial F)) (P : Polynomial F) :
    eval (jets d P) (rename (Fin.val : Fin (d + 1) → ℕ) p) =
      differentialSpecialization (fromPolyMv p) P := by
  have hhom : (eval (jets d P)).comp (rename (Fin.val : Fin (d + 1) → ℕ)).toRingHom =
      (differentialSpecializationHom P).toRingHom.comp fromPolyMv := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, eval_C,
        fromPolyMv, eval₂Hom_C]
      induction q using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [map_add, map_add]; exact congrArg₂ (· + ·) ha hb
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
          differentialSpecializationHom, aeval_C, aeval_X, Polynomial.algebraMap_eq]
    · intro j
      have hle : j.val ≤ d := Nat.lt_succ_iff.mp j.isLt
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rename_X, eval_X, fromPolyMv, eval₂Hom_X',
        jets, ite_eq_left hle, differentialSpecializationHom, aeval_X]
  exact congrArg (fun φ => φ p) hhom

lemma iterPDeriv_pderiv_comm {F : Type*} [Field F] {d : ℕ} (i : JetVariable d) :
    ∀ (k : ℕ) (Q : DifferentialPolynomial F d),
      iterPDeriv i k (pderiv i Q) = pderiv i (iterPDeriv i k Q)
  | 0, _ => rfl
  | k + 1, Q => by simp only [iterPDeriv, iterPDeriv_pderiv_comm i k Q]

lemma spec_zero_of_mixed_zero {F : Type*} [Field F] {d : ℕ}
    (Q : MvPolynomial (Fin (d + 1)) (Polynomial F)) (P : Polynomial F) (r : ℕ)
    (hzero : eval (jets d P)
      (mixed (List.replicate r d) (rename (Fin.val : Fin (d + 1) → ℕ) Q)) = 0) :
    differentialSpecialization (iterPDeriv (some (Fin.last d)) r (fromPolyMv Q)) P = 0 := by
  have hiter_from : ∀ (k : ℕ) (p : MvPolynomial (Fin (d + 1)) (Polynomial F)),
      fromPolyMv ((pderiv (Fin.last d))^[k] p) =
        iterPDeriv (some (Fin.last d)) k (fromPolyMv p) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ihk =>
      intro p
      rw [Function.iterate_succ_apply, ihk, fromPolyMv_pderiv, iterPDeriv_pderiv_comm]; rfl
  rw [show List.replicate r d = List.replicate r (Fin.last d).val from rfl,
    fromPolyMv_mixed_replicate (Fin.last d) r Q, eval_jets_eq_spec, hiter_from] at hzero
  exact hzero

end
end ProximityGap.FrobeniusListAlg
