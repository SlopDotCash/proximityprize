/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module

/-! # Normal S₂ property, Herbrand quotients, and intersection associativity

Elementary commutative algebra for normal surfaces (zero schemes, zero Chow rings, zero
homological algebra):

1. **Normal `S₂` property (`isDiscreteValuationRing_atPrime_of_mem_associatedPrimes`)**:
   In any Noetherian integrally closed domain `A`, every associated prime `p` of `A ⧸ (v)`
   (`v ≠ 0`) has `IsDiscreteValuationRing (Localization.AtPrime p)` and lies in
   `(Ideal.span {v}).minimalPrimes`. Consequently, any `h : A` outside all minimal primes of `(v)`
   is a non-zero-divisor on `A ⧸ (v)`.
2. **Herbrand quotient (`herbrand`)**:
   For a `k`-linear endomorphism `φ : M →ₗ[k] M`, `χ(φ) = dim_k (M / im φ) - dim_k (ker φ)` is
   additive on short exact sequences (by the explicit 6-term Snake Lemma) and vanishes on
   finite-dimensional `k`-vector spaces.
3. **Multiplicity associativity (`finrank_quotient_pair_eq_sum_minimalPrimes`)**:
   By prime-filtration induction (`IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime`),
   for a Noetherian integrally closed domain `A` that is a `k`-algebra, `v ≠ 0`, and `h ∈ A` such
   that `h` lies in no minimal prime `q` of `(v)`, `A ⧸ (q ⊔ (h))` is finite-dimensional for every
   such `q`, and `A ⧸ p` is finite-dimensional for every non-minimal prime `p ∋ v`:
   `A ⧸ (v, h)` is finite-dimensional and
   `dim_k (A ⧸ (v, h)) = ∑ q ∈ Min(v), ord_q(v) · dim_k (A ⧸ (q ⊔ (h)))`,
   where `ord_q(v) = dvrOrd q v` is the length of `(A ⧸ (v))_q`.
   `finrank_quotient_pair_symm` only records the trivial identity `(v, h) = (h, v)`; the formula
   itself is not proved symmetric in `v` and `h`.

Everything here is general commutative algebra: nothing in this file refers to Reed–Solomon
codes, `mcaError`, or list sizes.
-/

set_option autoImplicit false
noncomputable section

open Ideal Module Finset

namespace ArkLib.ProximityGap.Frontier.NormalSurfaceIntersection

/-! ### Section 1: Normal `S₂` property for Noetherian integrally closed domains -/

section NormalS2

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]

/-- In a Noetherian integrally closed domain `A`, every associated prime `p` of `A ⧸ (v)`
(`v ≠ 0`) yields a discrete valuation ring `Localization.AtPrime p`. -/
theorem isDiscreteValuationRing_atPrime_of_mem_associatedPrimes
    {v : A} (hv : v ≠ 0) {p : Ideal A}
    (hp : p ∈ associatedPrimes A (A ⧸ Ideal.span {v})) :
    have : p.IsPrime := hp.1
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  have hp_prime : p.IsPrime := hp.1
  let R := Localization.AtPrime p
  let f : A →+* R := algebraMap A R
  have hR_ic : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization R p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hf_inj : Function.Injective f :=
    IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
  -- Unpack `p = colon ⊥ {xbar}` via `isAssociatedPrime_iff`.
  obtain ⟨_, xbar, hxbar⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp hp)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  have hmem_p_iff : ∀ a : A, a ∈ p ↔ a * x ∈ Ideal.span {v} := by
    intro a
    rw [hxbar, Submodule.mem_colon_singleton, Submodule.mem_bot]
    show Ideal.Quotient.mk (Ideal.span {v}) (a * x) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
  have hv_mem : v ∈ p := (hmem_p_iff v).mpr (Ideal.mul_mem_right x _ (Ideal.subset_span rfl))
  have hvR_ne : f v ≠ 0 := by
    intro h0; exact hv (hf_inj (h0.trans (map_zero f).symm))
  have hvR_mem : f v ∈ IsLocalRing.maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem f hv_mem
  have hnot_field : ¬ IsField R := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    intro hbot
    rw [hbot, Ideal.mem_bot] at hvR_mem
    exact hvR_ne hvR_mem
  -- `f x ∉ Ideal.span {f v}` in `R`.
  have hxR_not_mem : f x ∉ Ideal.span {f v} := by
    intro hmem
    rw [Ideal.mem_span_singleton'] at hmem
    obtain ⟨r, hr⟩ := hmem
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl r
    have hmul : f (s * x) = f (a * v) := by
      have h1 : f s * f x = f s * (r * f v) := by rw [hr]
      have h2 : f s * (r * f v) = (r * f s) * f v := by ring
      rw [map_mul, map_mul, h1, h2, hs]
    have hsx : (s : A) * x ∈ Ideal.span {v} := by
      rw [hf_inj hmul]
      exact Ideal.mul_mem_left _ a (Ideal.subset_span rfl)
    exact s.2 ((hmem_p_iff s).mpr hsx)
  -- For every `m ∈ maximalIdeal R`, `m * f x ∈ Ideal.span {f v}`.
  have hm_mul : ∀ m ∈ IsLocalRing.maximalIdeal R, ∃ k : R, k * f v = m * f x := by
    intro m hm
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl m
    have ha_mem : a ∈ p := by
      have hms : m * f s ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_right _ _ hm
      rw [hs] at hms
      have hcomap : a ∈ (IsLocalRing.maximalIdeal R).comap f := hms
      rw [← Localization.AtPrime.map_eq_maximalIdeal] at hcomap
      exact (IsLocalization.under_map_of_isPrime_disjoint p.primeCompl R hp_prime
          (Set.disjoint_left.mpr fun t ht htp => ht htp)).le hcomap
    have hax : a * x ∈ Ideal.span {v} := (hmem_p_iff a).mp ha_mem
    rw [Ideal.mem_span_singleton'] at hax
    obtain ⟨c, hc⟩ := hax
    obtain ⟨u, hu⟩ := IsLocalization.map_units R s
    refine ⟨f c * (u⁻¹ : Rˣ), ?_⟩
    have h1 : f c * f v = f a * f x := by rw [← map_mul, ← map_mul, hc]
    have h2 : m = f a * (u⁻¹ : Rˣ) := by
      apply mul_right_cancel₀ (hu ▸ u.ne_zero)
      rw [mul_assoc, ← hu, Units.inv_mul, mul_one, hu]
      exact hs
    calc
      (f c * (u⁻¹ : Rˣ)) * f v = (f c * f v) * (u⁻¹ : Rˣ) := by ring
      _ = (f a * f x) * (u⁻¹ : Rˣ) := by rw [h1]
      _ = (f a * (u⁻¹ : Rˣ)) * f x := by ring
      _ = m * f x := by rw [h2]
  -- Determinant trick in `K = FractionRing R` on `z = f x / f v`.
  let K := FractionRing R
  let z : K := algebraMap R K (f x) / algebraMap R K (f v)
  let M : Submodule R K := Submodule.map (Algebra.linearMap R K) (IsLocalRing.maximalIdeal R)
  have hvK_ne : algebraMap R K (f v) ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hvR_ne
  refine ((IsDiscreteValuationRing.TFAE R hnot_field).out 1 5).mpr ?_
  by_cases hz : ∀ y ∈ M, z * y ∈ M
  · have hM_ne : M ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨algebraMap R K (f v), ⟨f v, hvR_mem, rfl⟩, hvK_ne⟩
    have hM_fg : M.FG := Submodule.FG.map _ (IsNoetherian.noetherian _)
    have hint : IsIntegral R z := isIntegral_of_smul_mem_submodule M hM_ne hM_fg z hz
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    exfalso
    apply hxR_not_mem
    rw [Ideal.mem_span_singleton']
    refine ⟨y, IsFractionRing.injective R K ?_⟩
    rw [map_mul, hy, div_mul_cancel₀ _ hvK_ne]
  · have htop :
        (M.map (DistribSMul.toLinearMap R K z)).comap (Algebra.linearMap R K) = ⊤ := by
      by_contra hne
      apply hz
      rintro y ⟨m, hm, rfl⟩
      obtain ⟨k, hk⟩ := hm_mul m hm
      have hzk : z * algebraMap R K m = algebraMap R K k := by
        rw [show z * algebraMap R K m = (algebraMap R K (f x) * algebraMap R K m) /
              algebraMap R K (f v) by ring,
          ← map_mul, mul_comm (f x) m, ← hk, map_mul, mul_div_cancel_right₀ _ hvK_ne]
      have hk_mem : k ∈ IsLocalRing.maximalIdeal R := by
        apply IsLocalRing.le_maximalIdeal hne
        rw [Submodule.mem_comap]
        exact ⟨algebraMap R K m, ⟨m, hm, rfl⟩, hzk⟩
      exact ⟨k, hk_mem, hzk.symm⟩
    rw [Ideal.eq_top_iff_one, Submodule.mem_comap] at htop
    obtain ⟨_, ⟨y, hy_mem, rfl⟩, hy_eq⟩ := htop
    change z * algebraMap R K y = algebraMap R K 1 at hy_eq
    rw [map_one] at hy_eq
    have hxy_eq : f x * y = f v := by
      apply IsFractionRing.injective R K
      rw [map_mul]
      have h1 : (algebraMap R K (f x) * algebraMap R K y) / algebraMap R K (f v) = 1 := by
        simpa [z, div_mul_eq_mul_div] using hy_eq
      exact (div_eq_one_iff_eq hvK_ne).mp h1
    refine ⟨⟨y, ?_⟩⟩
    apply le_antisymm
    · intro m hm
      obtain ⟨k, hk⟩ := hm_mul m hm
      rw [Ideal.mem_span_singleton']
      refine ⟨k, ?_⟩
      have hfx_ne : f x ≠ 0 := fun h0 => hxR_not_mem (h0 ▸ zero_mem _)
      apply mul_right_cancel₀ hfx_ne
      calc
        (k * y) * f x = k * (f x * y) := by ring
        _ = k * f v := by rw [hxy_eq]
        _ = m * f x := hk
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hy_mem

/-- Every associated prime of `A ⧸ (v)` (`v ≠ 0`) in a Noetherian integrally closed domain `A`
is a minimal prime over `(v)`. -/
theorem mem_minimalPrimes_of_mem_associatedPrimes
    {v : A} (hv : v ≠ 0) {p : Ideal A}
    (hp : p ∈ associatedPrimes A (A ⧸ Ideal.span {v})) :
    p ∈ (Ideal.span {v}).minimalPrimes := by
  have hp_prime : p.IsPrime := hp.1
  have hDVR : IsDiscreteValuationRing (Localization.AtPrime p) :=
    isDiscreteValuationRing_atPrime_of_mem_associatedPrimes hv hp
  have hv_mem : v ∈ p := by
    obtain ⟨_, xbar, hxbar⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp hp)
    rw [hxbar, Submodule.mem_colon_singleton, Submodule.mem_bot]
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    show Ideal.Quotient.mk (Ideal.span {v}) (v * x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right x _ (Ideal.subset_span rfl)
  refine ⟨⟨hp_prime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)⟩, ?_⟩
  rintro q ⟨hq_prime, hv_q⟩ hqp
  have hdisj : Disjoint (p.primeCompl : Set A) (q : Set A) :=
    Set.disjoint_left.mpr fun a ha haq => ha (hqp haq)
  have hq_map_prime : (q.map (algebraMap A (Localization.AtPrime p))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p) q hq_prime hdisj
  have hq_map_ne_bot : q.map (algebraMap A (Localization.AtPrime p)) ≠ ⊥ := by
    intro hbot
    have hv_in : algebraMap A (Localization.AtPrime p) v ∈
        q.map (algebraMap A (Localization.AtPrime p)) :=
      Ideal.mem_map_of_mem _ (Ideal.span_le.mp hv_q (Set.mem_singleton v))
    rw [hbot, Ideal.mem_bot] at hv_in
    exact hv (IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
      (hv_in.trans (map_zero _).symm))
  have huniq := ((IsDiscreteValuationRing.TFAE (Localization.AtPrime p)
    (IsDiscreteValuationRing.not_isField _)).out 1 4).mp hDVR
  have hmax_ne : IsLocalRing.maximalIdeal (Localization.AtPrime p) ≠ ⊥ :=
    (IsLocalRing.isField_iff_maximalIdeal_eq).not.mp (IsDiscreteValuationRing.not_isField _)
  have hmax_eq : q.map (algebraMap A (Localization.AtPrime p)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
    huniq.2.unique ⟨hq_map_ne_bot, hq_map_prime⟩ ⟨hmax_ne, inferInstance⟩
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at hmax_eq
  have hcomap := congrArg (Ideal.comap (algebraMap A (Localization.AtPrime p))) hmax_eq
  have e1 := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl
    (Localization.AtPrime p) hq_prime hdisj
  have e2 := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl
    (Localization.AtPrime p) hp_prime (Set.disjoint_left.mpr fun a ha hap => ha hap)
  rw [Ideal.under_def] at e1 e2
  rw [e1, e2] at hcomap
  exact hcomap.ge

/-- Every minimal prime `q` over `(v)` in a Noetherian integrally closed domain `A`
is an associated prime of `A ⧸ (v)`. -/
theorem mem_associatedPrimes_of_mem_minimalPrimes
    {v : A} {q : Ideal A} (hq : q ∈ (Ideal.span {v}).minimalPrimes) :
    q ∈ associatedPrimes A (A ⧸ Ideal.span {v}) := by
  have hann : Module.annihilator A (A ⧸ Ideal.span {v}) = Ideal.span {v} := by
    ext a
    rw [Module.mem_annihilator]
    constructor
    · intro ha
      have h1 := ha (Ideal.Quotient.mk (Ideal.span {v}) 1)
      change a • Ideal.Quotient.mk (Ideal.span {v}) 1 = 0 at h1
      rw [Algebra.smul_def] at h1
      change Ideal.Quotient.mk (Ideal.span {v}) a * Ideal.Quotient.mk (Ideal.span {v}) 1 = 0 at h1
      rw [map_one, mul_one, Ideal.Quotient.eq_zero_iff_mem] at h1
      exact h1
    · intro ha x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change a • Ideal.Quotient.mk (Ideal.span {v}) r = 0
      rw [Algebra.smul_def]
      change Ideal.Quotient.mk (Ideal.span {v}) a * Ideal.Quotient.mk (Ideal.span {v}) r = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right r _ ha
  rw [← hann] at hq
  exact Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    (R := A) (M := A ⧸ Ideal.span {v}) hq

/-- Every minimal prime `q` over `(v)` (`v ≠ 0`) in a Noetherian integrally closed domain `A`
yields a DVR `Localization.AtPrime q`. -/
theorem isDiscreteValuationRing_atPrime_of_mem_minimalPrimes
    {v : A} (hv : v ≠ 0) {q : Ideal A} (hq : q ∈ (Ideal.span {v}).minimalPrimes) :
    have : q.IsPrime := hq.1.1
    IsDiscreteValuationRing (Localization.AtPrime q) :=
  isDiscreteValuationRing_atPrime_of_mem_associatedPrimes hv
    (mem_associatedPrimes_of_mem_minimalPrimes hq)

/-- If `h : A` does not belong to any minimal prime over `(v)` (`v ≠ 0`) in a Noetherian
integrally closed domain `A`, then multiplication by `h` on `A ⧸ Ideal.span {v}` is injective. -/
theorem smul_injective_quotient_span_of_not_mem_minimalPrimes
    {v h : A} (hv : v ≠ 0) (hh : ∀ q ∈ (Ideal.span {v}).minimalPrimes, h ∉ q) :
    Function.Injective (fun x : A ⧸ Ideal.span {v} => h • x) := by
  intro x y hxy
  by_contra hne
  have hsub : h • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hxy
  have hmem : h ∈ ⋃ p ∈ associatedPrimes A (A ⧸ Ideal.span {v}), (p : Set A) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨x - y, sub_ne_zero.mpr hne, hsub⟩
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨p, hp, hhp⟩ := hmem
  exact hh p (mem_minimalPrimes_of_mem_associatedPrimes hv hp) hhp

end NormalS2

/-! ### Section 2: Herbrand quotient on `k`-vector spaces and the 6-term Snake Lemma -/

section HerbrandQuotient

variable (k : Type*) [Field k]

/-- A `k`-linear endomorphism `φ : M →ₗ[k] M` is Herbrand-finite if both `ker φ` and
`M ⧸ range φ` are finite-dimensional over `k`. -/
def HerbrandFinite {M : Type*} [AddCommGroup M] [Module k M] (φ : M →ₗ[k] M) : Prop :=
  Module.Finite k (LinearMap.ker φ) ∧ Module.Finite k (M ⧸ LinearMap.range φ)

/-- The Herbrand quotient (Euler characteristic) `dim_k (M / im φ) - dim_k (ker φ)` of a
`k`-linear endomorphism `φ : M →ₗ[k] M`. -/
def herbrand {M : Type*} [AddCommGroup M] [Module k M] (φ : M →ₗ[k] M) : ℤ :=
  (Module.finrank k (M ⧸ LinearMap.range φ) : ℤ) - (Module.finrank k (LinearMap.ker φ) : ℤ)

/-- Every endomorphism of a finite-dimensional `k`-vector space has Herbrand quotient `0`. -/
theorem herbrand_eq_zero_of_finite {M : Type*} [AddCommGroup M] [Module k M]
    [Module.Finite k M] (φ : M →ₗ[k] M) :
    HerbrandFinite k φ ∧ herbrand k φ = 0 := by
  have h1 : Module.finrank k (M ⧸ LinearMap.range φ) + Module.finrank k (LinearMap.range φ) =
      Module.finrank k M :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  have h2 : Module.finrank k (LinearMap.range φ) + Module.finrank k (LinearMap.ker φ) =
      Module.finrank k M :=
    LinearMap.finrank_range_add_finrank_ker φ
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  unfold herbrand
  omega

/-- Intertwined linear equivalences preserve Herbrand finiteness and Herbrand quotient. -/
theorem herbrand_eq_of_equiv {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N]
    {φ : M →ₗ[k] M} {ψ : N →ₗ[k] N} (e : M ≃ₗ[k] N)
    (he : ∀ x, e (φ x) = ψ (e x)) :
    (HerbrandFinite k φ ↔ HerbrandFinite k ψ) ∧ herbrand k φ = herbrand k ψ := by
  have eKer : LinearMap.ker φ ≃ₗ[k] LinearMap.ker ψ :=
    { toFun := fun ⟨x, hx⟩ => ⟨e x, by rw [LinearMap.mem_ker, ← he, hx, map_zero]⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by
        rw [LinearMap.mem_ker]
        apply e.injective
        rw [he, e.apply_symm_apply, map_zero]
        exact hy⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y)
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul e c _) }
  have hle₁ : LinearMap.range φ ≤ Submodule.comap e.toLinearMap (LinearMap.range ψ) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, (he x).symm⟩
  have hle₂ : LinearMap.range ψ ≤ Submodule.comap e.symm.toLinearMap (LinearMap.range φ) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨e.symm y, e.injective ?_⟩
    change e (φ (e.symm y)) = e (e.symm (ψ y))
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  have eCok : (M ⧸ LinearMap.range φ) ≃ₗ[k] (N ⧸ LinearMap.range ψ) :=
    LinearEquiv.ofLinear
      (Submodule.mapQ (LinearMap.range φ) (LinearMap.range ψ) e.toLinearMap hle₁)
      (Submodule.mapQ (LinearMap.range ψ) (LinearMap.range φ) e.symm.toLinearMap hle₂)
      (by
        ext y
        change Submodule.Quotient.mk (e (e.symm y)) = Submodule.Quotient.mk y
        rw [e.apply_symm_apply])
      (by
        ext x
        change Submodule.Quotient.mk (e.symm (e x)) = Submodule.Quotient.mk x
        rw [e.symm_apply_apply])
  have hfin : HerbrandFinite k φ ↔ HerbrandFinite k ψ := by
    unfold HerbrandFinite
    exact and_congr
      ⟨fun _ => Module.Finite.equiv eKer, fun _ => Module.Finite.equiv eKer.symm⟩
      ⟨fun _ => Module.Finite.equiv eCok, fun _ => Module.Finite.equiv eCok.symm⟩
  refine ⟨hfin, ?_⟩
  unfold herbrand
  rw [eKer.finrank_eq, eCok.finrank_eq]

/-- Helper for a short exact sequence `0 → A → B → C → 0` of `k`-vector spaces:
if `A` and `C` are finite-dimensional, then so is `B` and `dim B = dim A + dim C`. -/
private theorem finite_and_finrank_add_of_exact
    {A B C : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    [Module.Finite k A] [Module.Finite k C] :
    Module.Finite k B ∧
      Module.finrank k B = Module.finrank k A + Module.finrank k C := by
  have e1 : A ≃ₗ[k] LinearMap.ker g :=
    (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hex)
  have e2 : (B ⧸ LinearMap.ker g) ≃ₗ[k] C := g.quotKerEquivOfSurjective hg
  have : Module.Finite k (LinearMap.ker g) := Module.Finite.equiv e1
  have : Module.Finite k (B ⧸ LinearMap.ker g) := Module.Finite.equiv e2.symm
  have : Module.Finite k B := Module.Finite.of_submodule_quotient (LinearMap.ker g)
  refine ⟨inferInstance, ?_⟩
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker g)
  rw [e2.finrank_eq, ← e1.finrank_eq] at h
  omega

/-- **Snake Lemma Additivity for Herbrand Quotients**:
For a short exact sequence `0 → M₁ →[i] M₂ →[p] M₃ → 0` of `k`-vector spaces intertwining
endomorphisms `φ₁, φ₂, φ₃`, if `φ₁` and `φ₃` are Herbrand-finite, then `φ₂` is Herbrand-finite
and `herbrand k φ₂ = herbrand k φ₁ + herbrand k φ₃`. -/
theorem herbrand_add_of_shortExact
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module k M₁]
    [AddCommGroup M₂] [Module k M₂] [AddCommGroup M₃] [Module k M₃]
    {φ₁ : M₁ →ₗ[k] M₁} {φ₂ : M₂ →ₗ[k] M₂} {φ₃ : M₃ →ₗ[k] M₃}
    (i : M₁ →ₗ[k] M₂) (p : M₂ →ₗ[k] M₃)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (hcomm₁ : ∀ x, i (φ₁ x) = φ₂ (i x))
    (hcomm₂ : ∀ y, p (φ₂ y) = φ₃ (p y))
    (hfin₁ : HerbrandFinite k φ₁) (hfin₃ : HerbrandFinite k φ₃) :
    HerbrandFinite k φ₂ ∧ herbrand k φ₂ = herbrand k φ₁ + herbrand k φ₃ := by
  classical
  have : Module.Finite k (LinearMap.ker φ₁) := hfin₁.1
  have : Module.Finite k (M₁ ⧸ LinearMap.range φ₁) := hfin₁.2
  have : Module.Finite k (LinearMap.ker φ₃) := hfin₃.1
  have : Module.Finite k (M₃ ⧸ LinearMap.range φ₃) := hfin₃.2
  -- 1. `α : ker φ₁ → ker φ₂`
  let α : LinearMap.ker φ₁ →ₗ[k] LinearMap.ker φ₂ :=
    { toFun := fun ⟨x, hx⟩ => ⟨i x, by rw [LinearMap.mem_ker, ← hcomm₁, hx, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add i _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul i c _) }
  have hα_inj : Function.Injective α := fun ⟨x₁, _⟩ ⟨x₂, _⟩ h =>
    Subtype.ext (hi (congrArg Subtype.val h))
  -- 2. `β : ker φ₂ → ker φ₃`
  let β : LinearMap.ker φ₂ →ₗ[k] LinearMap.ker φ₃ :=
    { toFun := fun ⟨y, hy⟩ => ⟨p y, by rw [LinearMap.mem_ker, ← hcomm₂, hy, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add p _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul p c _) }
  have hex_αβ : LinearMap.range α = LinearMap.ker β := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨⟨x, hx⟩, hxy⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change p y = 0
      have hy' : i x = y := congrArg Subtype.val hxy
      rw [← hy']
      exact LinearMap.mem_ker.mp (hex ▸ ⟨x, rfl⟩)
    · intro hpy
      have hmem : y ∈ LinearMap.range i :=
        hex.symm ▸ (LinearMap.mem_ker.mpr (congrArg Subtype.val hpy))
      obtain ⟨x, rfl⟩ := hmem
      have hx : φ₁ x = 0 := hi (by rw [hcomm₁, map_zero]; exact LinearMap.mem_ker.mp hy)
      exact ⟨⟨x, hx⟩, rfl⟩
  -- 3. Connecting homomorphism `δ : ker φ₃ → M₁ ⧸ range φ₁`
  have hlift : ∀ z : LinearMap.ker φ₃, ∃ x : M₁,
      i x = φ₂ (Classical.choose (hp z.1)) := by
    intro z
    have hmem : φ₂ (Classical.choose (hp z.1)) ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, hcomm₂, Classical.choose_spec (hp z.1)]
      exact LinearMap.mem_ker.mp z.2
    rw [← hex] at hmem
    exact hmem
  have hδ_welldef : ∀ (y₁ y₂ : M₂) (x₁ x₂ : M₁), p y₁ = p y₂ → i x₁ = φ₂ y₁ → i x₂ = φ₂ y₂ →
      Submodule.Quotient.mk (p := LinearMap.range φ₁) x₁ =
      Submodule.Quotient.mk (p := LinearMap.range φ₁) x₂ := by
    intro y₁ y₂ x₁ x₂ hpeq h1 h2
    rw [Submodule.Quotient.eq]
    have hsub : y₁ - y₂ ∈ LinearMap.ker p := by rw [LinearMap.mem_ker, map_sub, hpeq, sub_self]
    rw [← hex] at hsub
    obtain ⟨w, hw⟩ := hsub
    refine ⟨w, hi ?_⟩
    rw [hcomm₁, hw, map_sub, map_sub, h1, h2]
  let δ : LinearMap.ker φ₃ →ₗ[k] (M₁ ⧸ LinearMap.range φ₁) :=
    { toFun := fun z => Submodule.Quotient.mk (Classical.choose (hlift z))
      map_add' := fun z₁ z₂ => by
        have h1 := Classical.choose_spec (hlift z₁)
        have h2 := Classical.choose_spec (hlift z₂)
        have h12 := Classical.choose_spec (hlift (z₁ + z₂))
        have hp_eq : p (Classical.choose (hp (z₁ + z₂).1)) =
            p (Classical.choose (hp z₁.1) + Classical.choose (hp z₂.1)) := by
          rw [map_add, Classical.choose_spec (hp z₁.1), Classical.choose_spec (hp z₂.1),
            Classical.choose_spec (hp (z₁ + z₂).1)]
          rfl
        have hi_eq : i (Classical.choose (hlift z₁) + Classical.choose (hlift z₂)) =
            φ₂ (Classical.choose (hp z₁.1) + Classical.choose (hp z₂.1)) := by
          rw [map_add, map_add, h1, h2]
        exact hδ_welldef _ _ _ _ hp_eq h12 hi_eq
      map_smul' := fun c z => by
        have h1 := Classical.choose_spec (hlift z)
        have hc := Classical.choose_spec (hlift (c • z))
        have hp_eq : p (Classical.choose (hp (c • z).1)) =
            p (c • Classical.choose (hp z.1)) := by
          rw [map_smul, Classical.choose_spec (hp z.1), Classical.choose_spec (hp (c • z).1)]
          rfl
        have hi_eq : i (c • Classical.choose (hlift z)) = φ₂ (c • Classical.choose (hp z.1)) := by
          rw [map_smul, map_smul, h1]
        simpa using hδ_welldef _ _ _ _ hp_eq hc hi_eq }
  have hex_βδ : LinearMap.range β = LinearMap.ker δ := by
    ext z
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      rw [LinearMap.mem_ker]
      have h1 := Classical.choose_spec (hlift (β ⟨y, hy⟩))
      have hp_eq : p (Classical.choose (hp (β ⟨y, hy⟩).1)) = p y :=
        Classical.choose_spec (hp (β ⟨y, hy⟩).1)
      have hi0 : i 0 = φ₂ y := by rw [map_zero]; exact (LinearMap.mem_ker.mp hy).symm
      exact hδ_welldef _ _ _ _ hp_eq h1 hi0
    · intro hz
      rw [LinearMap.mem_ker] at hz
      have hmem : Classical.choose (hlift z) ∈ LinearMap.range φ₁ :=
        (Submodule.Quotient.mk_eq_zero _).mp hz
      obtain ⟨w, hw⟩ := hmem
      let y := Classical.choose (hp z.1) - i w
      have hy : φ₂ y = 0 := by
        rw [map_sub, ← hcomm₁, hw, Classical.choose_spec (hlift z), sub_self]
      refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
      change p (Classical.choose (hp z.1) - i w) = z.1
      rw [map_sub, Classical.choose_spec (hp z.1),
        LinearMap.mem_ker.mp (hex ▸ ⟨w, rfl⟩), sub_zero]
  -- 4. `γ : M₁ ⧸ range φ₁ → M₂ ⧸ range φ₂`
  let γ : (M₁ ⧸ LinearMap.range φ₁) →ₗ[k] (M₂ ⧸ LinearMap.range φ₂) :=
    Submodule.mapQ (LinearMap.range φ₁) (LinearMap.range φ₂) i (by
      rintro _ ⟨x, rfl⟩
      exact ⟨i x, (hcomm₁ x).symm⟩)
  have hex_δγ : LinearMap.range δ = LinearMap.ker γ := by
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨z, hz⟩
      rw [LinearMap.mem_ker, ← hz]
      change Submodule.Quotient.mk (i (Classical.choose (hlift z))) = 0
      rw [Classical.choose_spec (hlift z), Submodule.Quotient.mk_eq_zero]
      exact ⟨Classical.choose (hp z.1), rfl⟩
    · intro hgx
      rw [LinearMap.mem_ker] at hgx
      change Submodule.Quotient.mk (i x) = 0 at hgx
      rw [Submodule.Quotient.mk_eq_zero] at hgx
      obtain ⟨y, hy⟩ := hgx
      have hz : φ₃ (p y) = 0 := by
        rw [← hcomm₂, hy]
        exact LinearMap.mem_ker.mp (hex ▸ ⟨x, rfl⟩)
      refine ⟨⟨p y, hz⟩, ?_⟩
      have h1 := Classical.choose_spec (hlift ⟨p y, hz⟩)
      have hp_eq : p (Classical.choose (hp (p y))) = p y := Classical.choose_spec (hp (p y))
      exact hδ_welldef _ _ _ _ hp_eq h1 hy.symm
  -- 5. `η : M₂ ⧸ range φ₂ → M₃ ⧸ range φ₃`
  let η : (M₂ ⧸ LinearMap.range φ₂) →ₗ[k] (M₃ ⧸ LinearMap.range φ₃) :=
    Submodule.mapQ (LinearMap.range φ₂) (LinearMap.range φ₃) p (by
      rintro _ ⟨y, rfl⟩
      exact ⟨p y, (hcomm₂ y).symm⟩)
  have hη_surj : Function.Surjective η := fun q => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, rfl⟩ := hp z
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hex_γη : LinearMap.range γ = LinearMap.ker η := by
    ext q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨q₁, hq₁⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      rw [LinearMap.mem_ker, ← hq₁]
      change Submodule.Quotient.mk (p (i x)) = 0
      rw [LinearMap.mem_ker.mp (hex ▸ ⟨x, rfl⟩), Submodule.Quotient.mk_zero]
    · intro hηy
      rw [LinearMap.mem_ker] at hηy
      change Submodule.Quotient.mk (p y) = 0 at hηy
      rw [Submodule.Quotient.mk_eq_zero] at hηy
      obtain ⟨z, hz⟩ := hηy
      obtain ⟨y', rfl⟩ := hp z
      have hmem : y - φ₂ y' ∈ LinearMap.ker p := by
        rw [LinearMap.mem_ker, map_sub, hcomm₂, hz, sub_self]
      rw [← hex] at hmem
      obtain ⟨x, hx⟩ := hmem
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      change Submodule.Quotient.mk (i x) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq, hx]
      refine ⟨-y', ?_⟩
      rw [map_neg]
      abel
  -- 6. Dimension count across the 6-term exact sequence.
  have : Module.Finite k (LinearMap.range β) := inferInstance
  have hker₂ : Module.Finite k (LinearMap.ker φ₂) ∧
      Module.finrank k (LinearMap.ker φ₂) =
        Module.finrank k (LinearMap.ker φ₁) + Module.finrank k (LinearMap.range β) := by
    refine finite_and_finrank_add_of_exact k α β.rangeRestrict hα_inj
      (LinearMap.surjective_rangeRestrict β) ?_
    ext x
    simp [hex_αβ]
  have : Module.Finite k (LinearMap.range γ) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange γ)
  have hcok₂ : Module.Finite k (M₂ ⧸ LinearMap.range φ₂) ∧
      Module.finrank k (M₂ ⧸ LinearMap.range φ₂) =
        Module.finrank k (LinearMap.range γ) + Module.finrank k (M₃ ⧸ LinearMap.range φ₃) := by
    refine finite_and_finrank_add_of_exact k (LinearMap.range γ).subtype η
      (Submodule.subtype_injective _) hη_surj ?_
    rw [Submodule.range_subtype, hex_γη]
  have hδ_rn : Module.finrank k (LinearMap.range δ) + Module.finrank k (LinearMap.ker δ) =
      Module.finrank k (LinearMap.ker φ₃) :=
    LinearMap.finrank_range_add_finrank_ker δ
  have hγ_rn : Module.finrank k (LinearMap.range γ) + Module.finrank k (LinearMap.ker γ) =
      Module.finrank k (M₁ ⧸ LinearMap.range φ₁) :=
    LinearMap.finrank_range_add_finrank_ker γ
  have hkerδ_eq : Module.finrank k (LinearMap.ker δ) = Module.finrank k (LinearMap.range β) := by
    rw [hex_βδ]
  have hkerγ_eq : Module.finrank k (LinearMap.ker γ) = Module.finrank k (LinearMap.range δ) := by
    rw [hex_δγ]
  refine ⟨⟨hker₂.1, hcok₂.1⟩, ?_⟩
  unfold herbrand
  omega

/-- If `i : M₁ →ₗ[k] M₂` is injective with finite-dimensional cokernel and intertwines
`φ₁` and `φ₂`, then `φ₁` and `φ₂` have the same Herbrand quotient. -/
theorem herbrand_eq_of_injective_finite_coker
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
    {φ₁ : M₁ →ₗ[k] M₁} {φ₂ : M₂ →ₗ[k] M₂}
    (i : M₁ →ₗ[k] M₂) (hi : Function.Injective i)
    (hcomm : ∀ x, i (φ₁ x) = φ₂ (i x))
    [Module.Finite k (M₂ ⧸ LinearMap.range i)]
    (hfin₁ : HerbrandFinite k φ₁) :
    HerbrandFinite k φ₂ ∧ herbrand k φ₂ = herbrand k φ₁ := by
  let Q := M₂ ⧸ LinearMap.range i
  let p : M₂ →ₗ[k] Q := (LinearMap.range i).mkQ
  let φ₃ : Q →ₗ[k] Q :=
    Submodule.mapQ (LinearMap.range i) (LinearMap.range i) φ₂ (by
      rintro _ ⟨x, rfl⟩
      exact ⟨φ₁ x, hcomm x⟩)
  have h₃ := herbrand_eq_zero_of_finite k φ₃
  have h := herbrand_add_of_shortExact k i p hi (Submodule.mkQ_surjective _)
    (Submodule.ker_mkQ _).symm hcomm (fun _ => rfl) hfin₁ h₃.1
  exact ⟨h.1, by rw [h.2, h₃.2, add_zero]⟩

end HerbrandQuotient

/-! ### Section 3: DVR order of vanishing and prime-filtration associativity -/

section Associativity

variable {A : Type*} [CommRing A]

/-- Order of vanishing of `v : A` at a prime `p : Ideal A`, defined via the module length of
`LocalizedModule p.primeCompl (A ⧸ Ideal.span {v})` over `Localization.AtPrime p`. -/
def dvrOrd (p : Ideal A) [p.IsPrime] (v : A) : ℕ :=
  (Module.length (Localization.AtPrime p)
    (LocalizedModule p.primeCompl (A ⧸ Ideal.span {v}))).toNat

/-- Helper: `LocalizedModule p.primeCompl (A ⧸ I)` is isomorphic over `Localization.AtPrime p`
to `Localization.AtPrime p ⧸ I.map (algebraMap A (Localization.AtPrime p))`. -/
def localizedQuotientEquiv (p : Ideal A) [p.IsPrime] (I : Ideal A) :
    LocalizedModule p.primeCompl (A ⧸ I) ≃ₗ[Localization.AtPrime p]
      (Localization.AtPrime p ⧸ I.map (algebraMap A (Localization.AtPrime p))) := by
  let R := Localization.AtPrime p
  let f : A →+* R := algebraMap A R
  let J : Ideal R := I.map f
  have hsmulA : ∀ (a : A) (r : R), a • Ideal.Quotient.mk J r = Ideal.Quotient.mk J (f a * r) := by
    intro a r
    have h : Ideal.Quotient.mk J (a • r) = a • Ideal.Quotient.mk J r := by
      have h' := map_smul (Ideal.Quotient.mkₐ A J) a r
      rwa [Ideal.Quotient.mkₐ_eq_mk] at h'
    show a • Ideal.Quotient.mk J r = Ideal.Quotient.mk J (algebraMap A R a * r)
    rw [← h, Algebra.smul_def]
  let g : (A ⧸ I) →ₗ[A] (R ⧸ J) :=
    { toFun := Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp f) (fun a ha => by
        simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem f ha)
      map_add' := fun x y => map_add _ x y
      map_smul' := fun a x => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk J (f (a * b)) = a • Ideal.Quotient.mk J (f b)
        rw [map_mul, hsmulA] }
  have hisLoc : IsLocalizedModule p.primeCompl g := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [Module.End.isUnit_iff]
      obtain ⟨u, hu⟩ := IsLocalization.map_units R s
      refine ⟨fun x y hxy => ?_, fun y => ?_⟩
      · have hsmul : ∀ z : R ⧸ J, (u⁻¹ : Rˣ) • (s : A) • z = z := fun z => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
          rw [hsmulA]
          change Ideal.Quotient.mk J (↑u⁻¹ * (f s * r)) = Ideal.Quotient.mk J r
          rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
        have hmul := congrArg ((u⁻¹ : Rˣ) • ·) hxy
        simpa only [Module.algebraMap_end_apply, hsmul] using hmul
      · refine ⟨(u⁻¹ : Rˣ) • y, ?_⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        change (s : A) • Ideal.Quotient.mk J (↑u⁻¹ * r) = Ideal.Quotient.mk J r
        rw [hsmulA, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
    · intro y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl r
      refine ⟨⟨Ideal.Quotient.mk I a, s⟩, ?_⟩
      change (s : A) • Ideal.Quotient.mk J r = Ideal.Quotient.mk J (f a)
      rw [hsmulA, mul_comm, hs]
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk J (f a) = Ideal.Quotient.mk J (f b) at hxy
      rw [Ideal.Quotient.eq, ← map_sub] at hxy
      rw [IsLocalization.mem_map_algebraMap_iff p.primeCompl R] at hxy
      obtain ⟨⟨⟨c, hcI⟩, s⟩, hcs⟩ := hxy
      have hmul : f (s * (a - b)) = f c := by rw [map_mul, mul_comm, ← hcs]
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists p.primeCompl R).mp hmul
      refine ⟨t * s, ?_⟩
      change Ideal.Quotient.mk I ((t * s : A) * a) = Ideal.Quotient.mk I ((t * s : A) * b)
      rw [Ideal.Quotient.eq, ← mul_sub]
      have heq : (t * s : A) * (a - b) = (t : A) * c := by
        simpa [mul_assoc] using ht
      rw [heq]
      exact Ideal.mul_mem_left I t hcI
  exact LinearEquiv.extendScalarsOfIsLocalization p.primeCompl R
    (IsLocalizedModule.iso p.primeCompl g)

/-- In a DVR `R` with maximal ideal `𝔪`, `Module.length R (R ⧸ 𝔪 ^ n) = n`. -/
theorem length_quotient_maximalIdeal_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (n : ℕ) :
    Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ n) = (n : ℕ∞) := by
  induction n with
  | zero =>
    have htop : (IsLocalRing.maximalIdeal R ^ 0 : Ideal R) = ⊤ := by simp
    rw [htop]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.length_eq_zero
  | succ n ih =>
    obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hmax : IsLocalRing.maximalIdeal R = Ideal.span {π} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ_irr
    have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
    let I := IsLocalRing.maximalIdeal R ^ n
    let J := IsLocalRing.maximalIdeal R ^ (n + 1)
    have hJI : J ≤ I := Ideal.pow_le_pow_right (Nat.le_succ n)
    have hI_eq : I = Ideal.span {π ^ n} := by
      dsimp only [I]; rw [hmax, Ideal.span_singleton_pow]
    have hJ_eq : J = Ideal.span {π ^ (n + 1)} := by
      dsimp only [J]; rw [hmax, Ideal.span_singleton_pow]
    let f : (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] (R ⧸ J) :=
      Submodule.liftQ (IsLocalRing.maximalIdeal R)
        ((Submodule.mkQ J).comp (LinearMap.mulLeft R (π ^ n))) (by
          intro r hr
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          rw [hmax, Ideal.mem_span_singleton] at hr
          obtain ⟨c, rfl⟩ := hr
          rw [hJ_eq, Ideal.mem_span_singleton]
          exact ⟨c, by rw [pow_succ]; ring⟩)
    let g : (R ⧸ J) →ₗ[R] (R ⧸ I) := Submodule.factor hJI
    have hf_inj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Submodule.Quotient.mk (π ^ n * r) = (0 : R ⧸ J) at hx
      rw [Submodule.Quotient.mk_eq_zero, hJ_eq, Ideal.mem_span_singleton] at hx
      obtain ⟨c, hc⟩ := hx
      have hrc : r = π * c := mul_left_cancel₀ (pow_ne_zero n hπ_ne) (by
        calc π ^ n * r = π ^ (n + 1) * c := hc
        _ = π ^ n * (π * c) := by rw [pow_succ]; ring)
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hmax, Ideal.mem_span_singleton]
      exact ⟨c, hrc⟩
    have hg_surj : Function.Surjective g := Submodule.factor_surjective hJI
    have hex : Function.Exact f g := by
      rw [LinearMap.exact_iff]
      ext x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      change Submodule.Quotient.mk r = (0 : R ⧸ I) ↔ _
      rw [Submodule.Quotient.mk_eq_zero, hI_eq, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨Ideal.Quotient.mk _ c, rfl⟩
      · rintro ⟨q, hq⟩
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Submodule.Quotient.mk (π ^ n * c) = Submodule.Quotient.mk r at hq
        rw [Submodule.Quotient.eq, hJ_eq, Ideal.mem_span_singleton] at hq
        obtain ⟨t, ht⟩ := hq
        refine ⟨c - π * t, ?_⟩
        have h1 : π ^ n * c - r = π ^ n * (π * t) := by
          calc π ^ n * c - r = π ^ (n + 1) * t := ht
            _ = π ^ n * (π * t) := by rw [pow_succ]; ring
        linear_combination -h1
    have : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨IsLocalRing.maximalIdeal R, inferInstance,
        ⟨LinearEquiv.refl R _⟩⟩
    rw [Module.length_eq_add_of_exact f g hf_inj hg_surj hex,
      Module.length_eq_one, ih, Nat.cast_add, Nat.cast_one, add_comm]

/-- In a DVR `Localization.AtPrime p`, `Module.length` of `(A ⧸ (v))_p` equals the exponent `n`
such that `(v)_p = 𝔪_p ^ n`, and is finite whenever `v ≠ 0`. -/
theorem length_localized_quotient_span_eq {A : Type*} [CommRing A] [IsDomain A]
    (p : Ideal A) [p.IsPrime] [hDVR : IsDiscreteValuationRing (Localization.AtPrime p)]
    {v : A} (hv : v ≠ 0) :
    ∃ n : ℕ, Ideal.span {algebraMap A (Localization.AtPrime p) v} =
        IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ n ∧
      Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (A ⧸ Ideal.span {v})) = (n : ℕ∞) ∧
      dvrOrd p v = n := by
  let R := Localization.AtPrime p
  have hvR_ne : algebraMap A R v ≠ 0 := by
    intro h0
    exact hv (IsLocalization.injective R p.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm))
  have hspan_ne : Ideal.span {algebraMap A R v} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact hvR_ne
  have h17 := (IsDiscreteValuationRing.TFAE R (IsDiscreteValuationRing.not_isField R)).out 1 7
  obtain ⟨n, hn⟩ := h17.mp hDVR _ hspan_ne
  have hmap : (Ideal.span {v}).map (algebraMap A R) = IsLocalRing.maximalIdeal R ^ n := by
    rw [Ideal.map_span, Set.image_singleton, hn]
  have hlen : Module.length (Localization.AtPrime p)
      (LocalizedModule p.primeCompl (A ⧸ Ideal.span {v})) = (n : ℕ∞) := by
    rw [(localizedQuotientEquiv p (Ideal.span {v})).length_eq, hmap]
    exact length_quotient_maximalIdeal_pow n
  refine ⟨n, hn, hlen, ?_⟩
  simp [dvrOrd, hlen]

/-- If `v ∈ p` and `v ≠ 0` at a DVR prime `p`, then `1 ≤ dvrOrd p v`. -/
theorem one_le_dvrOrd_of_mem {A : Type*} [CommRing A] [IsDomain A]
    (p : Ideal A) [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)]
    {v : A} (hv : v ≠ 0) (hvp : v ∈ p) :
    1 ≤ dvrOrd p v := by
  obtain ⟨n, hn, _, hord⟩ := length_localized_quotient_span_eq p hv
  rw [hord]
  rcases Nat.eq_zero_or_pos n with hn0 | hpos
  · exfalso
    rw [hn0, pow_zero, Ideal.one_eq_top] at hn
    have hle : Ideal.span {algebraMap A (Localization.AtPrime p) v} ≤
        IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
      rw [Ideal.span_le, Set.singleton_subset_iff, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hvp
    rw [hn] at hle
    exact Ideal.IsMaximal.ne_top inferInstance (top_le_iff.mp hle)
  · omega

/-- If `(v)_p = 𝔪_p` at a DVR prime `p`, then `dvrOrd p v = 1`. -/
theorem dvrOrd_eq_one_of_span_eq_maximalIdeal {A : Type*} [CommRing A] [IsDomain A]
    (p : Ideal A) [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)]
    {v : A}
    (hspan : Ideal.span {algebraMap A (Localization.AtPrime p) v} =
      IsLocalRing.maximalIdeal (Localization.AtPrime p)) :
    dvrOrd p v = 1 := by
  let R := Localization.AtPrime p
  have hmap : (Ideal.span {v}).map (algebraMap A R) = IsLocalRing.maximalIdeal R ^ 1 := by
    rw [Ideal.map_span, Set.image_singleton, pow_one, hspan]
  have hlen : Module.length (Localization.AtPrime p)
      (LocalizedModule p.primeCompl (A ⧸ Ideal.span {v})) = (1 : ℕ∞) := by
    rw [(localizedQuotientEquiv p (Ideal.span {v})).length_eq, hmap]
    exact length_quotient_maximalIdeal_pow 1
  simp [dvrOrd, hlen]

/-- Helper: `LocalizedModule q.primeCompl (A ⧸ p)` is subsingleton when `¬ p ≤ q`. -/
private theorem localizedQuotient_subsingleton_of_not_le
    {A : Type*} [CommRing A] {p q : Ideal A} [q.IsPrime] (h : ¬ p ≤ q) :
    Subsingleton (LocalizedModule q.primeCompl (A ⧸ p)) := by
  have htop : p.map (algebraMap A (Localization.AtPrime q)) = ⊤ := by
    obtain ⟨a, hap, haq⟩ := SetLike.not_le_iff_exists.mp h
    rw [Ideal.eq_top_iff_one]
    have haq' : a ∈ q.primeCompl := haq
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime q) ⟨a, haq'⟩
    have h1 : (1 : Localization.AtPrime q) = (u⁻¹ : (Localization.AtPrime q)ˣ) *
        algebraMap A (Localization.AtPrime q) a := by
      rw [← hu, Units.inv_mul]
    rw [h1]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hap)
  have e := localizedQuotientEquiv q p
  have : Subsingleton (Localization.AtPrime q ⧸ p.map (algebraMap A (Localization.AtPrime q))) :=
    Submodule.Quotient.subsingleton_iff.mpr (by rw [htop])
  exact e.toEquiv.subsingleton

/-- Helper: `Module.length A_q (LocalizedModule q.primeCompl (A ⧸ q)) = 1`. -/
private theorem length_localizedQuotient_self
    {A : Type*} [CommRing A] (q : Ideal A) [q.IsPrime] :
    Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl (A ⧸ q)) = 1 := by
  rw [(localizedQuotientEquiv q q).length_eq, Localization.AtPrime.map_eq_maximalIdeal]
  have : IsSimpleModule (Localization.AtPrime q)
      (Localization.AtPrime q ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime q)) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨IsLocalRing.maximalIdeal _, inferInstance,
      ⟨LinearEquiv.refl _ _⟩⟩
  exact Module.length_eq_one _ _

/-- Helper: `k`-linear equivalence `(A ⧸ I) ⧸ range (h • ·) ≃ₗ[k] A ⧸ (I ⊔ Ideal.span {h})`. -/
private def quotientQuotientRangeSmulEquiv
    (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    (I : Ideal A) (h : A) :
    letI : Module k (A ⧸ I) := Module.compHom (A ⧸ I) (algebraMap k A)
    let φ : (A ⧸ I) →ₗ[k] (A ⧸ I) :=
      { toFun := fun x => h • x
        map_add' := fun x y => smul_add h x y
        map_smul' := fun c x => by
          change h • ((algebraMap k A c) • x) = (algebraMap k A c) • (h • x)
          rw [smul_comm] }
    ((A ⧸ I) ⧸ LinearMap.range φ) ≃ₗ[k] (A ⧸ (I ⊔ Ideal.span {h})) := by
  letI : Module k (A ⧸ I) := Module.compHom (A ⧸ I) (algebraMap k A)
  let φ : (A ⧸ I) →ₗ[k] (A ⧸ I) :=
    { toFun := fun x => h • x
      map_add' := fun x y => smul_add h x y
      map_smul' := fun c x => by
        change h • ((algebraMap k A c) • x) = (algebraMap k A c) • (h • x)
        rw [smul_comm] }
  let g : (A ⧸ I) →ₗ[k] (A ⧸ (I ⊔ Ideal.span {h})) :=
    { toFun := Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {h})
      map_add' := fun x y => map_add _ x y
      map_smul' := fun c x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (I ⊔ Ideal.span {h}) (algebraMap k A c * a) =
          c • Ideal.Quotient.mk (I ⊔ Ideal.span {h}) a
        rw [Algebra.smul_def]
        rfl }
  have hg_surj : Function.Surjective g := Ideal.Quotient.factor_surjective le_sup_left
  have hg_ker : LinearMap.ker g = LinearMap.range φ := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change Ideal.Quotient.mk (I ⊔ Ideal.span {h}) a = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, w, hw, rfl⟩
      rw [Ideal.mem_span_singleton] at hw
      obtain ⟨b, rfl⟩ := hw
      refine ⟨Ideal.Quotient.mk I b, ?_⟩
      change Ideal.Quotient.mk I (h * b) = Ideal.Quotient.mk I (u + h * b)
      rw [Ideal.Quotient.eq]
      have : h * b - (u + h * b) = -u := by ring
      rw [this]
      exact I.neg_mem hu
    · rintro ⟨q, hq⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk I (h * b) = Ideal.Quotient.mk I a at hq
      rw [Ideal.Quotient.eq] at hq
      refine ⟨a - h * b, by simpa using I.neg_mem hq, h * b,
        Ideal.mem_span_singleton.mpr ⟨b, rfl⟩, by ring⟩
  exact (Submodule.quotEquivOfEq (LinearMap.range φ) (LinearMap.ker g) hg_ker.symm).trans
    (g.quotKerEquivOfSurjective hg_surj)

/-- Unfolds membership in `Ideal.minimalPrimes` to the underlying `Minimal` predicate. -/
private lemma minimal_of_mem_minimalPrimes {A : Type*} [CommRing A] {I q : Ideal A}
    (h : q ∈ I.minimalPrimes) : Minimal (fun r : Ideal A => r.IsPrime ∧ I ≤ r) q := h

/-- **Multiplicity Associativity Formula** for normal Noetherian `k`-algebra domains:
If `v, h ∈ A` (`v ≠ 0`) satisfy:
1. `h` lies in no minimal prime `q` of `(v)`,
2. `A ⧸ (q ⊔ (h))` is finite-dimensional over `k` for every `q ∈ Min(v)`,
3. `A ⧸ p` is finite-dimensional over `k` for every non-minimal prime `p` containing `v`,
then `A ⧸ Ideal.span {v, h}` is finite-dimensional over `k` and
`dim_k (A ⧸ (v, h)) = ∑ q ∈ Min(v), dvrOrd q v * dim_k (A ⧸ (q, h))`. -/
theorem finrank_quotient_pair_eq_sum_minimalPrimes
    {k : Type*} [Field k]
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Algebra k A]
    {v h : A} (hv : v ≠ 0)
    (hh : ∀ q ∈ (Ideal.span {v}).minimalPrimes, h ∉ q)
    (hfin_min : ∀ q ∈ (Ideal.span {v}).minimalPrimes,
      Module.Finite k (A ⧸ (q ⊔ Ideal.span {h})))
    (hfin_nonmin : ∀ p : Ideal A, p.IsPrime → v ∈ p →
      p ∉ (Ideal.span {v}).minimalPrimes → Module.Finite k (A ⧸ p)) :
    Module.Finite k (A ⧸ Ideal.span {v, h}) ∧
      Module.finrank k (A ⧸ Ideal.span {v, h}) =
        ∑ q ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {v})).toFinset.attach,
          have : q.1.IsPrime :=
            ((Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {v})).mem_toFinset.mp
              q.2).1.1
          dvrOrd q.1 v * Module.finrank k (A ⧸ (q.1 ⊔ Ideal.span {h})) := by
  classical
  let hMinFin : (Ideal.span {v}).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {v})
  let S : Finset (Ideal A) := hMinFin.toFinset
  have hmemS : ∀ q, q ∈ S ↔ q ∈ (Ideal.span {v}).minimalPrimes := fun q => hMinFin.mem_toFinset
  let mkPhi : ∀ (N : Type _) [AddCommGroup N] [Module A N],
      letI : Module k N := Module.compHom N (algebraMap k A)
      N →ₗ[k] N := fun N _ _ =>
    letI : Module k N := Module.compHom N (algebraMap k A)
    { toFun := fun x => h • x
      map_add' := fun x y => smul_add h x y
      map_smul' := fun c x => by
        change h • ((algebraMap k A c) • x) = (algebraMap k A c) • (h • x)
        rw [smul_comm] }
  -- Prime-filtration induction on finitely generated `A`-modules `N` annihilated by `v`.
  have hind : ∀ (N : Type _) [AddCommGroup N] [Module A N] [Module.Finite A N],
      (∀ x : N, v • x = 0) →
      letI : Module k N := Module.compHom N (algebraMap k A)
      HerbrandFinite k (mkPhi N) ∧
      (∀ q : Ideal A, (hq : q ∈ S) →
        have : q.IsPrime := ((hmemS q).mp hq).1.1
        Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl N) ≠ ⊤) ∧
      herbrand k (mkPhi N) =
        ∑ q ∈ S.attach,
          have : q.1.IsPrime := ((hmemS q.1).mp q.2).1.1
          ((Module.length (Localization.AtPrime q.1)
              (LocalizedModule q.1.primeCompl N)).toNat : ℤ) *
            (Module.finrank k (A ⧸ (q.1 ⊔ Ideal.span {h})) : ℤ) := by
    intro N _ _ hfinN
    refine @IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A _ _ N _ _ hfinN
      (fun N _ _ _ =>
        (∀ x : N, v • x = 0) →
        letI : Module k N := Module.compHom N (algebraMap k A)
        HerbrandFinite k (mkPhi N) ∧
        (∀ q : Ideal A, (hq : q ∈ S) →
          have : q.IsPrime := ((hmemS q).mp hq).1.1
          Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl N) ≠ ⊤) ∧
        herbrand k (mkPhi N) =
          ∑ q ∈ S.attach,
            have : q.1.IsPrime := ((hmemS q.1).mp q.2).1.1
            ((Module.length (Localization.AtPrime q.1)
                (LocalizedModule q.1.primeCompl N)).toNat : ℤ) *
              (Module.finrank k (A ⧸ (q.1 ⊔ Ideal.span {h})) : ℤ))
      ?_ ?_ ?_
    · -- Base case: Subsingleton `N`.
      intro N _ _ _ hsub _
      let : Module k N := Module.compHom N (algebraMap k A)
      have : Module.Finite k N := Module.Finite.of_finite
      have h0 := herbrand_eq_zero_of_finite k (mkPhi N)
      have hloc_sub : ∀ (q : Ideal A) (_ : q.IsPrime),
          Subsingleton (LocalizedModule q.primeCompl N) := fun q _ =>
        ⟨fun x y => by
          induction x using LocalizedModule.induction_on with
          | h m s =>
          induction y using LocalizedModule.induction_on with
          | h m' s' =>
          rw [Subsingleton.elim m 0, Subsingleton.elim m' 0, LocalizedModule.zero_mk,
            LocalizedModule.zero_mk]⟩
      refine ⟨h0.1, ?_, ?_⟩
      · intro q hq _
        have : q.IsPrime := ((hmemS q).mp hq).1.1
        have := hloc_sub q this
        rw [Module.length_eq_zero]
        exact WithTop.zero_ne_top
      · rw [h0.2]
        symm
        apply Finset.sum_eq_zero
        intro q _
        have : q.1.IsPrime := ((hmemS q.1).mp q.2).1.1
        have := hloc_sub q.1 this
        dsimp only
        rw [Module.length_eq_zero]
        simp
    · -- Quotient case: `e : N ≃ₗ[A] A ⧸ p`.
      intro N _ _ _ p e hvN
      let : Module k N := Module.compHom N (algebraMap k A)
      let : Module k (A ⧸ p.1) := Module.compHom (A ⧸ p.1) (algebraMap k A)
      let eK : N ≃ₗ[k] (A ⧸ p.1) :=
        { toEquiv := e.toEquiv
          map_add' := e.map_add
          map_smul' := fun c x => e.map_smul (algebraMap k A c) x }
      have he_comm : ∀ x, eK (mkPhi N x) = mkPhi (A ⧸ p.1) (eK x) := fun x => e.map_smul h x
      have he_herb := herbrand_eq_of_equiv k eK he_comm
      have hv_mem : v ∈ p.1 := by
        have h1 := hvN (e.symm (Ideal.Quotient.mk p.1 1))
        have h2 := congrArg e h1
        rw [map_smul, map_zero, e.apply_symm_apply] at h2
        change Ideal.Quotient.mk p.1 (v * 1) = 0 at h2
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h2
        exact h2
      have hloc_len : ∀ q : Ideal A, (hq : q ∈ S) →
          have : q.IsPrime := ((hmemS q).mp hq).1.1
          Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl N) =
            Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl (A ⧸ p.1)) := by
        intro q hq
        have : q.IsPrime := ((hmemS q).mp hq).1.1
        let le : LocalizedModule q.primeCompl N ≃ₗ[Localization.AtPrime q]
            LocalizedModule q.primeCompl (A ⧸ p.1) :=
          IsLocalizedModule.mapEquiv q.primeCompl (LocalizedModule.mkLinearMap _ _)
            (LocalizedModule.mkLinearMap _ _) (Localization.AtPrime q) e
        exact le.length_eq
      by_cases hpS : p.1 ∈ S
      · -- Minimal prime `p.1 ∈ S`.
        have hpMin : p.1 ∈ (Ideal.span {v}).minimalPrimes := (hmemS p.1).mp hpS
        have hh_nmem : h ∉ p.1 := hh p.1 hpMin
        have hker_bot : LinearMap.ker (mkPhi (A ⧸ p.1)) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro x hx
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk p.1 (h * a) = 0 at hx
          rw [Ideal.Quotient.eq_zero_iff_mem] at hx
          rcases p.2.mem_or_mem hx with h1 | h2
          · exact absurd h1 hh_nmem
          · exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
        have : Subsingleton (LinearMap.ker (mkPhi (A ⧸ p.1))) :=
          Submodule.subsingleton_iff_eq_bot.mpr hker_bot
        have : Module.Finite k (LinearMap.ker (mkPhi (A ⧸ p.1))) :=
          Module.Finite.of_finite
        have eCok := quotientQuotientRangeSmulEquiv k p.1 h
        have : Module.Finite k (A ⧸ (p.1 ⊔ Ideal.span {h})) := hfin_min p.1 hpMin
        have : Module.Finite k ((A ⧸ p.1) ⧸ LinearMap.range (mkPhi (A ⧸ p.1))) :=
          Module.Finite.equiv eCok.symm
        have hfin_p : HerbrandFinite k (mkPhi (A ⧸ p.1)) := ⟨inferInstance, inferInstance⟩
        have hherb_p : herbrand k (mkPhi (A ⧸ p.1)) =
            (Module.finrank k (A ⧸ (p.1 ⊔ Ideal.span {h})) : ℤ) := by
          unfold herbrand
          rw [Module.finrank_zero_of_subsingleton (M := LinearMap.ker (mkPhi (A ⧸ p.1))),
            show Module.finrank k ((A ⧸ p.1) ⧸ LinearMap.range (mkPhi (A ⧸ p.1))) =
              Module.finrank k (A ⧸ (p.1 ⊔ Ideal.span {h})) from eCok.finrank_eq]
          simp
        refine ⟨he_herb.1.mpr hfin_p, ?_, ?_⟩
        · intro q hq _
          have : q.IsPrime := ((hmemS q).mp hq).1.1
          rw [hloc_len q hq]
          by_cases hqp : p.1 = q
          · subst hqp; rw [length_localizedQuotient_self]; exact ENat.one_ne_top
          · have hnotle : ¬ p.1 ≤ q := fun hle => hqp <|
              (minimal_of_mem_minimalPrimes ((hmemS q).mp hq)).eq_of_le
                ⟨p.2, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)⟩ hle
            have := localizedQuotient_subsingleton_of_not_le hnotle
            rw [Module.length_eq_zero]; exact WithTop.zero_ne_top
        · rw [he_herb.2, hherb_p]
          symm
          rw [Finset.sum_eq_single ⟨p.1, hpS⟩]
          · have : p.1.IsPrime := p.2
            dsimp only
            rw [hloc_len p.1 hpS, length_localizedQuotient_self]
            simp
          · intro q _ hqne
            have : q.1.IsPrime := ((hmemS q.1).mp q.2).1.1
            have hqp : p.1 ≠ q.1 := fun h => hqne (Subtype.ext h.symm)
            have hnotle : ¬ p.1 ≤ q.1 := fun hle => hqp <|
              (minimal_of_mem_minimalPrimes ((hmemS q.1).mp q.2)).eq_of_le
                ⟨p.2, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)⟩ hle
            dsimp only
            rw [hloc_len q.1 q.2]
            have := localizedQuotient_subsingleton_of_not_le hnotle
            rw [Module.length_eq_zero]
            simp
          · intro hnotmem
            exact absurd (Finset.mem_attach S ⟨p.1, hpS⟩) hnotmem
      · -- Non-minimal prime `p.1 ∉ S`.
        have hpNotMin : p.1 ∉ (Ideal.span {v}).minimalPrimes := fun h => hpS ((hmemS p.1).mpr h)
        have hfin_orig : @Module.Finite k (A ⧸ p.1) _ _ (Submodule.Quotient.module' p.1) :=
          hfin_nonmin p.1 p.2 hv_mem hpNotMin
        have hfin_comp : @Module.Finite k (A ⧸ p.1) _ _
            (Module.compHom (A ⧸ p.1) (algebraMap k A)) := by
          have hinst : (Submodule.Quotient.module' p.1 : Module k (A ⧸ p.1)) =
              Module.compHom (A ⧸ p.1) (algebraMap k A) := by
            refine Module.ext' _ _ fun c x => ?_
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            show Ideal.Quotient.mk p.1 (c • a) = Ideal.Quotient.mk p.1 (algebraMap k A c * a)
            rw [Algebra.smul_def]
          exact hinst ▸ hfin_orig
        have h0 := @herbrand_eq_zero_of_finite k _ (A ⧸ p.1) _
          (Module.compHom (A ⧸ p.1) (algebraMap k A)) hfin_comp (mkPhi (A ⧸ p.1))
        refine ⟨he_herb.1.mpr h0.1, ?_, ?_⟩
        · intro q hq _
          have : q.IsPrime := ((hmemS q).mp hq).1.1
          have hnotle : ¬ p.1 ≤ q := fun hle => hpNotMin <| by
            have heq := (minimal_of_mem_minimalPrimes ((hmemS q).mp hq)).eq_of_le
              ⟨p.2, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)⟩ hle
            rw [heq]; exact (hmemS q).mp hq
          rw [hloc_len q hq]
          have := localizedQuotient_subsingleton_of_not_le hnotle
          rw [Module.length_eq_zero]; exact WithTop.zero_ne_top
        · rw [he_herb.2, h0.2]
          symm
          apply Finset.sum_eq_zero
          intro q _
          have : q.1.IsPrime := ((hmemS q.1).mp q.2).1.1
          have hnotle : ¬ p.1 ≤ q.1 := fun hle => hpNotMin <| by
            have heq := (minimal_of_mem_minimalPrimes ((hmemS q.1).mp q.2)).eq_of_le
              ⟨p.2, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)⟩ hle
            rw [heq]; exact (hmemS q.1).mp q.2
          dsimp only
          rw [hloc_len q.1 q.2]
          have := localizedQuotient_subsingleton_of_not_le hnotle
          rw [Module.length_eq_zero]; simp
    · -- Exact sequence case: `0 → N₁ →[f] N₂ →[g] N₃ → 0`.
      intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hex ih₁ ih₃ hv₂
      have hv₁ : ∀ x : N₁, v • x = 0 := fun x => hf (by rw [map_smul, hv₂, map_zero])
      have hv₃ : ∀ z : N₃, v • z = 0 := fun z => by
        obtain ⟨y, rfl⟩ := hg z
        rw [← map_smul, hv₂, map_zero]
      obtain ⟨hfin₁, hlen₁, hsum₁⟩ := ih₁ hv₁
      obtain ⟨hfin₃, hlen₃, hsum₃⟩ := ih₃ hv₃
      let : Module k N₁ := Module.compHom N₁ (algebraMap k A)
      let : Module k N₂ := Module.compHom N₂ (algebraMap k A)
      let : Module k N₃ := Module.compHom N₃ (algebraMap k A)
      let fK : N₁ →ₗ[k] N₂ :=
        { toFun := f, map_add' := f.map_add, map_smul' := fun c x => f.map_smul (algebraMap k A c) x }
      let gK : N₂ →ₗ[k] N₃ :=
        { toFun := g, map_add' := g.map_add, map_smul' := fun c x => g.map_smul (algebraMap k A c) x }
      have hexK : LinearMap.range fK = LinearMap.ker gK := by
        ext y
        have h := SetLike.ext_iff.mp (LinearMap.exact_iff.mp hex).symm y
        simpa [fK, gK] using h
      have hherb₂ := herbrand_add_of_shortExact k (φ₁ := mkPhi N₁) (φ₂ := mkPhi N₂)
        (φ₃ := mkPhi N₃) fK gK hf hg hexK
        (fun x => f.map_smul h x) (fun y => g.map_smul h y) hfin₁ hfin₃
      have hlen_add : ∀ q : Ideal A, (hq : q ∈ S) →
          have : q.IsPrime := ((hmemS q).mp hq).1.1
          Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl N₂) =
            Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl N₁) +
            Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl N₃) := by
        intro q hq
        have : q.IsPrime := ((hmemS q).mp hq).1.1
        exact Module.length_eq_add_of_exact
          (LocalizedModule.map q.primeCompl f)
          (LocalizedModule.map q.primeCompl g)
          (LocalizedModule.map_injective q.primeCompl f hf)
          (LocalizedModule.map_surjective q.primeCompl g hg)
          (LocalizedModule.map_exact q.primeCompl f g hex)
      refine ⟨hherb₂.1, ?_, ?_⟩
      · intro q hq _
        have : q.IsPrime := ((hmemS q).mp hq).1.1
        rw [hlen_add q hq]
        exact WithTop.add_ne_top.mpr ⟨hlen₁ q hq, hlen₃ q hq⟩
      · rw [hherb₂.2, hsum₁, hsum₃, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        have : q.1.IsPrime := ((hmemS q.1).mp q.2).1.1
        dsimp only
        rw [hlen_add q.1 q.2,
          ENat.toNat_add (hlen₁ q.1 q.2) (hlen₃ q.1 q.2), Nat.cast_add, add_mul]
  -- Apply `hind` to `N = A ⧸ Ideal.span {v}`!
  have hv_ann : ∀ x : A ⧸ Ideal.span {v}, v • x = 0 := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change v • Ideal.Quotient.mk (Ideal.span {v}) a = 0
    rw [Algebra.smul_def]
    change Ideal.Quotient.mk (Ideal.span {v}) v * Ideal.Quotient.mk (Ideal.span {v}) a = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right a _ (Ideal.subset_span rfl)
  obtain ⟨hfinV, _, hsumV⟩ := hind (A ⧸ Ideal.span {v}) hv_ann
  -- By Normal `S₂`, `mkPhi (A ⧸ Ideal.span {v})` is INJECTIVE, so `ker = 0`!
  have hinj : Function.Injective (mkPhi (A ⧸ Ideal.span {v})) :=
    smul_injective_quotient_span_of_not_mem_minimalPrimes hv hh
  let : Module k (A ⧸ Ideal.span {v}) := Module.compHom (A ⧸ Ideal.span {v}) (algebraMap k A)
  have : Subsingleton (LinearMap.ker (mkPhi (A ⧸ Ideal.span {v}))) :=
    Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hinj)
  have hker0 : Module.finrank k (LinearMap.ker (mkPhi (A ⧸ Ideal.span {v}))) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hspan_pair : Ideal.span {v} ⊔ Ideal.span {h} = Ideal.span {v, h} := by
    rw [← Ideal.span_union, Set.singleton_union]
  have ePair : ((A ⧸ Ideal.span {v}) ⧸ LinearMap.range (mkPhi (A ⧸ Ideal.span {v}))) ≃ₗ[k]
      (A ⧸ Ideal.span {v, h}) :=
    (quotientQuotientRangeSmulEquiv k (Ideal.span {v}) h).trans
      ((Submodule.quotEquivOfEq _ _ hspan_pair).restrictScalars k)
  have : Module.Finite k ((A ⧸ Ideal.span {v}) ⧸ LinearMap.range (mkPhi (A ⧸ Ideal.span {v}))) :=
    hfinV.2
  refine ⟨Module.Finite.equiv ePair, ?_⟩
  have hcast : (Module.finrank k (A ⧸ Ideal.span {v, h}) : ℤ) =
      ((∑ q ∈ S.attach,
          have : q.1.IsPrime := ((hmemS q.1).mp q.2).1.1
          dvrOrd q.1 v * Module.finrank k (A ⧸ (q.1 ⊔ Ideal.span {h})) : ℕ) : ℤ) := by
    rw [← ePair.finrank_eq]
    have h1 : herbrand k (mkPhi (A ⧸ Ideal.span {v})) =
        (Module.finrank k
          ((A ⧸ Ideal.span {v}) ⧸ LinearMap.range (mkPhi (A ⧸ Ideal.span {v}))) : ℤ) := by
      unfold herbrand; rw [hker0]; simp
    rw [← h1, hsumV, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [dvrOrd]
  exact Int.ofNat.inj hcast

/-- **Symmetry of intersection length**: `Ideal.span {v, h} = Ideal.span {h, v}`, so
`finrank k (A ⧸ Ideal.span {v, h}) = finrank k (A ⧸ Ideal.span {h, v})`. -/
theorem finrank_quotient_pair_symm
    {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] (v h : A) :
    Module.finrank k (A ⧸ Ideal.span {v, h}) = Module.finrank k (A ⧸ Ideal.span {h, v}) := by
  have heq : (Ideal.span {v, h} : Ideal A) = Ideal.span {h, v} := by rw [Set.pair_comm]
  exact ((Submodule.quotEquivOfEq _ _ heq).restrictScalars k).finrank_eq

end Associativity

end ArkLib.ProximityGap.Frontier.NormalSurfaceIntersection

#print axioms ArkLib.ProximityGap.Frontier.NormalSurfaceIntersection.isDiscreteValuationRing_atPrime_of_mem_associatedPrimes
#print axioms ArkLib.ProximityGap.Frontier.NormalSurfaceIntersection.mem_minimalPrimes_of_mem_associatedPrimes
#print axioms ArkLib.ProximityGap.Frontier.NormalSurfaceIntersection.smul_injective_quotient_span_of_not_mem_minimalPrimes
#print axioms ArkLib.ProximityGap.Frontier.NormalSurfaceIntersection.herbrand_add_of_shortExact
#print axioms ArkLib.ProximityGap.Frontier.NormalSurfaceIntersection.herbrand_eq_of_injective_finite_coker
#print axioms ArkLib.ProximityGap.Frontier.NormalSurfaceIntersection.finrank_quotient_pair_eq_sum_minimalPrimes
#print axioms ArkLib.ProximityGap.Frontier.NormalSurfaceIntersection.finrank_quotient_pair_symm
