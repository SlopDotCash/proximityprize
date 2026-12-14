/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

Adapted from NethermindEth/ArkLibFri at 407fbc30f273539f3198c0f9b5446b79ac4d4bcf.
-/
import ArkLib.Data.Domain.CosetFftDomain.Subdomain
import ArkLib.Data.MvPolynomial.Degrees

/-!
# Square roots and multilinear substitutions for WHIR

Each element of the first folded domain has an original-domain square root.
Substitutions with disjoint variable supports preserve individual degree at most one.
-/

namespace Whir.Spec

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ} {domain : Domain.SmoothCosetFftDomain log_order F}

/-- Membership in the first folded domain is equivalent to having a root in the original domain. -/
theorem mem_subdomain_one_iff_exists_sq {x : F} :
  x ∈ (domain.subdomain 1).toFinset ↔ ∃ y : domain, y.1 * y.1 = x := by
  open Domain CosetFftDomainClass in
  rw [CosetFftDomain.mem_toFinset_iff_mem]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ :=
      root_exists (ω := domain) (i := 0) (j := 1) (by simpa using hx)
    exact ⟨⟨y, CosetFftDomain.mem_toFinset_iff_mem.2 (mem_subdomain_0_iff_mem.1 hy)⟩, by ring⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    simpa [← pow_two] using pow_mem_subdomain_of_mem_subdomain_0 (ω := domain) (i := 1)
      (mem_subdomain_0_iff_mem.2 (CosetFftDomain.mem_toFinset_iff_mem.1 hy))

/-- Choose an original-domain square root of a folded point. -/
noncomputable def subdomainSqrt
  (z : domain.subdomain 1) : domain := (mem_subdomain_one_iff_exists_sq.1 z.2).choose

/-- The chosen root of the folded point squares to the original value. -/
theorem subdomainSqrt_mul_self (z : domain.subdomain 1) :
    (subdomainSqrt z).1 * (subdomainSqrt z).1 = z.1 :=
  (mem_subdomain_one_iff_exists_sq (domain := domain) |>.mp z.2).choose_spec

namespace Utils

open MvPolynomial

/-- A product of polynomials of degree at most one in `v`, at most one of which involves `v`,
has degree at most one in `v`. -/
private theorem degreeOf_prod_le_one_of_unique {σ ι F : Type} [CommRing F]
    (v : σ) (s : Finset ι) (f : ι → MvPolynomial σ F)
    (hf : ∀ i ∈ s, degreeOf v (f i) ≤ 1)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, degreeOf v (f i) ≠ 0 → degreeOf v (f j) ≠ 0 → i = j) :
    degreeOf v (∏ i ∈ s, f i) ≤ 1 := by
  refine (degreeOf_prod_le v s f).trans ?_
  by_cases h : ∃ i ∈ s, degreeOf v (f i) ≠ 0
  · obtain ⟨i, hi, hne⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => by
      by_contra hj'
      exact hji (huniq j hj i hi hj' hne)]
    exact hf i hi
  · push Not at h
    simp [Finset.sum_eq_zero h]

/-- Substituting polynomials of degree at most one in each variable, no two of which share a
variable, into a polynomial of degree at most one in each variable gives a polynomial of degree
at most one in each variable. -/
theorem eval₂_C_mem_restrictDegree_one {σ τ F : Type} [CommRing F]
    (p : MvPolynomial σ F) (hp : p ∈ restrictDegree σ F 1)
    (φ : σ → MvPolynomial τ F)
    (hφ : ∀ i v, degreeOf v (φ i) ≤ 1)
    (huniq : ∀ v i j, degreeOf v (φ i) ≠ 0 → degreeOf v (φ j) ≠ 0 → i = j) :
    eval₂ C φ p ∈ restrictDegree τ F 1 := by
  rw [mem_restrictDegree_iff_degreeOf_le]
  intro v
  rw [eval₂_eq]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  have hd1 : ∀ i, d i ≤ 1 := (mem_restrictDegree _ _ _).mp hp d hd
  have hpow : ∀ i, degreeOf v (φ i ^ d i) ≤ d i * degreeOf v (φ i) :=
    fun i => degreeOf_pow_le v (φ i) (d i)
  refine degreeOf_prod_le_one_of_unique v _ _ (fun i _ => ?_) (fun i _ j _ hi hj => ?_)
  · exact (hpow i).trans (by nlinarith [hd1 i, hφ i v])
  · refine huniq v i j (fun h => hi ?_) (fun h => hj ?_)
    · exact Nat.le_zero.mp (by simpa [h] using hpow i)
    · exact Nat.le_zero.mp (by simpa [h] using hpow j)

end Utils

end Whir.Spec

#print axioms Whir.Spec.subdomainSqrt_mul_self
#print axioms Whir.Spec.Utils.eval₂_C_mem_restrictDegree_one
