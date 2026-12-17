/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 323d1d0e319cc6c43cbceb8ed784dfa7c1c3456f.
-/
module

public import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertComap

@[expose] public section

namespace MvPolynomial

variable {k σ τ : Type*} [Field k] [Finite σ] [Finite τ]

/-- For a surjective `φ : MvPolynomial τ k →ₐ[k] MvPolynomial σ k` and `g ≠ 0`, every minimal prime
over the pullback of the hypersurface `span {g}` has affine Hilbert polynomial of natural degree
`Nat.card σ - 1`, stated as `natDegree + 1 = Nat.card σ`.

The pullback is the principal cut of the prime `RingHom.ker φ` by a preimage of `g`, which avoids
the kernel because `g ≠ 0`, so the components of the cut have codimension one in the kernel. -/
theorem natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_comap_span_singleton
    (φ : MvPolynomial τ k →ₐ[k] MvPolynomial σ k) (hφ : Function.Surjective φ)
    {g : MvPolynomial σ k} (hg0 : g ≠ 0) {P : Ideal (MvPolynomial τ k)}
    (hP : P ∈ ((Ideal.span {g}).comap φ).minimalPrimes) :
    (affineHilbertPolynomial P).natDegree + 1 = Nat.card σ := by
  obtain ⟨f, rfl⟩ := hφ g
  rw [Ideal.comap_span_singleton_of_surjective φ hφ] at hP
  have := RingHom.ker_isPrime φ
  have hPd := principalCut_natDegree_affineHilbertPolynomial_add_one
    (fun h ↦ hg0 (RingHom.mem_ker.mp h)) hP
  rwa [natDegree_affineHilbertPolynomial_ker_of_surjective φ hφ] at hPd

end MvPolynomial
