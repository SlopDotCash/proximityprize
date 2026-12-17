/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 323d1d0e319cc6c43cbceb8ed784dfa7c1c3456f.
-/
module

public import ArkLib.ToMathlib.RingTheory.Ideal.SurjectiveMap
public import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap

@[expose] public section

namespace MvPolynomial

variable {τ R k E : Type*} [CommRing R] [Field k] [Field E] [Algebra k E]

/-- Let every exponent `Finsupp.single i 1` lie in `S`, let `g`, `s` and the members of `highCuts`
be supported on `S`, and let the prime `Q` contain the pullback of `span {g}` and the lifts of the
high cuts, but not the lift of `s`. Then the image of `Q` under `monomialMap R S` is a prime whose
pullback is `Q` again, containing `g` and the high cuts and avoiding `s`. -/
theorem map_monomialMap_prime_principalOpenData {S : Set (τ →₀ ℕ)}
    (hS : ∀ i, Finsupp.single i 1 ∈ S) {g s : MvPolynomial τ R}
    (hg : g ∈ restrictSupport R S) (hs : s ∈ restrictSupport R S)
    (highCuts : List (MvPolynomial τ R)) (hhigh : ∀ f ∈ highCuts, f ∈ restrictSupport R S)
    {Q : Ideal (MvPolynomial S R)} (hQ : Q.IsPrime)
    (hQg : (Ideal.span {g}).comap (RingHomClass.toRingHom (monomialMap R S)) ≤ Q)
    (hQs : monomialLift s hs ∉ Q)
    (hQhigh : ∀ f (hf : f ∈ highCuts), monomialLift f (hhigh f hf) ∈ Q) :
    (Q.map (RingHomClass.toRingHom (monomialMap R S))).IsPrime ∧
      (Q.map (RingHomClass.toRingHom (monomialMap R S))).comap
          (RingHomClass.toRingHom (monomialMap R S)) = Q ∧
        s ∉ Q.map (RingHomClass.toRingHom (monomialMap R S)) ∧
          g ∈ Q.map (RingHomClass.toRingHom (monomialMap R S)) ∧
            ∀ f ∈ highCuts, f ∈ Q.map (RingHomClass.toRingHom (monomialMap R S)) := by
  have hφ : Function.Surjective (monomialMap R S) := monomialMap_surjective hS
  have hQker : RingHom.ker (RingHomClass.toRingHom (monomialMap R S)) ≤ Q := by
    rw [RingHom.ker_eq_comap_bot]
    exact (Ideal.comap_mono bot_le).trans hQg
  have hQlift : monomialLift g hg ∈ Q := by
    refine hQg ?_
    rw [Ideal.mem_comap]
    change monomialMap R S (monomialLift g hg) ∈ Ideal.span {g}
    rw [monomialMap_monomialLift]
    exact Ideal.subset_span rfl
  exact Ideal.map_prime_principalOpenData_of_surjective
    (RingHomClass.toRingHom (monomialMap R S)) hφ Q hQ
    (sup_le hQker ((Ideal.span_singleton_le_iff_mem Q).mpr hQlift))
    (monomialMap_monomialLift g hg) (monomialMap_monomialLift s hs) hQs highCuts
    (fun f hf ↦ monomialLift f (hhigh f hf))
    (fun f hf ↦ monomialMap_monomialLift f (hhigh f hf)) hQhigh

/-- If the monomial point of `x` lies on the zero locus of `I`, then `x` lies on the zero locus of
the image of `I` under `monomialMap k S`: every element of the image is the image of an element of
`I`, and evaluation at the monomial point computes evaluation at `x` after `monomialMap k S`. -/
theorem mem_zeroLocus_map_monomialMap_of_monomialPoint_mem {S : Set (τ →₀ ℕ)}
    (hS : ∀ i, Finsupp.single i 1 ∈ S) (I : Ideal (MvPolynomial S k)) {x : τ → E}
    (hx : monomialPoint S x ∈ zeroLocus E I) :
    x ∈ zeroLocus E (I.map (RingHomClass.toRingHom (monomialMap k S))) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (monomialMap_surjective hS)).mp hp
  change aeval x (monomialMap k S q) = 0
  rw [← aeval_monomialPoint]
  exact hx q hq

end MvPolynomial
