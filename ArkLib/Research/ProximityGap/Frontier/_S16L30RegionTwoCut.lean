/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionExponents

/-! # Two-equation cuts in the region embedding

Steps 1d and 1e of `sponsor-mca-interpolation-progress.md` charge witnesses on the intersection
of two hypersurfaces `V(f) ∩ V(g)` in the joint coordinates `(Z, Y₀, Y₁, Y₂)`. In the region
embedding no filtered Koszul complex is needed: pull `f` back to the hypersurface ideal `I` of
the embedding ring (affine degree `≤ regionDegree`, `affineDegree_comap_region_le`), lift `g` to
a polynomial `g'` of total degree `≤ b` (for `g` supported in the `b`-fold region,
`exists_lift`), and cut every minimal prime `P` of `I` by `g'` with the library's principal-cut
Bézout bound (`principalCut_sum_affineDegree_minimalPrimes_le`).

* `natDegree_minimalPrimes_comap_region`: every minimal prime of the pulled-back hypersurface has
  affine Hilbert polynomial of degree `3`.
* `natDegree_twoCut`: a minimal prime of `P ⊔ span {g'}`, `g' ∉ P`, has degree `2`.
* `sum_affineDegree_twoCut_region_le`: summed over all minimal primes `P` of the hypersurface and
  all minimal primes of `P ⊔ span {g'}`, the affine degrees are at most
  `b * regionDegree α β g h t w`.

The hypothesis `g' ∉ P` for every minimal prime `P` is the coprimality the note uses; it is not
derived here. No threshold is claimed.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30Region

open MvPolynomial Finset

noncomputable section

variable {k : Type*} [Field k]

/-- Every minimal prime of a nonzero hypersurface pulled back along the region embedding has an
affine Hilbert polynomial of degree `3`. -/
theorem natDegree_minimalPrimes_comap_region {α β g : ℕ} (hα : 0 < α) (hg : 0 < g)
    (hgβ : 2 * g ≤ β) {f : MvPolynomial (Option (Fin 3)) k} (hf0 : f ≠ 0)
    {P : Ideal (MvPolynomial (region α β (2 * g)) k)}
    (hP : P ∈ ((Ideal.span {f}).comap (monomialMap k (region α β (2 * g)))).minimalPrimesFinset) :
    (affineHilbertPolynomial P).natDegree = 3 := by
  have hφ := surjective (k := k) hα hg hgβ
  obtain ⟨f', rfl⟩ := hφ f
  have hP' := Ideal.mem_minimalPrimesFinset.mp hP
  rw [Ideal.comap_span_singleton_of_surjective _ hφ] at hP'
  have := RingHom.ker_isPrime (monomialMap k (region α β (2 * g)))
  have h := principalCut_natDegree_affineHilbertPolynomial_add_one
    (fun h ↦ hf0 (RingHom.mem_ker.mp h)) hP'
  rw [natDegree_affineHilbertPolynomial_ker_of_surjective _ hφ, Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_fin] at h
  omega

/-- A minimal prime of the cut of a three-dimensional prime by an element outside it has
dimension two. -/
theorem natDegree_twoCut {σ : Type*} [Finite σ] {P Q : Ideal (MvPolynomial σ k)} [P.IsPrime]
    (hP : (affineHilbertPolynomial P).natDegree = 3) {g' : MvPolynomial σ k} (hg' : g' ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {g'}).minimalPrimesFinset) :
    (affineHilbertPolynomial Q).natDegree = 2 := by
  have h := principalCut_natDegree_affineHilbertPolynomial_add_one hg'
    (Ideal.mem_minimalPrimesFinset.mp hQ)
  omega

/-- The two-cut degree bound in the region embedding. -/
theorem sum_affineDegree_twoCut_region_le {α β g h t w b : ℕ} (hα : 0 < α) (hg : 0 < g)
    (hgβ : 2 * g ≤ β) (hcase : 2 * g < β ∨ t ≤ 2 * w)
    {f : MvPolynomial (Option (Fin 3)) k} (hf0 : f ≠ 0)
    (hf : f ∈ restrictSupport k (region h t (2 * w)))
    {g' : MvPolynomial (region α β (2 * g)) k} (hg'deg : g'.totalDegree ≤ b)
    (hg' : ∀ P ∈ ((Ideal.span {f}).comap (monomialMap k (region α β (2 * g)))).minimalPrimesFinset,
      g' ∉ P) :
    ∑ P ∈ ((Ideal.span {f}).comap (monomialMap k (region α β (2 * g)))).minimalPrimesFinset,
        ∑ Q ∈ (P ⊔ Ideal.span {g'}).minimalPrimesFinset, affineDegree Q ≤
      (b : ℚ) * regionDegree α β g h t w := by
  calc _ ≤ ∑ P ∈ ((Ideal.span {f}).comap (monomialMap k (region α β (2 * g)))).minimalPrimesFinset,
        (b : ℚ) * affineDegree P := by
        refine Finset.sum_le_sum fun P hP => ?_
        have := (Ideal.mem_minimalPrimesFinset.mp hP).isPrime
        exact principalCut_sum_affineDegree_minimalPrimes_le (hg' P hP) hg'deg
    _ = (b : ℚ) * ∑ P ∈ ((Ideal.span {f}).comap
        (monomialMap k (region α β (2 * g)))).minimalPrimesFinset, affineDegree P := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_affineDegree_minimalPrimes_comap_region_le hα hg hgβ hcase hf0 hf)
        (Nat.cast_nonneg _)

end

end ProximityGap.S16L30Region

#print axioms ProximityGap.S16L30Region.natDegree_minimalPrimes_comap_region
#print axioms ProximityGap.S16L30Region.natDegree_twoCut
#print axioms ProximityGap.S16L30Region.sum_affineDegree_twoCut_region_le
