/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/

import ArkLib.Research.ProximityGap.Frontier.GradedStack
import ArkLib.Research.ProximityGap.Frontier.GradedQuotient

/-! # Quotient interpolation under a bound on local matrix ranks

The coefficient map is injective. It takes simultaneous solutions
to the first window with the required contact conditions. Only the
enlargement in each division step counts against the dimension surplus.
-/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Module
namespace ProximityGap.GradedCurvature
open scoped Matrix

variable {K ι J S : Type*} [Field K] [Fintype ι] [Fintype J] [CommRing S] [Algebra K S]

theorem quotient_of_rank (m : ι → ℕ) (x y : ι → K) (es : J → JetVariable 4 →₀ ℕ)
    {R : ℝ}
    (h : (∑ i, ((Matrix.of fun k j => localConstraintCoordinatesAt (m i) (x i) (y i)
      (monomial (es j) (1:K)) k).rank : ℝ)) ≤ R)
    (G : S) (C : Submodule K S) (V W : ℕ → Submodule K S) (N : ℕ)
    (hfin : ∀ i < N, FiniteDimensional K (W i))
    (hV : ∀ i < N, V (i+1) ≤ W i)
    (hW : ∀ i < N, ∀ Q : S, G * Q ∈ V i → Q ∈ W i)
    (hend : V N = ⊥)
    [FiniteDimensional K (V 0 ⊓ C : Submodule K S)]
    (φ : (J → K) →ₗ[K] S) (hφ : Function.Injective φ)
    (embed : ∀ u, (stack m x y es).mulVec u = 0 → φ u ∈ (V 0 ⊓ C : Submodule K S))
    (hsurplus : R + ((∑ i ∈ range N,
        (finrank K (W i) - finrank K (V (i+1)))) : ℕ) < (Fintype.card J : ℝ)) :
    ∃ i < N, ∃ Q ∈ V i, G^i * Q ∈ C ∧ ¬ G ∣ Q := by
  apply GradedQuotient.escape G C V W N hfin hV hW hend
  let A := stack m x y es
  let ψ : LinearMap.ker A.mulVecLin →ₗ[K] ↥(V 0 ⊓ C : Submodule K S) :=
    (φ.comp (LinearMap.ker A.mulVecLin).subtype).codRestrict _
      (fun u => embed u (LinearMap.mem_ker.mp u.2))
  have hinj : Function.Injective ψ := by
    intro u v e
    exact Subtype.ext (hφ (congrArg Subtype.val e))
  have hb := LinearMap.finrank_le_finrank_of_injective hinj
  exact lt_of_lt_of_le
    (Nat.cast_lt.mp (lt_of_add_lt_add_left (hsurplus.trans_le (kernel_dimension m x y es h)))) hb

#print axioms quotient_of_rank
end ProximityGap.GradedCurvature
