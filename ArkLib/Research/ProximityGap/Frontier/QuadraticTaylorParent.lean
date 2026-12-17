/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PositiveJetCoverRank

/-! # A common quadratic parent in second-order Taylor blocks

The quadratic from the written line/conic argument has higher output
order than its individual monomials. Multiples share one residual map;
their rank cost must not be counted separately for each monomial.
-/
set_option autoImplicit false
namespace ProximityGap.QuadraticTaylorParent
open MvPolynomial Module LinearMap
noncomputable section

/-- A parent subspace whose residual map controls its kernel saves dimensions. -/
theorem parent_rank {K V U W Z : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (T : V →ₗ[K] W) (parent : U →ₗ[K] V) (residual : U →ₗ[K] Z)
    (hinj : Function.Injective parent)
    (hker : LinearMap.ker residual ≤ LinearMap.ker (T.comp parent)) :
    finrank K (LinearMap.range T) + finrank K U ≤
      finrank K V + finrank K (LinearMap.range residual) := by
  let f : LinearMap.ker residual →ₗ[K] LinearMap.ker T :=
    (parent.comp (LinearMap.ker residual).subtype).codRestrict _ (by
      intro u
      exact hker u.property)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact hinj (congrArg Subtype.val hab)
  have hdim := LinearMap.finrank_le_finrank_of_injective hf
  have hT := T.finrank_range_add_finrank_ker
  have hR := residual.finrank_range_add_finrank_ker
  omega

variable {K : Type*} [CommRing K]

/-- Normalized homogeneous Taylor substitution `(u,v,w)=(V-B+E,V,B)`. -/
def taylor : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  bind₁ ![X 0 - X 1 + X 2, X 0, X 1]

/-- The quadratic parent in source coordinates. -/
def conic : MvPolynomial (Fin 3) K := X 0 * (X 1 + X 2) - X 1 ^ 2

/-- Cancellation raises the minimum output weight from zero to two. -/
theorem conic_image : taylor (conic : MvPolynomial (Fin 3) K) =
    X 2 * (X 0 + X 1) - X 1 ^ 2 := by
  simp [conic, taylor]
  ring

/-- The parent is nonzero over every nontrivial coefficient ring. -/
theorem conic_ne_zero [Nontrivial K] : (conic : MvPolynomial (Fin 3) K) ≠ 0 := by
  intro h
  have hh := congrArg (MvPolynomial.eval ![0,1,0]) h
  simp [conic] at hh

/-- Output weights on `(V,B,E)`. -/
def outputWeight : Fin 3 → ℕ := ![0,1,2]

/-- Every conic multiple has at least two units of output order per factor. -/
theorem conic_order (j : ℕ) :
    taylor (conic ^ j : MvPolynomial (Fin 3) K) ∈
      restrictWeightedOrder outputWeight (2 * j) := by
  rw [map_pow, conic_image]
  rw [Nat.mul_comm 2 j]
  apply pow_mem_restrictWeightedOrder
  apply Submodule.sub_mem
  · apply mul_mem_restrictWeightedOrder (a := 2) (b := 0)
    · exact X_mem_restrictWeightedOrder outputWeight (2 : Fin 3) (by decide)
    · rw [restrictWeightedOrder_zero]
      trivial
  · simpa using pow_mem_restrictWeightedOrder
      (X_mem_restrictWeightedOrder (R := K) outputWeight (1 : Fin 3)
        (by decide : 1 ≤ outputWeight 1)) 2

/-- A zero residual truncation remains zero after multiplication by a high-order parent. -/
theorem truncation_mul_eq_zero (w : Fin 3 → ℕ) (c s : ℕ)
    (P Q : MvPolynomial (Fin 3) K) (hP : P ∈ restrictWeightedOrder w s)
    (hQ : weightedTruncation w (c - s) Q = 0) :
    weightedTruncation w c (P * Q) = 0 := by
  apply (weightedTruncation_eq_zero_iff _ _ _).mpr
  exact restrictWeightedOrder_anti w (by omega)
    (mul_mem_restrictWeightedOrder hP ((weightedTruncation_eq_zero_iff _ _ _).mp hQ))

/-- The same residual coefficient system controls all multiples of one conic power. -/
theorem conic_truncation (j c : ℕ) (Q : MvPolynomial (Fin 3) K)
    (hQ : weightedTruncation outputWeight (c - 2 * j) (taylor Q) = 0) :
    weightedTruncation outputWeight c (taylor (conic ^ j * Q)) = 0 := by
  rw [map_mul]
  exact truncation_mul_eq_zero _ _ _ _ _ (conic_order j) hQ

/-- A single parent may contain many source rectangles; its residual rank is paid once. -/
theorem conic_parent_rank {F : Type*} [Field F]
    (S U : Submodule F (MvPolynomial (Fin 3) F)) [Module.Finite F S] [Module.Finite F U]
    (j c : ℕ) (hS : ∀ Q ∈ U, conic ^ j * Q ∈ S) :
    finrank F (LinearMap.range ((weightedTruncation outputWeight c).comp
      taylor.toLinearMap |>.domRestrict S)) + finrank F U ≤
    finrank F S + finrank F (LinearMap.range
      ((weightedTruncation outputWeight (c - 2 * j)).comp taylor.toLinearMap
        |>.domRestrict U)) := by
  let parent : U →ₗ[F] S := ((LinearMap.mulLeft F (conic ^ j)).domRestrict U).codRestrict S
    (fun Q => hS Q.val Q.property)
  apply parent_rank _ parent _
  · intro a b hab
    apply Subtype.ext
    exact mul_left_cancel₀ (pow_ne_zero j conic_ne_zero) (congrArg Subtype.val hab)
  · intro Q hQ
    exact conic_truncation j c Q.val hQ

/-- Common-parent rank bound for any polynomial with certified output order. -/
theorem polynomial_parent_rank {F : Type*} [Field F]
    (S U : Submodule F (MvPolynomial (Fin 3) F)) [Module.Finite F S] [Module.Finite F U]
    (P : MvPolynomial (Fin 3) F) (s c : ℕ) (hne : P ≠ 0)
    (horder : taylor P ∈ restrictWeightedOrder outputWeight s)
    (hS : ∀ Q ∈ U, P * Q ∈ S) :
    finrank F (LinearMap.range ((weightedTruncation outputWeight c).comp
      taylor.toLinearMap |>.domRestrict S)) + finrank F U ≤
    finrank F S + finrank F (LinearMap.range
      ((weightedTruncation outputWeight (c - s)).comp taylor.toLinearMap |>.domRestrict U)) := by
  let parent : U →ₗ[F] S := ((LinearMap.mulLeft F P).domRestrict U).codRestrict S
    (fun Q => hS Q.val Q.property)
  apply parent_rank _ parent _
  · intro a b hab
    exact Subtype.ext (mul_left_cancel₀ hne (congrArg Subtype.val hab))
  · intro Q hQ
    change weightedTruncation outputWeight c (taylor (P * Q.val)) = 0
    rw [map_mul]
    exact truncation_mul_eq_zero _ _ _ _ _ horder hQ

/-- A top-jet monomial times a conic power. -/
def parentPolynomial (i j : ℕ) : MvPolynomial (Fin 3) K := X 2 ^ i * conic ^ j

theorem parentPolynomial_ne_zero {F : Type*} [Field F] (i j : ℕ) :
    (parentPolynomial i j : MvPolynomial (Fin 3) F) ≠ 0 :=
  mul_ne_zero (pow_ne_zero i (MvPolynomial.X_ne_zero _)) (pow_ne_zero j conic_ne_zero)

theorem parentPolynomial_order (i j : ℕ) :
    taylor (parentPolynomial i j : MvPolynomial (Fin 3) K) ∈
      restrictWeightedOrder outputWeight (i + 2 * j) := by
  unfold parentPolynomial
  rw [map_mul, map_pow]
  apply mul_mem_restrictWeightedOrder
  · simpa [taylor] using pow_mem_restrictWeightedOrder
      (X_mem_restrictWeightedOrder (R := K) outputWeight (1 : Fin 3)
        (by decide : 1 ≤ outputWeight 1)) i
  · exact conic_order j

open ReedSolomon.HiddenDerivative PolynomialDifferential

/-- The same quadratic in the original source variables, including its location powers. -/
def unscaledParent : DifferentialPolynomial K 2 :=
  X (some 0) * X (some 1) + X none * X (some 0) * X (some 2) -
    X none * X (some 1) ^ 2

/-- Integral cancellation in the actual hidden-derivative substitution. -/
theorem unscaledParent_image :
    unscaledLocalSubstitution 2 (0:K) 0 unscaledParent =
      X (localT 2) * X (localE 2) * X (localY 0) +
        X (localT 2) ^ 2 * X (localE 2) * X (localY 1) -
        X (localT 2) ^ 3 * X (localY 1) ^ 2 := by
  have h1 := unscaledLocalSubstitution_Y_succ (R := K) 2 0 0 (0 : Fin 2)
  have h2 := unscaledLocalSubstitution_Y_succ (R := K) 2 0 0 (1 : Fin 2)
  simp only [show (0 : Fin 2).succ = (1 : Fin 3) from rfl] at h1
  simp only [show (1 : Fin 2).succ = (2 : Fin 3) from rfl] at h2
  simp [unscaledParent, map_sub, map_add, map_mul, map_pow, h1, h2,
    localCorrection, Fin.sum_univ_two]
  ring

/-- Each actual parent factor has contact order at least three. -/
theorem unscaledParent_order (j : ℕ) :
    unscaledLocalSubstitution 2 (0:K) 0 (unscaledParent ^ j) ∈
      restrictWeightedOrder (localContactWeight 2) (3 * j) := by
  rw [map_pow, unscaledParent_image, Nat.mul_comm 3 j]
  apply pow_mem_restrictWeightedOrder
  apply Submodule.sub_mem
  · apply Submodule.add_mem
    · have h := mul_mem_restrictWeightedOrder
        (mul_mem_restrictWeightedOrder
          (X_mem_restrictWeightedOrder (R := K) (localContactWeight 2)
            (localT 2) (by decide : 1 ≤ _))
          (X_mem_restrictWeightedOrder (R := K) (localContactWeight 2)
            (localE 2) (by decide : 2 ≤ _)))
        (X_mem_restrictWeightedOrder (R := K) (localContactWeight 2) (localY 0) (by decide : 0 ≤ _))
      exact h
    · have h := mul_mem_restrictWeightedOrder
        (mul_mem_restrictWeightedOrder
          (pow_mem_restrictWeightedOrder
            (X_mem_restrictWeightedOrder (R := K) (localContactWeight 2)
              (localT 2) (by decide : 1 ≤ _)) 2)
          (X_mem_restrictWeightedOrder (R := K) (localContactWeight 2)
            (localE 2) (by decide : 2 ≤ _)))
        (X_mem_restrictWeightedOrder (R := K) (localContactWeight 2) (localY 1) (by decide : 0 ≤ _))
      exact restrictWeightedOrder_anti _ (by decide : 3 ≤ 4) h
  · have h := mul_mem_restrictWeightedOrder
      (pow_mem_restrictWeightedOrder
        (X_mem_restrictWeightedOrder (R := K) (localContactWeight 2)
          (localT 2) (by decide : 1 ≤ _)) 3)
      (pow_mem_restrictWeightedOrder
        (X_mem_restrictWeightedOrder (R := K) (localContactWeight 2)
          (localY 1) (by decide : 0 ≤ _)) 2)
    exact h

#print axioms parent_rank
#print axioms conic_image
#print axioms conic_ne_zero
#print axioms conic_order
#print axioms conic_truncation
#print axioms conic_parent_rank
#print axioms polynomial_parent_rank
#print axioms parentPolynomial_ne_zero
#print axioms parentPolynomial_order
#print axioms unscaledParent_image
#print axioms unscaledParent_order
end
end ProximityGap.QuadraticTaylorParent
