/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedChart
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Bivariate coefficients in the fourth-order forward chart

Embed the two variables as the parameter and the zeroth jet. In the
forward chart they become x + T and y + T Z₀. Translating the ordinate
first and then each parameter coefficient gives a finite support sum.
-/
set_option autoImplicit false
open Finset PolynomialDifferential MvPolynomial
open Polynomial (taylor)
noncomputable section
namespace ProximityGap.GradedChart

variable {K : Type} [Field K]

def embed (P : Polynomial (Polynomial K)) : DifferentialPolynomial K 4 :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X none)) (X (some 0)) P

theorem embed_eq_sum (P : Polynomial (Polynomial K)) :
    embed P = ∑ j ∈ P.support, ∑ u ∈ (P.coeff j).support,
      C ((P.coeff j).coeff u) * X none ^ u * X (some 0) ^ j := by
  simp only [embed, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum,
    Polynomial.sum_def, Finset.sum_mul]

private theorem shift_sum {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (a : R) (t : S) (P : Polynomial R) :
    P.eval₂ φ (φ a + t) = ∑ j ∈ (taylor a P).support, φ ((taylor a P).coeff j) * t ^ j := by
  have he : P.eval₂ φ (φ a + t) = (taylor a P).eval₂ φ t := by
    rw [Polynomial.taylor_apply, Polynomial.eval₂_comp, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_C, add_comm]
  rw [he, Polynomial.eval₂_eq_sum, Polynomial.sum_def]

theorem forward_embed (x y : K) (P : Polynomial (Polynomial K)) :
    forward x y (embed P) =
      ∑ j ∈ (taylor (Polynomial.C y) P).support,
        ∑ u ∈ (taylor x ((taylor (Polynomial.C y) P).coeff j)).support,
          C ((taylor x ((taylor (Polynomial.C y) P).coeff j)).coeff u) *
            X none ^ u * (X none * X (some 0)) ^ j := by
  let F := (forward x y).toRingHom
  let φ : Polynomial K →+* DifferentialPolynomial K 4 := Polynomial.eval₂RingHom C (X none)
  have hC : F.comp C = C := RingHom.ext fun b => (forward x y).commutes b
  have ht : F (X none) = C x + X none := forward_time x y
  have hy : (F.comp φ) (Polynomial.C y) = C y := by
    rw [RingHom.comp_apply]
    simp only [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact (forward x y).commutes y
  have hz : F (X (some 0)) = (F.comp φ) (Polynomial.C y) + X none * X (some 0) := by
    rw [hy]
    exact forward_value x y
  change F (P.eval₂ φ (X (some 0))) = _
  rw [Polynomial.hom_eval₂, hz, shift_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [RingHom.comp_apply]
  simp only [φ, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.hom_eval₂, hC, ht, shift_sum, Finset.sum_mul]

#print axioms embed_eq_sum
#print axioms forward_embed
end ProximityGap.GradedChart
