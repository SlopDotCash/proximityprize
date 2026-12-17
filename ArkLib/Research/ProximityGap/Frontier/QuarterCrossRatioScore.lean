/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

/-! # Scoring a cross ratio after removing common roots

A prescribed common factor can contain repeated roots. Additional cancellation
of degree g loses at most g marked points, so it increases the score lower
bound by at least g. We count the union of the three fibers.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterCrossRatioScore
open Finset Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- Sites on the three distinguished fibers of the pencil. -/
def targets (H : Finset F) (P Q : F[X]) : Finset F :=
  H.filter fun x => P.eval x = 0 ∨ Q.eval x = 0 ∨ P.eval x = Q.eval x

omit [DecidableEq F] in
/-- The cyclic products still form a pencil when the fourth function has
a denominator, even at a pole of that function. -/
theorem identity (A B C N L : F[X]) :
    (A - B) * (N - L*C) - (A - C) * (N - L*B) = (C - B) * (N - L*A) := by
  ring

/-- Cancel all common factors. The sites specified by M need only avoid the
known divisor W. The conclusion retains a credit for each extra degree lost. -/
theorem reduce_score (H M : Finset F) (P Q W : F[X]) (b : ℕ)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P ≠ Q)
    (degP : P.natDegree ≤ b) (degQ : Q.natDegree ≤ b)
    (left : W ∣ P) (right : W ∣ Q)
    (marked : M ⊆ targets H P Q) (avoid : ∀ x ∈ M, W.eval x ≠ 0) :
    ∃ U V : F[X], U ≠ 0 ∧ V ≠ 0 ∧ U ≠ V ∧ IsCoprime U V ∧
      let m := max U.natDegree V.natDegree
      m + W.natDegree ≤ b ∧
      M.card + m + W.natDegree ≤ (targets H U V).card + b := by
  let G := EuclideanDomain.gcd P Q
  have ng : G ≠ 0 := fun h => hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  obtain ⟨U, pu⟩ : G ∣ P := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨V, qv⟩ : G ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  obtain ⟨R, gr⟩ : W ∣ G := EuclideanDomain.dvd_gcd left right
  have nu : U ≠ 0 := fun h => hp (by rw [pu, h, mul_zero])
  have nv : V ≠ 0 := fun h => hq (by rw [qv, h, mul_zero])
  have nw : W ≠ 0 := fun h => ng (by rw [gr, h, zero_mul])
  have nr : R ≠ 0 := fun h => ng (by rw [gr, h, mul_zero])
  refine ⟨U, V, nu, nv, fun h => hne (by rw [pu, qv, h]), ?_, ?_⟩
  · refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    apply mul_left_cancel₀ ng
    calc
      _ = G * U * EuclideanDomain.gcdA P Q + G * V * EuclideanDomain.gcdB P Q := by ring
      _ = G * 1 := by rw [← pu, ← qv, mul_one]; exact (EuclideanDomain.gcd_eq_gcd_ab P Q).symm
  · have both : G.natDegree + max U.natDegree V.natDegree ≤ b := by
      rw [pu, natDegree_mul ng nu] at degP
      rw [qv, natDegree_mul ng nv] at degQ
      omega
    rw [gr, natDegree_mul nw nr] at both
    have lost : (M.filter fun x => R.eval x = 0).card ≤ R.natDegree := by
      let T := M.filter fun x => R.eval x = 0
      by_contra! h
      apply nr
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero R (f := fun x : T => (x : F))
        Subtype.val_injective (fun x => (mem_filter.mp x.property).2)
      simpa using h
    have kept : (M.filter fun x => ¬ R.eval x = 0).card ≤ (targets H U V).card := by
      apply card_le_card
      intro x hx
      obtain ⟨xm, rx⟩ := mem_filter.mp hx
      have gx : G.eval x ≠ 0 := by rw [gr, eval_mul]; exact mul_ne_zero (avoid x xm) rx
      obtain ⟨xh, hit⟩ := mem_filter.mp (marked xm)
      refine mem_filter.mpr ⟨xh, ?_⟩
      rw [pu, qv, eval_mul, eval_mul] at hit
      rcases hit with a | a | a
      · exact Or.inl ((mul_eq_zero.mp a).resolve_left gx)
      · exact Or.inr (Or.inl ((mul_eq_zero.mp a).resolve_left gx))
      · exact Or.inr (Or.inr (mul_left_cancel₀ gx a))
    have total := card_filter_add_card_filter_not (s := M) (fun x => R.eval x = 0)
    dsimp only
    omega

/-- A simple common root at each threefold site and a double common root at
each fourfold site. The degree and the marked sites are computed before
cancelling any further factors. -/
theorem marked_score (H M T : Finset F) (w : F → ℕ) (P Q : F[X]) (b : ℕ)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P ≠ Q)
    (degP : P.natDegree ≤ b) (degQ : Q.natDegree ≤ b)
    (left : ∀ x ∈ T, (X - C x) ^ w x ∣ P)
    (right : ∀ x ∈ T, (X - C x) ^ w x ∣ Q)
    (marked : M ⊆ targets H P Q) (avoid : Disjoint M T) :
    ∃ U V : F[X], U ≠ 0 ∧ V ≠ 0 ∧ U ≠ V ∧ IsCoprime U V ∧
      let m := max U.natDegree V.natDegree
      m + (∑ x ∈ T, w x) ≤ b ∧
      M.card + m + (∑ x ∈ T, w x) ≤ (targets H U V).card + b := by
  let W : F[X] := ∏ x ∈ T, (X - C x) ^ w x
  have dvdW (p : F[X]) (h : ∀ x ∈ T, (X - C x) ^ w x ∣ p) : W ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ h
    intro x _ y _ hxy
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hxy).isUnit).pow
  have nz : ∀ x ∈ M, W.eval x ≠ 0 := by
    intro x hx
    simp only [W, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    apply prod_ne_zero_iff.mpr
    intro y hy
    apply pow_ne_zero
    exact sub_ne_zero.mpr (fun h => disjoint_left.mp avoid hx (h.symm ▸ hy))
  have deg : W.natDegree = ∑ x ∈ T, w x := by
    unfold W
    rw [natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow _)]
    simp only [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [← deg]
  exact reduce_score H M P Q W b hp hq hne degP degQ (dvdW P left) (dvdW Q right) marked nz

/-- With four multiplicities, two marks and three units per common degree
save at least three times the agreement count minus the pair intersections.
The two extra nonnegative terms account for empty and fourfold sites. -/
theorem score_identity (v₀ v₁ v₂ v₃ v₄ : ℕ) :
    2*v₂ + 3*(v₃+2*v₄) + (v₂+3*v₃+6*v₄) + 3*(v₀+v₁+v₂+v₃+v₄) =
    3*(v₁+2*v₂+3*v₃+4*v₄) + 3*v₀ + 3*v₄ := by omega

#print axioms reduce_score
#print axioms marked_score
#print axioms score_identity

end ProximityGap.QuarterCrossRatioScore
