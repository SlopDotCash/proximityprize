/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FibrePolynomial
import ArkLib.Research.ProximityGap.Frontier.LargeFibreClass
import ArkLib.Research.ProximityGap.Frontier.FibreCharacter

/-! # Separating large classes by a multiplicative shift

In a class with base F, each candidate has the form F + X^r Q(X^m).
It scores one hit for each matching site. No assumption of complete
agreement on any one fibre is required.
-/

set_option autoImplicit false
open Polynomial Finset
namespace ProximityGap.WeightedFibreJohnson

variable {K Y M : Type*} [Field K] [DecidableEq K] [Fintype Y] [Fintype M]

/-- Convert L polynomials on the quotient into a large class. -/
theorem ofQuotient (U : K → K) (F : K[X]) (D : Y × M ↪ K) (E : Y ↪ K)
    (m r a : ℕ) (nz : ∀ i, D i ≠ 0) (quot : ∀ y x, D (y,x)^m = E y)
    {L : ℕ} (Q : Fin L ↪ K[X]) (deg : ∀ i, 2*(Q i).natDegree < Fintype.card Y)
    (hit : ∀ i, a ≤ (univ.filter fun t : Y × M =>
      U (D t) = F.eval (D t) + D t ^ r * (Q i).eval (D t ^ m)).card) :
    Large (translated U F D r) a L := by
  refine ⟨fun i y => (Q i).eval (E y), Fintype.card Y / 2, by omega, ?_, ?_⟩
  · intro i
    apply (hit i).trans
    simp only [weight, card_filter, Fintype.sum_prod_type]
    refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
    have e : translated U F D r y x = (Q i).eval (E y) ↔
        U (D (y,x)) = F.eval (D (y,x)) + D (y,x)^r * (Q i).eval (D (y,x)^m) := by
      rw [translated, div_eq_iff (pow_ne_zero r (nz _)), sub_eq_iff_eq_add, quot y x,
        mul_comm, add_comm]
    simp only [e]
    exact le_rfl
  · intro i j hij
    let S := univ.filter fun y => (Q i).eval (E y) = (Q j).eval (E y)
    have hp : Q i - Q j ≠ 0 := sub_ne_zero.mpr (Q.injective.ne hij)
    have he : (S.map E).card ≤ (Q i - Q j).natDegree := by
      apply card_le_degree_of_subset_roots
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      rw [mem_roots hp, IsRoot, eval_sub, sub_eq_zero]
      exact (mem_filter.mp hy).2
    rw [card_map] at he
    have hd := he.trans (natDegree_sub_le (Q i) (Q j))
    change S.card ≤ _
    have hi := deg i
    have hj := deg j
    omega

/-- Two large classes must have the same twisted difference under a shift. -/
theorem sameShift [Fintype K] (U : K → K) (F G : K[X]) (D : Y × M ↪ K)
    (r : ℕ) (σ : Equiv.Perm M) {τ : K} {k a L : ℕ}
    (shift : ∀ y x, D (y, σ x) = τ * D (y, x)) (nz : ∀ i, D i ≠ 0)
    (rate : 2*k ≤ Fintype.card Y * Fintype.card M)
    (cut : 7*(L+1)*(Fintype.card Y * Fintype.card M)^2 ≤ 16*L*a^2)
    (hF : F.natDegree < k) (hG : G.natDegree < k)
    (hf : Large (translated U F D r) a L) (hg : Large (translated U G D r) a L) :
    (F-G).comp (C τ * X) = C (τ^r)*(F-G) := by
  by_contra ne
  have low := rate.trans (hf.common hg σ cut)
  have up := simultaneous_lt U F G D r σ shift nz hF hG ne
  change 2*k ≤ 2 * simultaneous U F G D r σ at low
  omega

/-- For any fibre size m dividing the dimension, two bases admitting
such lists can differ only at exponents in one residue class. -/
theorem sameResidue [Fintype K] (U : K → K) (F G : K[X]) (D : Y × M ↪ K)
    (E : Y ↪ K) (r m : ℕ) (σ : Equiv.Perm M) {τ : K} {k a L : ℕ}
    (hτ : τ ≠ 0) (ord : orderOf τ = m)
    (shift : ∀ y x, D (y, σ x) = τ * D (y, x)) (nz : ∀ i, D i ≠ 0)
    (quot : ∀ y x, D (y,x)^m = E y)
    (rate : 2*k ≤ Fintype.card Y * Fintype.card M)
    (cut : 7*(L+1)*(Fintype.card Y * Fintype.card M)^2 ≤ 16*L*a^2)
    (hF : F.natDegree < k) (hG : G.natDegree < k)
    (P Q : Fin L ↪ K[X])
    (hp : ∀ i, 2*(P i).natDegree < Fintype.card Y)
    (hq : ∀ i, 2*(Q i).natDegree < Fintype.card Y)
    (hitF : ∀ i, a ≤ (univ.filter fun t : Y × M =>
      U (D t) = F.eval (D t) + D t ^ r * (P i).eval (D t ^ m)).card)
    (hitG : ∀ i, a ≤ (univ.filter fun t : Y × M =>
      U (D t) = G.eval (D t) + D t ^ r * (Q i).eval (D t ^ m)).card) :
    ∀ j ∈ (F-G).support, j % m = r % m := by
  have e := sameShift U F G D r σ shift nz rate cut hF hG
    (ofQuotient U F D E m r a nz quot P hp hitF)
    (ofQuotient U G D E m r a nz quot Q hq hitG)
  simpa only [ord] using (comp_scale_iff_support (F-G) r hτ).mp e

#print axioms sameResidue
#print axioms ofQuotient
#print axioms sameShift
end ProximityGap.WeightedFibreJohnson
