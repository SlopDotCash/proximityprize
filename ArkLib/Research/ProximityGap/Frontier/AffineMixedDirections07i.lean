/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineMixedGeometry07i

/-! # Mixed direction prices and sixteen-site resources on actual received rows -/
set_option autoImplicit false
namespace ProximityGap.AffineMixedDirections07i
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds
  AffinePencilTransfer07h AffineTripleEnvelope07h AffineWeightedTransfer07h
  AffineMixedTransfer07h

/-- Maximum positive residual after pricing one three-core incidence at m. -/
def residual (s m : ℕ) : ℕ := (range 11).sup fun j => (j-m)*((s-1-3*j)/2)

/-- An exact integer point inequality, not a numerical optimization assumption. -/
theorem point_cross (s m r j : ℕ) (hj : j ≤ 10) (cap : 2*r+3*j ≤ s-1) :
    r*j ≤ m*r+residual s m := by
  by_cases small : j ≤ m
  · have h := Nat.mul_le_mul_left r small
    nlinarith
  have big : m ≤ j := by omega
  have rr : r ≤ (s-1-3*j)/2 := by omega
  have cost := Nat.mul_le_mul_left (j-m) rr
  have sup : (j-m)*((s-1-3*j)/2) ≤ residual s m :=
    Finset.le_sup (s := range 11) (f := fun j => (j-m)*((s-1-3*j)/2)) (mem_range.mpr (by omega))
  have split : j=m+(j-m) := by omega
  nlinarith

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- Every integer direction price transfers from local point capacity to real mixed edges. -/
theorem cross_price (D : I ↪ F) (u v : I → F) (S : Finset I)
    (hi : S.card ≤ 32) (m : ℕ) :
    (crossEdges (family D u v S 3) (family D u v S 4)).card ≤
      3*(family D u v S 3).card*m+
        ((family D u v S 4).biUnion id).card*residual S.card m := by
  classical
  let A := family D u v S 3
  let B := family D u v S 4
  let W := B.biUnion id
  have ca := family_core D u v S 3
  have cb := family_core D u v S 4
  have sa := family_size D u v S 3
  have sb := family_size D u v S 4
  have zero (i : I) (hi : i ∉ W) : degree B i=0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro K hk ik
    exact hi (mem_biUnion.mpr ⟨K,hk,ik⟩)
  have count : (crossEdges A B).card=∑ i ∈ W, degree A i*degree B i := by
    rw [cross_anchor_sum D u v A B ca cb (sizes_disjoint A B 3 4 (by decide) sa sb)]
    symm
    exact sum_subset (subset_univ _) (fun i _ hi => by rw [zero i hi,mul_zero])
  have each (i : I) : degree A i*degree B i ≤ m*degree A i+residual S.card m := by
    have cap := mixed_site_capacity D u v S i
    change 2*degree A i+3*degree B i ≤ S.card-1 at cap
    exact point_cross S.card m (degree A i) (degree B i) (by omega) cap
  have all := sum_le_sum (s := W) (fun i _ => each i)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← count] at all
  have deg : (∑ i ∈ W, degree A i) ≤ 3*A.card := by
    rw [← degree_sum A sa]
    exact sum_le_sum_of_subset (subset_univ W)
  dsimp [A,B,W] at all deg
  nlinarith

/-- Sixteen-site population and ordered-pair caps transferred without rounding loss. -/
theorem sixteen_resources (p : ℕ) [CharP F p] (hp : p=0 ∨ 7<p)
    (D : I ↪ F) (u v : I → F) (S : Finset I)
    (L : Finset (Finset I)) (hc : ∀ K ∈ L, IsCore D u v K)
    (sz : ∀ K ∈ L, K.card=4) (inside : ∀ K ∈ L, K ⊆ S)
    (cover : ∀ i ∈ S, 1 ≤ degree L i) (hs : S.card=16) :
    L.card ≤ 17 ∧ (edges L).card ≤ 4*(4*L.card-S.card)+24 := by
  classical
  refine ⟨SmallCoreBounds.at_most_seventeen_cores p hp D u v S L hs sz inside hc,?_⟩
  have h := SmallCoreBounds.core_intersecting_pairs_bound p hp D u v S L hs sz inside hc cover
  have eq : SmallFourLineIncidence.intersectingPairs L=edges L := by
    ext e
    simp only [SmallFourLineIncidence.intersectingPairs,edges,mem_filter,product_eq_sprod,mem_product,mem_offDiag]
    tauto
  rw [eq] at h
  have even : 2 ∣ (edges L).card := by
    rw [edges_card,neighbor_sum D u v L hc]
    exact dvd_sum (fun i _ => (Nat.even_mul_pred_self (degree L i)).two_dvd)
  omega

#print axioms point_cross
#print axioms cross_price
#print axioms sixteen_resources
end ProximityGap.AffineMixedDirections07i
