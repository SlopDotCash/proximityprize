/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineLocalPriceCertificates

/-! # Fully geometric 705 and 1419 affine MCA bounds on 32 sites

Every input to the local integer certificate is derived from the received rows.
-/
set_option autoImplicit false
namespace ProximityGap.AffineGeometricMcaBound
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds AffineLocalPriceCertificates
open scoped NNReal
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- A local intersection edge forces at least 2r-1 sites. -/
theorem edge_sites (D : I ↪ F) (u v : I → F) (S : Finset I) (r : ℕ)
    (pos : 0 < (edges (localCores (cores D u v r) S)).card) : 2*r-1 ≤ S.card := by
  classical
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨⟨ke,he'⟩,ne,meet⟩ := (mem_filter.mp he).imp_left mem_product.mp
  have hk := (mem_filter.mp (mem_filter.mp ke).1).2
  have hh := (mem_filter.mp (mem_filter.mp he').1).2
  have ck := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp ke).1).1).2
  have ch := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he').1).1).2
  obtain ⟨a,ha⟩ := meet
  have ci : (e.1 ∩ e.2).card=1 := by
    rw [intersection_singleton D u v hk hh ne ha]; simp
  have cu := card_union_add_card_inter e.1 e.2
  rw [ck,ch,ci] at cu
  have le := card_le_card (union_subset (mem_filter.mp ke).2 (mem_filter.mp he').2)
  omega

/-- The sharp 113/39 four-core surplus follows from actual pair and anchor flags. -/
theorem five_surplus_sharp [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) {S : Finset I} (hs : IsPlane D u v S) (big : 5 ≤ S.card) :
    624+113*(edges (localCores (cores D u v 4) S)).card ≤
      78*(triples D u v S).card+156*exceptional (cores D u v 4) 4 S := by
  classical
  let L := localCores (cores D u v 4) S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp (mem_filter.mp hK).1).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hK =>
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hK).1).1).2
  have inside : ∀ K ∈ L, K ⊆ S := fun K hK => (mem_filter.mp hK).2
  have base := five_base D u v hs big
  change 624+113*(edges L).card ≤ _
  by_cases zero : (edges L).card=0
  · change _+113*(edges L).card ≤ _
    omega
  have pop := population_bounds D u v S L 4 (by decide) hc sz inside
  have flags := pair_flags D u v S L 4 hc sz inside
  have anchors := triangle_charge D u v S L 4 hc sz inside
  have den := edge_density D u v S 4 (Nat.pos_of_ne_zero zero)
  change 35 ≤ (triples D u v S).card+8 at den
  have ss := edge_sites D u v S 4 (Nat.pos_of_ne_zero zero)
  have upper : S.card ≤ 32 := by simpa [hn] using card_le_card (subset_univ S)
  have price := four_core_price S.card L.card (edges L).card (triples D u v S).card
    ss upper pop.1 pop.2.2 pop.2.1 flags anchors (by omega)
  omega

/-- The Fano-compatible 8/7 three-core surplus is also fully geometric. -/
theorem four_surplus_sharp [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) {S : Finset I} (hs : IsPlane D u v S) (big : 4 ≤ S.card) :
    28+4*(edges (localCores (cores D u v 3) S)).card ≤
      7*(triples D u v S).card+7*exceptional (cores D u v 3) 3 S := by
  classical
  let L := localCores (cores D u v 3) S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp (mem_filter.mp hK).1).2
  have sz : ∀ K ∈ L, K.card=3 := fun K hK =>
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hK).1).1).2
  have inside : ∀ K ∈ L, K ⊆ S := fun K hK => (mem_filter.mp hK).2
  have base := four_base D u v hs big
  change 28+4*(edges L).card ≤ _
  by_cases zero : (edges L).card=0
  · change _+4*(edges L).card ≤ _
    omega
  have pop := population_bounds D u v S L 3 (by decide) hc sz inside
  have flags := pair_flags D u v S L 3 hc sz inside
  have anchors := triangle_charge D u v S L 3 hc sz inside
  have den := edge_density D u v S 3 (Nat.pos_of_ne_zero zero)
  change 10 ≤ (triples D u v S).card+2 at den
  have ss := edge_sites D u v S 3 (Nat.pos_of_ne_zero zero)
  have upper : S.card ≤ 32 := by simpa [hn] using card_le_card (subset_univ S)
  have small : S.card=5 → L.card ≤ 2 := by
    intro cs
    apply AffineFiveHitBound.triple_packing_five S cs L inside sz
    intro K hk H hh ne
    by_contra! more
    exact ne (core_eq D u v (hc K hk) (hc H hh) (by omega))
  have price := three_core_price S.card L.card (edges L).card (triples D u v S).card
    ss upper pop.1 small pop.2.2 pop.2.1 flags anchors (by omega)
  omega

/-- The complete 705-plane bound, without local geometric assumptions. -/
theorem five_plane_count [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) : (planes D u v 5).card ≤ 705 := by
  classical
  let L := cores D u v 4
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp hK).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hK => (mem_powersetCard.mp (mem_filter.mp hK).1).2
  have d2 := degree_tangent D u v L 2 4 hc sz
  have d3 := degree_tangent D u v L 3 4 hc sz
  have resource := triple_resource D u v L (t := 5) hc sz
  have collapse := collapse_sum D u v 4 5 (by decide)
  have rows := sum_le_sum (s := planes D u v 5) (fun S hs =>
    five_surplus_sharp D u v hn (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rows
  rw [edge_partition D u v L (by decide) (by decide) hc sz] at rows
  rw [hn] at d2 d3 resource collapse
  change _+4*L.card ≤ 4960 at resource
  change 16*L.card ≤ (edges L).card+192 at d2
  change 24*L.card ≤ (edges L).card+384 at d3
  change 4* _+3*(edges L).card ≤ 112*L.card at collapse
  omega

/-- The complete 1419-plane bound, including characteristic two. -/
theorem four_plane_count [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) : (planes D u v 4).card ≤ 1419 := by
  classical
  let L := cores D u v 3
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp hK).2
  have sz : ∀ K ∈ L, K.card=3 := fun K hK => (mem_powersetCard.mp (mem_filter.mp hK).1).2
  have d3 := degree_tangent D u v L 3 3 hc sz
  have d4 := degree_tangent D u v L 4 3 hc sz
  have resource := triple_resource D u v L (t := 4) hc sz
  have collapse := collapse_sum D u v 3 4 (by decide)
  have rows := sum_le_sum (s := planes D u v 4) (fun S hs =>
    four_surplus_sharp D u v hn (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rows
  rw [edge_partition D u v L (by decide) (by decide) hc sz] at rows
  rw [hn] at d3 d4 resource collapse
  change _+1*L.card ≤ 4960 at resource
  change 18*L.card ≤ (edges L).card+384 at d3
  change 24*L.card ≤ (edges L).card+640 at d4
  change 3* _+2*(edges L).card ≤ 87*L.card at collapse
  omega

open Classical in
/-- Literal nonjoint MCA at five agreements has at most 705 labels. -/
theorem mca_five_count [Fintype F] [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 5 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤705 :=
  (mca_count_le_planes D u v 5 δ hδ).trans (five_plane_count D u v hn)

open Classical in
/-- Literal nonjoint MCA at four agreements has at most 1419 labels. -/
theorem mca_four_count [Fintype F] [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 4 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤1419 :=
  (mca_count_le_planes D u v 4 δ hδ).trans (four_plane_count D u v hn)

#print axioms five_plane_count
#print axioms four_plane_count
#print axioms mca_five_count
#print axioms mca_four_count
end ProximityGap.AffineGeometricMcaBound
