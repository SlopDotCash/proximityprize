/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffinePencilGeometryKernel
import ArkLib.Research.ProximityGap.Frontier.AffinePencilPriceKernel

/-! # At most 686 five-rich planes on 32 received sites, in every characteristic

All hypotheses in the local price are derived from actual full affine cores.
-/
set_option autoImplicit false
namespace ProximityGap.AffinePencilMcaKernel
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds
  AffinePencilGeometryKernel AffinePencilPriceKernel
open scoped NNReal
variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Field F] [DecidableEq F]

/-- The new local price on actual full planes, including the five-site exception. -/
theorem plane_price (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=32)
    {S : Finset I} (hs : IsPlane D u v S) (big : 5 ≤ S.card) :
    1248+1652*excess (localCores (cores D u v 4) S)+
      47*(edges (localCores (cores D u v 4) S)).card ≤
    156*(triples D u v S).card+312*(localCores (cores D u v 4) S).card*(S.card-4) := by
  classical
  let L := localCores (cores D u v 4) S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp (mem_filter.mp hK).1).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hK =>
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hK).1).1).2
  have inside : ∀ K ∈ L, K ⊆ S := fun K hK => (mem_filter.mp hK).2
  have pop := population_bounds D u v S L 4 (by decide) hc sz inside
  have cover := covered_population D u v S L hc sz inside
  have inc := excess_card L sz
  change 1248+1652*excess L+47*(edges L).card ≤
    156*(triples D u v S).card+312*L.card*(S.card-4)
  by_cases five : S.card=5
  · have base := five_base D u v hs big
    simp only [exceptional,five,Nat.reduceAdd,ite_true] at base
    change 8 ≤ (triples D u v S).card+2*L.card at base
    have nz : (edges L).card=0 := by
      exact Nat.eq_zero_of_le_zero (by
        simpa only [five,Nat.reduceSub,Nat.reduceDiv,mul_zero] using pop.2.1)
    rw [five] at pop cover ⊢
    norm_num at pop cover ⊢
    omega
  · have flags := pair_flags D u v S L 4 hc sz inside
    have anchors := triangle_charge D u v S L 4 hc sz inside
    have den := plane_density D u v hs (card_pos.mp (by omega))
    have upper : S.card ≤ 32 := by simpa [hn] using card_le_card (subset_univ S)
    have price := local_price S.card L.card (covered L).card (edges L).card
      (triples D u v S).card (excess L) (by omega) upper cover.1 inc cover.2
      pop.2.2 pop.2.1 (by nlinarith [flags]) (by nlinarith [anchors]) den
      (fun a _ => covered_tangent D u v L a hc sz)
    nlinarith [price]

/-- The universal full-plane count. No field, grid or local-price premise remains. -/
theorem five_plane_count (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=32) :
    (planes D u v 5).card ≤ 686 := by
  classical
  let L := cores D u v 4
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp hK).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hK => (mem_powersetCard.mp (mem_filter.mp hK).1).2
  have point (i : I) := site_price (degree L i) (by
    have h := site_degree D u v univ L 4 hc sz (fun _ _ => subset_univ _) i
    rw [card_univ,hn] at h
    omega)
  have site := sum_le_sum (s := (univ : Finset I)) (fun i _ => point i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,hn,nsmul_eq_mul] at site
  rw [degree_sum L sz,← neighbor_sum D u v L hc,← edges_card] at site
  change 2028*(4*L.card) ≤ 1652*excess L+47*(edges L).card+32*2592 at site
  have cover := global_cover D u v L hc sz
  have capacity := pencil_capacity D u v L 5 hc sz
  have resource := triple_resource D u v L (t := 5) hc sz
  rw [hn] at capacity resource
  change _+4*L.card ≤ 4960 at resource
  have rows := sum_le_sum (s := planes D u v 5) (fun S hs =>
    plane_price D u v hn (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rows
  rw [edge_partition D u v L (by decide) (by decide) hc sz] at rows
  have capacity' : (∑ S ∈ planes D u v 5, 312*(localCores L S).card*(S.card-4)) ≤
      312*(28*L.card) := by
    simpa only [Nat.reduceSub,mul_assoc,← mul_sum] using Nat.mul_le_mul_left 312 capacity
  dsimp only [L] at site cover capacity' resource rows
  omega

open Classical in
/-- Literal nonjoint MCA at five agreements has at most 686 finite labels. -/
theorem mca_five_count [Fintype F] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 5 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤686 :=
  (mca_count_le_planes D u v 5 δ hδ).trans (five_plane_count D u v hn)

#print axioms plane_price
#print axioms five_plane_count
#print axioms mca_five_count
end ProximityGap.AffinePencilMcaKernel
