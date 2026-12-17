/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineFanoRowsKernel
import ArkLib.Research.ProximityGap.Frontier.AffineOddLocalKernel

/-! # The 1413 four-agreement bound on actual received rows in odd characteristic -/
set_option autoImplicit false
namespace ProximityGap.AffineOddMcaKernel
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds AffineGeometricMcaBound
open scoped NNReal
variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Field F] [DecidableEq F]

/-- The full geometric local surplus; the Fano obstruction is proved from the rows. -/
theorem four_surplus (h2 : (2:F) ≠ 0) (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) {S : Finset I} (hs : IsPlane D u v S) (big : 4 ≤ S.card) :
    108+17*(edges (localCores (cores D u v 3) S)).card ≤
      27*(triples D u v S).card+27*exceptional (cores D u v 3) 3 S := by
  classical
  let L := localCores (cores D u v 3) S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp (mem_filter.mp hK).1).2
  have sz : ∀ K ∈ L, K.card=3 := fun K hK =>
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hK).1).1).2
  have inside : ∀ K ∈ L, K ⊆ S := fun K hK => (mem_filter.mp hK).2
  have base := four_base D u v hs big
  change 108+17*(edges L).card ≤ _
  by_cases zero : (edges L).card=0
  · omega
  have pop := population_bounds D u v S L 3 (by decide) hc sz inside
  have flags := pair_flags D u v S L 3 hc sz inside
  have anchors := triangle_charge D u v S L 3 hc sz inside
  have den := edge_density D u v S 3 (Nat.pos_of_ne_zero zero)
  change 10 ≤ (triples D u v S).card+2 at den
  have ss := edge_sites D u v S 3 (Nat.pos_of_ne_zero zero)
  have upper : S.card ≤ 32 := by simpa [hn] using card_le_card (subset_univ S)
  have five : S.card=5 → L.card ≤ 2 := by
    intro cs
    apply AffineFiveHitBound.triple_packing_five S cs L inside sz
    intro K hk H hh ne
    by_contra! more
    exact ne (core_eq D u v (hc K hk) (hc H hh) (by omega))
  have seven : S.card=7 → L.card ≤ 6 := by
    intro cs
    have cap := pop.1
    rw [cs] at cap
    norm_num at cap
    by_contra! more
    have cl : L.card=7 := by omega
    have joint := AffineFanoRowsKernel.seven_cores_joint h2 D u v S L cs cl hc sz inside
    obtain ⟨_,_,_,_,_,_,bad⟩ := hs
    exact bad joint
  have nine : S.card=9 → L.card=10 → (edges L).card ≤ 88 := fun cs cl =>
    AffineOddLocalKernel.nine_star D u v S L cs cl hc sz inside
  have density := plane_density D u v hs (card_pos.mp (by omega))
  have price := AffineOddLocalKernel.local_price S.card L.card (edges L).card
    (triples D u v S).card ss upper pop.1 five seven nine
    (AffineOddLocalKernel.edges_even D u v L hc) pop.2.2 pop.2.1
    (by nlinarith [flags]) (by nlinarith [anchors]) density (by omega)
  omega

/-- At most 1413 nonjoint four-rich full planes in every odd-characteristic field. -/
theorem four_plane_count (h2 : (2:F) ≠ 0) (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) : (planes D u v 4).card ≤ 1413 := by
  classical
  let L := cores D u v 3
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp hK).2
  have sz : ∀ K ∈ L, K.card=3 := fun K hK => (mem_powersetCard.mp (mem_filter.mp hK).1).2
  have d3 := degree_tangent D u v L 3 3 hc sz
  have d4 := degree_tangent D u v L 4 3 hc sz
  have resource := triple_resource D u v L (t := 4) hc sz
  have collapse := collapse_sum D u v 3 4 (by decide)
  have rows := sum_le_sum (s := planes D u v 4) (fun S hs =>
    four_surplus h2 D u v hn (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rows
  rw [edge_partition D u v L (by decide) (by decide) hc sz] at rows
  rw [hn] at d3 d4 resource collapse
  change _+1*L.card ≤ 4960 at resource
  change 18*L.card ≤ (edges L).card+384 at d3
  change 24*L.card ≤ (edges L).card+640 at d4
  change 3* _+2*(edges L).card ≤ 87*L.card at collapse
  omega

open Classical in
/-- The bound uses the literal nonjoint MCA event on the supplied received pair. -/
theorem mca_four_count [Fintype F] (h2 : (2:F) ≠ 0) (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 4 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤1413 :=
  (mca_count_le_planes D u v 4 δ hδ).trans (four_plane_count h2 D u v hn)

#print axioms four_surplus
#print axioms four_plane_count
#print axioms mca_four_count
end ProximityGap.AffineOddMcaKernel
