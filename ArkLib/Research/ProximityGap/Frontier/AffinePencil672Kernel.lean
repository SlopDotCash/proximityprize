/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffinePencilSparseKernel
/-! # The 672 five-agreement bound on actual rows outside characteristic three -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace ProximityGap.AffinePencil672Kernel
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds AffinePlaneCoreExclusion
  AffinePencilGeometryKernel AffinePencilSparseKernel
open scoped NNReal

/-- The thirteen-site exclusion and outside-pair triple supply close every
remaining integer obstruction to the anchored pencil price. -/
theorem local_price (s l w N T H : ℕ) (hs : 6 ≤ s) (upper : s ≤ 32)
    (small : s=13 → l ≤ 10)
    (covered : w ≤ s) (incidence : H+w=4*l) (pop : 4*l ≤ w*((s-1)/3))
    (pairs : N ≤ l*(l-1)) (stars : N ≤ 4*l*((s-1)/3-1))
    (flags : 2*(s-4)*l ≤ T) (anchors : 3*N ≤ 2*T)
    (density : (s-1).choose 2 ≤ T)
    (dense : (s-5).choose 2 < 3*l → 3*s.choose 3 ≤ 3*T+s.choose 2+6*l)
    (tangents : ∀ a : ℕ, a ≤ 10 → 8*a*l ≤ N+a*(a+1)*w) :
    8+13*H ≤ T+2*l*(s-4) := by
  have hl : l ≤ s*((s-1)/3)/4 := (Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa [Nat.mul_comm] using pop.trans (Nat.mul_le_mul_right _ covered))
  have t1 := tangents 1 (by decide)
  have t2 := tangents 2 (by decide)
  have t3 := tangents 3 (by decide)
  have t4 := tangents 4 (by decide)
  have t5 := tangents 5 (by decide)
  have t6 := tangents 6 (by decide)
  have t7 := tangents 7 (by decide)
  have t8 := tangents 8 (by decide)
  have t9 := tangents 9 (by decide)
  have t10 := tangents 10 (by decide)
  clear tangents
  interval_cases s <;> norm_num [Nat.choose] at pop stars flags density hl small dense
  all_goals interval_cases l <;> norm_num at pairs stars flags incidence dense t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 <;> omega

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Field F] [DecidableEq F]

/-- The sharp anchored-pencil price with every premise derived from actual rows. -/
theorem plane_price (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=32)
    (h3 : (3 : F) ≠ 0) {S : Finset I} (hs : IsPlane D u v S) (big : 5 ≤ S.card) :
    8+13*excess (localCores (cores D u v 4) S) ≤
      (triples D u v S).card+2*(localCores (cores D u v 4) S).card*(S.card-4) := by
  classical
  let L := localCores (cores D u v 4) S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hk => (mem_filter.mp (mem_filter.mp hk).1).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hk =>
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
  have inside : ∀ K ∈ L, K ⊆ S := fun K hk => (mem_filter.mp hk).2
  have pop := population_bounds D u v S L 4 (by decide) hc sz inside
  have cover := covered_population D u v S L hc sz inside
  have inc := excess_card L sz
  change 8+13*excess L ≤ (triples D u v S).card+2*L.card*(S.card-4)
  by_cases five : S.card=5
  · have base := five_base D u v hs big
    simp only [exceptional,five,Nat.reduceAdd,ite_true] at base
    change 8 ≤ (triples D u v S).card+2*L.card at base
    rw [five] at cover ⊢
    norm_num at cover ⊢
    omega
  · have flags := pair_flags D u v S L 4 hc sz inside
    have anchors := triangle_charge D u v S L 4 hc sz inside
    have den := plane_density D u v hs (card_pos.mp (by omega))
    have upper : S.card ≤ 32 := by simpa [hn] using card_le_card (subset_univ S)
    exact local_price S.card L.card (covered L).card (edges L).card
      (triples D u v S).card (excess L) (by omega) upper
      (fun hS => SmallCoreBounds.at_most_ten_cores_of_three_ne_zero D u v S L hS sz inside hc h3)
      cover.1 inc cover.2 pop.2.2 pop.2.1 (by nlinarith [flags])
      (by nlinarith [anchors]) den (fun h => dense_four_triples D u v hs h)
      (fun a _ => covered_tangent D u v L a hc sz)

/-- A complete bound on all full five-rich planes, with no local premises. -/
theorem five_plane_count (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=32)
    (h3 : (3 : F) ≠ 0) : (planes D u v 5).card ≤ 672 := by
  classical
  let L := cores D u v 4
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hk => (mem_filter.mp hk).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hk => (mem_powersetCard.mp (mem_filter.mp hk).1).2
  have res := triple_resource D u v L (t := 5) hc sz
  have cap := pencil_capacity D u v L 5 hc sz
  have cover := global_cover D u v L hc sz
  have inc := excess_card L sz
  have covered : (covered L).card ≤ 32 := by simpa [hn] using card_le_card (subset_univ (covered L))
  rw [hn] at res cap
  change _+4*L.card ≤ 4960 at res
  have rows := sum_le_sum (s := planes D u v 5) (fun S hs =>
    plane_price D u v hn h3 (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rows
  have cap' : (∑ S ∈ planes D u v 5, 2*(localCores L S).card*(S.card-4)) ≤ 2*(28*L.card) := by
    simpa only [Nat.reduceSub,mul_assoc,← mul_sum] using Nat.mul_le_mul_left 2 cap
  dsimp only [L] at res cap' cover inc covered rows
  omega

open Classical in
/-- Literal finite nonjoint MCA labels at five agreements have cap 672. -/
theorem mca_five_count [Fintype F] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (h3 : (3 : F) ≠ 0) (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 5 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤672 :=
  (mca_count_le_planes D u v 5 δ hδ).trans (five_plane_count D u v hn h3)

#print axioms local_price
#print axioms plane_price
#print axioms five_plane_count
#print axioms mca_five_count
end ProximityGap.AffinePencil672Kernel
