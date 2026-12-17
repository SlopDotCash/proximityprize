/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineCoreDegreeCharge

/-! # At most 1538 actual affine MCA labels at four agreements on 32 sites

All full-core and exceptional-support charges are proved from the received rows.
-/
set_option autoImplicit false
namespace ProximityGap.AffineFourHitBound
open Finset AffineCoreExclusion
open scoped NNReal
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

def Fits (D : I ↪ F) (v : I → F) (S : Finset I) : Prop :=
  ∃ b ∈ ReedSolomon.code D 2, ∀ i ∈ S, b i = v i

theorem fits_mono (D : I ↪ F) (v : I → F) {S T : Finset I}
    (h : Fits D v T) (sub : S ⊆ T) : Fits D v S := by
  obtain ⟨b,hb,eq⟩ := h
  exact ⟨b,hb,fun i hi => eq i (sub hi)⟩

theorem fits_core (D : I ↪ F) (u v : I → F) {K : Finset I}
    (h : IsCore D u v K) : Fits D v K := by
  obtain ⟨a,_,b,hb,rfl⟩ := h
  exact ⟨b,hb,fun _ hi => (mem_filter.mp hi).2.2⟩

/-- A fitting codimension-one support inside a nonjoint full support is a full core. -/
theorem fitting_support_full (D : I ↪ F) (u v : I → F) {z : F} {f : I → F} {r : ℕ}
    (hf : f ∈ ReedSolomon.code D 2) (size : (hits u v z f).card = r+1)
    (bad : ¬ Fits D v (hits u v z f)) {T : Finset I}
    (ht : T.card = r) (sub : T ⊆ hits u v z f) (fit : Fits D v T) :
    IsCore D u v T := by
  obtain ⟨b,hb,eb⟩ := fit
  let a := f-z • b
  have ha : a ∈ ReedSolomon.code D 2 :=
    (ReedSolomon.code D 2).sub_mem hf ((ReedSolomon.code D 2).smul_mem z hb)
  let K := core u v a b
  have tk : T ⊆ K := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,eb i hi⟩
    change f i-z*b i=u i
    rw [eb i hi,(mem_filter.mp (sub hi)).2]
    ring
  have ks : K ⊆ hits u v z f := by
    intro i hi
    obtain ⟨hu,hv⟩ := (mem_filter.mp hi).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change f i-z*b i=u i at hu
    rw [hv] at hu
    linear_combination hu
  have upper : K.card ≤ r := by
    have le := card_le_card ks
    rw [size] at le
    by_contra! more
    have eq : K=hits u v z f := eq_of_subset_of_card_le ks (by omega)
    apply bad
    exact ⟨b,hb,fun i hi => (mem_filter.mp (eq ▸ hi)).2.2⟩
  have eq : T=K := eq_of_subset_of_card_le tk (by omega)
  exact ⟨a,ha,b,hb,eq⟩

/-- The four-hit specialization. -/
theorem fitting_triple_full (D : I ↪ F) (u v : I → F) {z : F} {f : I → F}
    (hf : f ∈ ReedSolomon.code D 2) (size : (hits u v z f).card = 4)
    (bad : ¬ Fits D v (hits u v z f)) {T : Finset I}
    (ht : T.card = 3) (sub : T ⊆ hits u v z f) (fit : Fits D v T) :
    IsCore D u v T := fitting_support_full D u v hf size bad ht sub fit

theorem two_folds (D : I ↪ F) (u v : I → F) {z w : F}
    (ne : z ≠ w) {f g : I → F} (hf : f ∈ ReedSolomon.code D 2)
    (hg : g ∈ ReedSolomon.code D 2) {T : Finset I}
    (sf : T ⊆ hits u v z f) (sg : T ⊆ hits u v w g) : Fits D v T := by
  refine ⟨(z-w)⁻¹ • (f-g),
    (ReedSolomon.code D 2).smul_mem _ ((ReedSolomon.code D 2).sub_mem hf hg),?_⟩
  intro i hi
  change (z-w)⁻¹ * (f i-g i)=v i
  rw [(mem_filter.mp (sf hi)).2,(mem_filter.mp (sg hi)).2]
  rw [show u i+z*v i-(u i+w*v i)=(z-w)*v i by ring]
  exact inv_mul_cancel_left₀ (sub_ne_zero.mpr ne) _

/-- The full-support family theorem has no incidence hypotheses. -/
theorem family_bound (D : I ↪ F) (u v : I → F) (hn : Fintype.card I = 32)
    (Z : Finset F) (f : F → I → F)
    (witness : ∀ z ∈ Z, f z ∈ ReedSolomon.code D 2 ∧ 4 ≤ (hits u v z (f z)).card ∧
      ¬ Fits D v (hits u v z (f z))) : Z.card ≤ 1538 := by
  classical
  let L := ((univ : Finset I).powersetCard 3).filter (IsCore D u v)
  let S (z : F) := hits u v z (f z)
  let slots (z : F) := ((S z).powersetCard 3).filter fun T => ¬ Fits D v T
  let exceptional (K : Finset I) := Z.filter fun z => (S z).card=4 ∧ K ⊆ S z
  let e (z : F) := (L.filter fun K => (S z).card=4 ∧ K ⊆ S z).card
  have cores : ∀ K ∈ L, IsCore D u v K := fun _ h => (mem_filter.mp h).2
  have sizes : ∀ K ∈ L, K.card=3 := fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  have density (z : F) (hz : z ∈ Z) : ((S z).card-1).choose 2 ≤ (slots z).card := by
    exact CircuitDensity.detecting_density (ReedSolomon.code D 2 : Set (I → F)) v (S z) 2
      (fun _ hc _ hd _ hcard hag => ReedSolomon.eq_of_agree_of_card_le hc hd hcard hag)
      (card_pos.mp (by have h := (witness z hz).2.1; change 4 ≤ (S z).card at h; omega))
      (witness z hz).2.2
  have row (z : F) (hz : z ∈ Z) : 4 ≤ (slots z).card + e z := by
    have large : 4 ≤ (S z).card := (witness z hz).2.1
    by_cases exact : (S z).card=4
    · by_cases any : ∃ T ∈ (S z).powersetCard 3, Fits D v T
      · obtain ⟨T,hT,fit⟩ := any
        obtain ⟨sub,ct⟩ := mem_powersetCard.mp hT
        have full := fitting_triple_full D u v (witness z hz).1 exact (witness z hz).2.2 ct sub fit
        have member : T ∈ L.filter (fun K => (S z).card=4 ∧ K ⊆ S z) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ct⟩,full⟩,exact,sub⟩
        have ep : 0 < e z := card_pos.mpr ⟨T,member⟩
        have d := density z hz
        rw [exact] at d
        norm_num at d
        omega
      · have eq : slots z = (S z).powersetCard 3 := by
          apply filter_eq_self.mpr
          intro T hT fit
          exact any ⟨T,hT,fit⟩
        rw [eq,card_powersetCard,exact]
        norm_num
    · have d := (Nat.choose_le_choose 2 (show 4 ≤ (S z).card-1 by omega)).trans (density z hz)
      change 6 ≤ (slots z).card at d
      omega
  have dis : (↑Z : Set F).PairwiseDisjoint slots := by
    intro z hz w hw ne
    apply disjoint_left.mpr
    intro T hT hT'
    exact (mem_filter.mp hT).2 (two_folds D u v ne (witness z hz).1 (witness w hw).1
      (mem_powersetCard.mp (mem_filter.mp hT).1).1
      (mem_powersetCard.mp (mem_filter.mp hT').1).1)
  have disL : Disjoint L (Z.biUnion slots) := by
    apply disjoint_left.mpr
    intro T hT hT'
    obtain ⟨z,_,hs⟩ := mem_biUnion.mp hT'
    exact (mem_filter.mp hs).2 (fits_core D u v (cores T hT))
  have resource : (∑ z ∈ Z, (slots z).card)+L.card ≤ 4960 := by
    have sub : L ∪ Z.biUnion slots ⊆ (univ : Finset I).powersetCard 3 := by
      intro T hT
      rcases mem_union.mp hT with hl | hs
      · exact (mem_filter.mp hl).1
      · obtain ⟨z,_,hT⟩ := mem_biUnion.mp hs
        exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp hT).1).2⟩
    have h := card_le_card sub
    rw [card_union_of_disjoint disL,card_biUnion dis,card_powersetCard,card_univ,hn] at h
    have num : Nat.choose 32 3=4960 := by decide
    rw [num] at h
    omega
  have swap : ∑ K ∈ L, (exceptional K).card = ∑ z ∈ Z, e z := by
    simp only [exceptional,e,card_filter]
    rw [sum_comm]
  have local_price (K : Finset I) (hk : K ∈ L) :
      3 * (exceptional K).card + 2 * (neighbors L K).card ≤ 87 := by
    have h := exceptional_capacity D u v (r := 3) (by decide) (cores K hk) (sizes K hk)
      (neighbors L K) (fun H hh =>
        ⟨cores H (mem_filter.mp hh).1,sizes H (mem_filter.mp hh).1,
          (mem_filter.mp hh).2.1,(mem_filter.mp hh).2.2⟩)
      (exceptional K) f (fun z hz =>
        ⟨(witness z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2.2,(mem_filter.mp hz).2.1⟩)
    simpa only [hn,Nat.reduceSub,Nat.reduceMul] using h
  have nbound := three_core_charge D u v L hn cores sizes
  have rbound := sum_le_sum local_price
  have rows := sum_le_sum row
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rbound rows
  rw [swap] at rbound
  omega

open Classical in
/-- Unconditional actual bad-scalar count for every pair on an injective grid. -/
theorem mca_count_le [Fintype F] (D : I ↪ F) (hn : Fintype.card I = 32)
    (δ : ℝ≥0) (u v : I → F)
    (hδ : ∀ S : Finset I, (1-δ) * (Fintype.card I : ℝ≥0) ≤ S.card → 4 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤ 1538 := by
  classical
  let C := ReedSolomon.code D 2
  let Z := univ.filter (mcaEvent (F := F) (C : Set (I → F)) δ u v)
  have witness (z : F) (hz : z ∈ Z) :
      ∃ f ∈ C, 4 ≤ (hits u v z f).card ∧ ¬ Fits D v (hits u v z f) := by
    obtain ⟨T,ht,⟨f,hf,ef⟩,bad⟩ := (mem_filter.mp hz).2
    have sub : T ⊆ hits u v z f := fun i hi => mem_filter.mpr ⟨mem_univ _,ef i hi⟩
    refine ⟨f,hf,(hδ T ht).trans (card_le_card sub),?_⟩
    rintro ⟨b,hb,eb⟩
    apply bad
    refine ⟨f-z • b,C.sub_mem hf (C.smul_mem z hb),b,hb,fun i hi => ⟨?_,eb i (sub hi)⟩⟩
    change f i-z*b i=u i
    rw [ef i hi,eb i (sub hi)]
    ring
  choose! f hf hs hb using witness
  exact family_bound D u v hn Z f (fun z hz => ⟨hf z hz,hs z hz,hb z hz⟩)

#print axioms fitting_triple_full
#print axioms family_bound
#print axioms mca_count_le
end ProximityGap.AffineFourHitBound
