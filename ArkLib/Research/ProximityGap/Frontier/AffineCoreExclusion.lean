/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SharedCircuitPrice
import ArkLib.Data.CodingTheory.ProximityGap.InterleavedListMCACollapse

/-! # Actual affine full cores exclude exterior sites of exceptional witnesses

This file derives the local core-intersection charge directly from received rows
and Reed--Solomon membership. It does not assume a geometric incidence price.
-/
set_option autoImplicit false
namespace ProximityGap.AffineCoreExclusion
open Finset
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- The complete simultaneous agreement set of an affine codeword pair. -/
def core (u v a b : I → F) : Finset I := univ.filter fun i => a i = u i ∧ b i = v i

/-- A full core, not a truncated subset of a joint line. -/
def IsCore (D : I ↪ F) (u v : I → F) (K : Finset I) : Prop :=
  ∃ a ∈ ReedSolomon.code D 2, ∃ b ∈ ReedSolomon.code D 2, K = core u v a b

/-- All hits of the selected decoder at a particular label. -/
def hits (u v : I → F) (z : F) (f : I → F) : Finset I :=
  univ.filter fun i => f i = u i + z * v i

/-- Two full cores sharing two sites coincide. -/
theorem core_eq (D : I ↪ F) (u v : I → F) {K H : Finset I}
    (hK : IsCore D u v K) (hH : IsCore D u v H) (h : 2 ≤ (K ∩ H).card) : K = H := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hK
  obtain ⟨c,hc,d,hd,rfl⟩ := hH
  have ac : a = c := ReedSolomon.eq_of_agree_of_card_le ha hc h (by
    intro i hi
    exact (mem_filter.mp (mem_inter.mp hi).1).2.1.trans
      (mem_filter.mp (mem_inter.mp hi).2).2.1.symm)
  have bd : b = d := ReedSolomon.eq_of_agree_of_card_le hb hd h (by
    intro i hi
    exact (mem_filter.mp (mem_inter.mp hi).1).2.2.trans
      (mem_filter.mp (mem_inter.mp hi).2).2.2.symm)
  rw [ac,bd]

/-- The complete joint line is forced into a full decoder support by two hits. -/
theorem core_subset_hits (D : I ↪ F) (u v : I → F) {K : Finset I}
    (hK : IsCore D u v K) {z : F} {f : I → F}
    (hf : f ∈ ReedSolomon.code D 2) (h : 2 ≤ (K ∩ hits u v z f).card) :
    K ⊆ hits u v z f := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hK
  have eq : f = a + z • b := ReedSolomon.eq_of_agree_of_card_le hf
    ((ReedSolomon.code D 2).add_mem ha ((ReedSolomon.code D 2).smul_mem z hb)) h (by
      intro i hi
      obtain ⟨hu,hv⟩ := (mem_filter.mp (mem_inter.mp hi).1).2
      change f i = a i + z * b i
      rw [hu,hv]
      exact (mem_filter.mp (mem_inter.mp hi).2).2)
  intro i hi
  obtain ⟨hu,hv⟩ := (mem_filter.mp hi).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change f i = u i + z * v i
  rw [eq]
  change a i + z * b i = _
  rw [hu,hv]

/-- An exterior point of the same full core can hit at most one selected label. -/
theorem exterior_pin (D : I ↪ F) (u v : I → F) {K : Finset I}
    (hK : IsCore D u v K) (hk : 2 ≤ K.card) {z w : F} {f g : I → F}
    (hf : f ∈ ReedSolomon.code D 2) (hg : g ∈ ReedSolomon.code D 2)
    (sf : K ⊆ hits u v z f) (sg : K ⊆ hits u v w g)
    {i : I} (off : i ∉ K) (fi : i ∈ hits u v z f) (gi : i ∈ hits u v w g) : z = w := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hK
  have eq (c : F) (h : I → F) (hc : h ∈ ReedSolomon.code D 2)
      (ss : core u v a b ⊆ hits u v c h) : h = a + c • b :=
    ReedSolomon.eq_of_agree_of_card_le hc
      ((ReedSolomon.code D 2).add_mem ha ((ReedSolomon.code D 2).smul_mem c hb)) hk (by
        intro j hj
        have hrow := (mem_filter.mp (ss hj)).2
        have hh := (mem_filter.mp hj).2
        change h j = a j + c * b j
        rw [hh.1,hh.2]
        exact hrow)
  have fval : a i + z*b i = u i + z*v i := by
    simpa only [eq z f hf sf, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (mem_filter.mp fi).2
  have gval : a i + w*b i = u i + w*v i := by
    simpa only [eq w g hg sg, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (mem_filter.mp gi).2
  exact InterleavedMCACollapse.scalar_pin fval.symm gval.symm (fun h =>
    off (mem_filter.mpr ⟨mem_univ _,h⟩))

/-- An intersecting equal-size core cannot use the unique exterior hit of an
exceptional witness. This is the geometric exclusion behind the defect bound. -/
theorem neighbor_excluded (D : I ↪ F) (u v : I → F) {K H : Finset I} {r : ℕ}
    (hr : 3 ≤ r) (hK : IsCore D u v K) (hH : IsCore D u v H)
    (sizeK : K.card = r) (sizeH : H.card = r) (ne : K ≠ H)
    (meet : (K ∩ H).Nonempty) {z : F} {f : I → F}
    (hf : f ∈ ReedSolomon.code D 2) (sub : K ⊆ hits u v z f)
    (size : (hits u v z f).card = r+1) {i : I}
    (hi : i ∈ hits u v z f) (off : i ∉ K) : i ∉ H := by
  intro ih
  obtain ⟨j,hj⟩ := meet
  have ji : j ≠ i := fun eq => off (eq ▸ (mem_inter.mp hj).1)
  have two : 2 ≤ (H ∩ hits u v z f).card := by
    have ss : {j,i} ⊆ H ∩ hits u v z f := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hh
      · exact mem_inter.mpr ⟨(mem_inter.mp hj).2, sub (mem_inter.mp hj).1⟩
      · have : x=i := mem_singleton.mp hh
        subst x
        exact mem_inter.mpr ⟨ih,hi⟩
    simpa [ji] using card_le_card ss
  have hs := core_subset_hits D u v hH hf two
  have inter : (K ∩ H).card ≤ 1 := by
    by_contra! h
    exact ne (core_eq D u v hK hH (by omega))
  have bound := card_le_card (union_subset sub hs)
  have union := card_union_add_card_inter K H
  rw [sizeK,sizeH] at union
  rw [size] at bound
  omega

/-- The local exceptional-witness charge is derived from actual received rows.
`L` may be any chosen family of other full r-site cores meeting `K`.
For r=3 and n=32 this is `3|Z|+2|L|≤87`; for r=4 it is `4|Z|+3|L|≤112`. -/
theorem exceptional_capacity (D : I ↪ F) (u v : I → F) {K : Finset I} {r : ℕ}
    (hr : 3 ≤ r) (hK : IsCore D u v K) (sizeK : K.card = r)
    (L : Finset (Finset I))
    (cores : ∀ H ∈ L, IsCore D u v H ∧ H.card = r ∧ K ≠ H ∧ (K ∩ H).Nonempty)
    (Z : Finset F) (f : F → I → F)
    (witness : ∀ z ∈ Z, f z ∈ ReedSolomon.code D 2 ∧ K ⊆ hits u v z (f z) ∧
      (hits u v z (f z)).card = r+1) :
    r * Z.card + (r-1) * L.card ≤ r * (Fintype.card I-r) := by
  classical
  have extras (z : Z) : ∃ i, i ∈ hits u v z.val (f z.val) ∧ i ∉ K := by
    by_contra! none
    have c := card_le_card none
    rw [(witness z.val z.property).2.2,sizeK] at c
    omega
  choose x hx using extras
  let X : Finset I := univ.image x
  have xinj : Function.Injective x := by
    intro z w eq
    apply Subtype.ext
    exact exterior_pin D u v hK (by omega)
      (witness z.val z.property).1 (witness w.val w.property).1
      (witness z.val z.property).2.1 (witness w.val w.property).2.1
      (hx z).2 (hx z).1 (eq ▸ (hx w).1)
  have cardX : X.card = Z.card := by
    dsimp only [X]
    rw [card_image_of_injective _ xinj,card_univ,Fintype.card_coe]
  have dis : Disjoint K X := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨z,_,rfl⟩ := mem_image.mp hj
    exact (hx z).2 hi
  let A := univ \ (K ∪ X)
  have cardA : A.card = Fintype.card I-r-Z.card := by
    dsimp only [A]
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint dis,
      card_univ,sizeK,cardX]
    omega
  have total : r + Z.card ≤ Fintype.card I := by
    have h := card_le_card (subset_univ (K ∪ X))
    simpa only [card_union_of_disjoint dis,sizeK,cardX,card_univ] using h
  have anchor (H : L) : ∃ i, i ∈ K ∧ i ∈ H.val := by
    obtain ⟨i,hi⟩ := (cores H.val H.property).2.2.2
    exact ⟨i,(mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
  choose a ha using anchor
  have single (H : L) : (H.val ∩ K).card = 1 := by
    have positive := card_pos.mpr (cores H.val H.property).2.2.2
    have upper : (K ∩ H.val).card ≤ 1 := by
      by_contra! more
      exact (cores H.val H.property).2.2.1
        (core_eq D u v hK (cores H.val H.property).1 (by omega))
    rw [inter_comm]
    omega
  have remain (H : L) : (A.filter fun i => i ∈ H.val).card = r-1 := by
    have seteq : A.filter (fun i => i ∈ H.val) = H.val \ K := by
      ext i
      simp only [mem_filter,mem_sdiff,A,mem_univ,true_and,mem_union]
      constructor
      · tauto
      · rintro ⟨hi,hik⟩
        have nix : i ∉ X := by
          intro hix
          obtain ⟨z,_,rfl⟩ := mem_image.mp hix
          exact neighbor_excluded D u v hr hK (cores H.val H.property).1 sizeK
            (cores H.val H.property).2.1 (cores H.val H.property).2.2.1
            (cores H.val H.property).2.2.2 (witness z.val z.property).1
            (witness z.val z.property).2.1 (witness z.val z.property).2.2
            (hx z).1 (hx z).2 hi
        exact ⟨by tauto,hi⟩
    rw [seteq,card_sdiff, (cores H.val H.property).2.1,inter_comm K H.val,single H]
  have per_site (i : I) (hi : i ∈ A) :
      ((univ : Finset L).filter fun H => i ∈ H.val).card ≤ r := by
    rw [← sizeK]
    apply card_le_card_of_injOn (f := a)
    · intro H _
      exact (ha H).1
    · intro H hH G hG eq
      apply Subtype.ext
      apply core_eq D u v (cores H.val H.property).1 (cores G.val G.property).1
      have ia : i ≠ a H := by
        intro e
        apply (mem_sdiff.mp hi).2
        exact mem_union_left _ (e ▸ (ha H).1)
      have ss : {i,a H} ⊆ H.val ∩ G.val := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hh
        · exact mem_inter.mpr ⟨(mem_filter.mp hH).2,(mem_filter.mp hG).2⟩
        · have je := mem_singleton.mp hh
          subst j
          exact mem_inter.mpr ⟨(ha H).2,eq ▸ (ha G).2⟩
      simpa [ia] using card_le_card ss
  have count : (r-1)*L.card ≤ r*A.card := by
    calc
      _ = ∑ H : L, (A.filter fun i => i ∈ H.val).card := by
        simp only [remain,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
      _ = ∑ i ∈ A, ((univ : Finset L).filter fun H => i ∈ H.val).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _i ∈ A, r := sum_le_sum per_site
      _ = _ := by simp [Nat.mul_comm]
  rw [cardA] at count
  have split : r * (Fintype.card I-r) = r * (Fintype.card I-r-Z.card) + r*Z.card := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

#print axioms core_eq
#print axioms core_subset_hits
#print axioms exterior_pin
#print axioms neighbor_excluded
#print axioms exceptional_capacity
end ProximityGap.AffineCoreExclusion
