/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ProximityGap.MCAProjectiveEquivariance
import ArkLib.Research.ProximityGap.Frontier.DeepListMcaTransfer

/-! # Concurrent lines for a projected list

Choose the scaling of each group so that all projected lists avoid
each other and the origin. A further polynomial at the origin can
use all groups at once. The projective point at infinity gives a
second extra label if the scalar row has no global fit off the groups.
-/
set_option autoImplicit false
namespace ProximityGap.McaConcurrentLines
open Finset Polynomial Code MCAProjectiveEquivariance
open scoped NNReal ENNReal

variable {F I J : Type} [Field F] [Fintype F]

/-- The common point of the lines is kept available by using
dilations to separate the translated amplitudes. -/
theorem dilate (V : Finset F) (W : Finset J) (hv : 0 ∉ V)
    (h : W.card * V.card ^ 2 + 1 < Fintype.card F) :
    ∃ β : J → F, (∀ j ∈ W, β j ≠ 0) ∧
      Set.InjOn (fun a : J × F => β a.1 * a.2) ↑(W ×ˢ V) := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp⟩
  | @insert j W hj ih =>
    have h' : W.card * V.card ^ 2 + 1 < Fintype.card F :=
      lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (card_le_card (subset_insert j W))) _) h
    obtain ⟨β, hβ, hi⟩ := ih h'
    let T := (W ×ˢ (V ×ˢ V)).image fun a => β a.1 * a.2.2 / a.2.1
    have hT : (insert 0 T).card < (univ : Finset F).card := by
      apply lt_of_le_of_lt (card_insert_le _ _)
      apply lt_of_le_of_lt (Nat.add_le_add_right card_image_le 1)
      simpa only [card_product, card_univ, pow_two] using h'
    obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hT
    have bn : b ≠ 0 := fun e => hb (mem_insert.mpr (Or.inl e))
    have sep (l : J) (hl : l ∈ W) (x y : F) (hx : x ∈ V) (hy : y ∈ V) :
        b * x ≠ β l * y := by
      intro he
      have hx0 : x ≠ 0 := fun e => hv (e ▸ hx)
      apply hb
      exact mem_insert_of_mem (mem_image.mpr
        ⟨(l,x,y), mem_product.mpr ⟨hl, mem_product.mpr ⟨hx,hy⟩⟩,
          (eq_div_iff hx0).mpr he |>.symm⟩)
    refine ⟨fun i => if i = j then b else β i, ?_, ?_⟩
    · intro i hi'
      dsimp only
      split_ifs with he
      · exact bn
      exact hβ i ((mem_insert.mp hi').resolve_left he)
    rintro ⟨i,x⟩ ha ⟨l,y⟩ hb' he
    obtain ⟨hi',hx⟩ := mem_product.mp ha
    obtain ⟨hl,hy⟩ := mem_product.mp hb'
    dsimp at hi' hl hx hy he
    rcases mem_insert.mp hi' with rfl | hiW <;> rcases mem_insert.mp hl with rfl | hlW
    · simpa [mul_right_inj' bn] using he
    · have hn : l ≠ i := by rintro rfl; contradiction
      exact (sep l hlW x y hx hy (by simpa [hn] using he)).elim
    · have hn : i ≠ l := by rintro rfl; contradiction
      exact (sep i hiW y x hy hx (by simpa [hn] using he.symm)).elim
    · have h₁ : i ≠ j := by rintro rfl; contradiction
      have h₂ : l ≠ j := by rintro rfl; contradiction
      exact hi (mem_product.mpr ⟨hiW,hx⟩) (mem_product.mpr ⟨hlW,hy⟩)
        (by simpa [h₁,h₂] using he)

variable [Fintype I] [Nonempty I]

/-- For any linear code, an unused affine challenge lets the point
at infinity join a prescribed collection of finite challenges. -/
theorem includeInfinity (C : Submodule F (I → F)) (δ : ℝ≥0)
    (u v : I → F) (T : Finset F) (room : T.card < Fintype.card F)
    (finite : ∀ t ∈ T, mcaEvent (F := F) (C : Set (I → F)) δ u v t)
    (infty : mcaEventProj (F := F) (C : Set (I → F)) δ u v 0 1) :
    ((T.card + 1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) (C : Set (I → F)) δ := by
  classical
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset F).card by simpa using room)
  let f := fun t : F => (t-c)⁻¹
  have nz (t : F) (ht : t ∈ T) : f t ≠ 0 :=
    inv_ne_zero (sub_ne_zero.mpr (fun e => hc (e ▸ ht)))
  have ne : (0:F) ∉ T.image f := by
    intro h
    obtain ⟨t, ht, he⟩ := mem_image.mp h
    exact nz t ht he
  have inj : Function.Injective f := by
    intro x y he
    simpa [f] using he
  have size : (insert 0 (T.image f)).card = T.card+1 := by
    rw [card_insert_of_notMem ne, card_image_of_injective _ inj]
  rw [← size]
  apply MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set
    (C : Set (I → F)) δ ![(0:F) • u + (1:F) • v, (1:F) • u + c • v] _
  intro γ hγ
  have det : (0:F)*c-1*1 ≠ 0 := by simp
  apply (mcaEventProj_one_gamma _ _ _ _ _).mp
  apply (mcaEventProj_row_mix C det δ u v 1 γ).mpr
  rcases mem_insert.mp hγ with rfl|hg
  · simpa using infty
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hg
  have ht' := (mcaEventProj_one_gamma _ _ _ _ _).mpr (finite t ht)
  have ht0 : t - c ≠ 0 := sub_ne_zero.mpr (fun e => hc (e ▸ ht))
  have eq : (1:F)*1 + f t*c = f t*t := by
    have aux : f t * (t - c) = 1 := inv_mul_cancel₀ ht0
    rw [mul_sub] at aux
    linear_combination -aux
  rw [eq, one_mul, zero_add]
  exact (mcaEventProj_smul C (nz t ht) δ u v 1 t).mpr ht'

omit [Fintype F] [Fintype I] [Nonempty I] in
/-- The zeros property of a Reed–Solomon code used by the transfer. -/
theorem uniqueRS (D : I ↪ F) (k : ℕ) (hk : 0 < k)
    (w : I → F) (hw : w ∈ ReedSolomon.code D k)
    (S : Finset I) (hs : k ≤ S.card) (hz : ∀ i ∈ S, w i = 0) : w = 0 := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨p,hp,he⟩ := ReedSolomon.mem_code_iff_eval_of_ne_zero.mp hw
  have eq : p = 0 := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S D.injective.injOn
    · apply degree_le_natDegree.trans_lt
      exact_mod_cast (hp.trans_le hs)
    · simp
    · intro i hi
      rw [he i, hz i hi, eval_zero]
  funext i
  simpa [eq] using (he i).symm

variable [DecidableEq J] [DecidableEq I]

/-- A list of noncentral amplitudes on disjoint groups gives its
entire size plus two if the central message fits the union of the
groups and still has at least k hits on the ordinary region. -/
theorem transfer (C : Submodule F (I → F)) (k : ℕ)
    (zeros : ∀ w ∈ C, ∀ S : Finset I, k ≤ S.card → (∀ i ∈ S, w i = 0) → w = 0)
    (V : Finset F) (W : Finset J) (L : Finset (J × F))
    (hv : 0 ∉ V) (hL : L ⊆ W ×ˢ V) (nonempty : L.Nonempty)
    (room : W.card * V.card ^ 2 + 1 < Fintype.card F)
    (space : L.card + 1 < Fintype.card F)
    (O R S₀ : Finset I) (S : J × F → Finset I) (group : I → J)
    (u H p₀ : I → F) (p : J × F → I → F)
    (hd : Disjoint O R) (hg : ∀ i ∈ R, group i ∈ W) (hn : ∀ i ∈ R, H i ≠ 0)
    (ho : S₀ ⊆ O) (hk : k ≤ S₀.card) (hc : p₀ ∈ C)
    (hf : ∀ i ∈ S₀ ∪ R, p₀ i = u i)
    (hs : ∀ a ∈ L, S a ⊆ O ∧ k ≤ (S a).card ∧ p a ∈ C ∧ ∀ i ∈ S a, p a i = u i)
    (proj : ∀ a ∈ L, ∀ i ∈ R, group i = a.1 → p a i = u i + H i * a.2)
    (hit : ∀ a ∈ L, ∃ i ∈ R, group i = a.1)
    (δ : ℝ≥0) (big : ∀ A ∈ insert O (insert (S₀ ∪ R)
      (L.image fun a => S a ∪ R.filter (fun i => group i = a.1))),
      (1 - δ) * Fintype.card I ≤ (A.card : ℝ≥0)) :
    ((L.card + 2 : ℕ) : ℝ≥0∞) / Fintype.card F ≤ epsMCA (F := F) (C : Set (I → F)) δ := by
  classical
  obtain ⟨β,nz,inj⟩ := dilate V W hv room
  let t := fun a : J × F => β a.1 * a.2
  let v := fun i => if i ∈ R then H i / β (group i) else 0
  have off (i : I) (hi : i ∈ O) : v i = 0 := ite_eq_right (disjoint_left.mp hd hi)
  have onR (i : I) (hi : i ∈ R) : v i ≠ 0 := by
    simp only [v, ite_eq_left hi]
    exact div_ne_zero (hn i hi) (nz _ (hg i hi))
  have amp (a : J × F) (ha : a ∈ L) : a.2 ≠ 0 :=
    fun he => hv (he ▸ (mem_product.mp (hL ha)).2)
  have avoid : 0 ∉ L.image t := by
    intro hi
    obtain ⟨a,ha,he⟩ := mem_image.mp hi
    exact mul_ne_zero (nz _ (mem_product.mp (hL ha)).1) (amp a ha) he
  have size : (insert 0 (L.image t)).card = L.card + 1 := by
    rw [card_insert_of_notMem avoid, card_image_of_injOn (inj.mono hL)]
  have noJoint (A S' : Finset I) (sub : S' ⊆ O) (hcard : k ≤ S'.card)
      (sub' : S' ⊆ A) (x : I) (hx : x ∈ R) (hax : x ∈ A) :
      ¬ pairJointAgreesOn (C : Set (I → F)) A u v := by
    rintro ⟨_,_,w,hw,hw'⟩
    have eq := zeros w hw S' hcard
      (fun i hi => ((hw' i (sub' hi)).2).trans (off i (sub hi)))
    exact onR x hx (by rw [← (hw' x hax).2, eq]; rfl)
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨x,hx,hxg⟩ := hit a ha
  change (((L.card + 1) + 1 : ℕ) : ℝ≥0∞) / _ ≤ _
  rw [← size]
  apply includeInfinity C δ u v _ (size.trans_lt space)
  · intro γ hγ
    rcases mem_insert.mp hγ with rfl|hγ'
    · refine ⟨S₀ ∪ R, big _ (mem_insert_of_mem (mem_insert_self _ _)),
        ⟨p₀,hc,?_⟩, noJoint _ _ ho hk subset_union_left x hx (mem_union_right _ hx)⟩
      intro i hi
      simp [hf i hi]
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hγ'
    obtain ⟨hsub,hks,hp,fit⟩ := hs b hb
    obtain ⟨y,hy,hyg⟩ := hit b hb
    let P := R.filter fun i => group i = b.1
    refine ⟨S b ∪ P, big _ (mem_insert_of_mem (mem_insert_of_mem
      (mem_image.mpr ⟨b,hb,rfl⟩))), ⟨p b,hp,?_⟩,
      noJoint _ _ hsub hks subset_union_left y hy
        (mem_union_right _ (mem_filter.mpr ⟨hy,hyg⟩))⟩
    intro i hi
    rcases mem_union.mp hi with h | h
    · simp [fit i h, off i (hsub h)]
    obtain ⟨hr,hgr⟩ := mem_filter.mp h
    have bn := nz _ (mem_product.mp (hL hb)).1
    simp only [proj b hb i hr hgr, v, ite_eq_left hr, t, smul_eq_mul, hgr]
    field_simp
  · refine ⟨O, big _ (mem_insert_self _ _), ⟨0,C.zero_mem,?_⟩, ?_⟩
    · intro i hi
      simp [off i hi]
    rintro ⟨w,hw,_,_,joint⟩
    have eq (z : I → F) (hz : z ∈ C) (T : Finset I) (sub : T ⊆ O)
        (ht : k ≤ T.card) (fit : ∀ i ∈ T, z i = u i) : z = w := by
      apply sub_eq_zero.mp
      exact zeros _ (C.sub_mem hz hw) T ht (fun i hi =>
        sub_eq_zero.mpr ((fit i hi).trans (joint i (sub hi)).1.symm))
    obtain ⟨sub,hk',hp,fit⟩ := hs a ha
    have same : p a = p₀ :=
      (eq _ hp _ sub hk' fit).trans (eq _ hc _ ho hk
        (fun i hi => hf i (mem_union_left _ hi))).symm
    have h := proj a ha x hx hxg
    rw [same, hf x (mem_union_right _ hx)] at h
    exact mul_ne_zero (hn x hx) (amp a ha) (by simpa using h.symm)

end ProximityGap.McaConcurrentLines

#print axioms ProximityGap.McaConcurrentLines.dilate
#print axioms ProximityGap.McaConcurrentLines.includeInfinity
#print axioms ProximityGap.McaConcurrentLines.uniqueRS
#print axioms ProximityGap.McaConcurrentLines.transfer
