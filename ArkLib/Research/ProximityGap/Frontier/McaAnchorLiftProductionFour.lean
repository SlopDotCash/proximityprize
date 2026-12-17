/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftNorm
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftMassFour
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftPaletteFour
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftAveragingFour
import ArkLib.Research.ProximityGap.Frontier.BlsScalarSubgroup
import Batteries.Tactic.OpenPrivate

/-! # More half-rate anchor slots for smaller fields -/
set_option autoImplicit false
set_option maxRecDepth 10000
namespace ProximityGap.McaAnchorLift
open Code Finset ProximityPrize QuotientMaskSelections
open scoped NNReal ENNReal
open private normalize mask_spec from ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftNorm


private theorem select_gain {α β : Type} (S U : Finset α) (f : α → β) (hu : U ⊆ S)
    (hs : 104600000000000000000000000000000000000000 ≤ S.card)
    (hb : 39000000000000000000000000000000000000000 ≤ U.card)
    (pa : ∃ P : Finset β, P.card ≤ 654845 ∧ ∀ x ∈ S, f x ∈ P)
    (pb : ∃ P : Finset β, P.card ≤ 41665 ∧ ∀ x ∈ U, f x ∈ P)
    {k B : ℕ} (hk : k ≤ 654845)
    (hc : 654845 * (256 * (B+256)) ≤
      k * 104600000000000000000000000000000000000000 +
      (654845-k) * 39000000000000000000000000000000000000000) :
    ∃ A : Finset α, ∃ R : Finset β, A ⊆ S ∧ 256 * (B+256) ≤ A.card ∧
      R.card ≤ 41665+k ∧ ∀ x ∈ A, f x ∈ R := by
  classical
  obtain ⟨P,hP,cp⟩ := pa
  obtain ⟨Q,hQ,cq⟩ := pb
  obtain ⟨T,W,hT,hW,ht,ct⟩ := best_part (S \ U) P f
    (fun x hx => cp x (mem_sdiff.mp hx).1) hP hk
  have dis : Disjoint U T := disjoint_left.mpr fun _ hx ht' => (mem_sdiff.mp (hT ht')).2 hx
  refine ⟨U ∪ T,Q ∪ W,union_subset hu (hT.trans sdiff_subset),?_,?_,?_⟩
  · rw [card_union_of_disjoint dis]
    rw [card_sdiff_of_subset hu,Nat.mul_sub] at ht
    have hm := Nat.add_le_add (Nat.mul_le_mul_left k hs) (Nat.mul_le_mul_left (654845-k) hb)
    rw [Nat.sub_mul 654845 k U.card] at hm
    have hku := Nat.mul_le_mul_right U.card hk
    have := hc.trans hm
    omega
  · exact (card_union_le _ _).trans (Nat.add_le_add hQ hW)
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_left _ (cq x h)
    · exact mem_union_right _ (ct x h)

private theorem restrict_property {α : Type} {S A : Finset α} (h : A ⊆ S)
    {p : α → Prop} (hp : ∀ x ∈ S, p x) : ∀ x ∈ A, p x :=
  fun x hx => hp x (h hx)

private theorem filtered_palette {α β : Type} (S : Finset α) (f : α → β)
    (p : α → Prop) [DecidablePred p]
    (cover : ∃ P : Finset β, P.card ≤ 41665 ∧ ∀ x ∈ S, p x → f x ∈ P) :
    ∃ P : Finset β, P.card ≤ 41665 ∧ ∀ x ∈ S.filter p, f x ∈ P := by
  obtain ⟨Q,hQ,cq⟩ := cover
  exact ⟨Q,hQ,fun x hx => cq x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩

private theorem keep_small {q Bmax : ℕ} (hh : 256 ≤ Bmax) (hc : q / 2^128 ≤ Bmax) (hq : 256 < q) (hu : q < 2^256) :
    let B := q / 2^128
    ∃ L : ℕ, L < Bmax+256 ∧ 128 * (L+1).choose 2 < (q-256) * (L+1-B) := by
  intro B
  have hb : B * 2 ^ 128 ≤ q := Nat.div_mul_le_self _ _
  by_cases h : B < 256
  · exact ⟨2*B,by omega,SponsorPaddedDeepMca.room le_rfl (by decide) hq⟩
  have hB : B < 2^128 := by omega
  refine ⟨B+255,by omega,?_⟩
  rw [show B+255+1 = B+256 by omega, Nat.add_sub_cancel_left]
  have hq' : B*B ≤ q-256 := by
    have hmul := Nat.mul_le_mul_left B (show B+1 ≤ 2^128 by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hlt : (B+256)*(B+256-1) < (2*B)*(2*B) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show B+256 ≤ 2*B by omega))
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  rw [show 2*B*(2*B) = 4*(B*B) by ring] at hlt
  rw [Nat.choose_two_right]
  omega

variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F] [DecidableEq F]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2400000 in
private theorem cyclic_gain {m L k B gain : ℕ} [NeZero m] (hm : 0 < m) (hm' : m = 2^22)
    (g : Fˣ) (hu : orderOf g = m*(4*2^6))
    (hL : L < B+256)
    (hk : k ≤ 654845)
    (hc : 654845 * (256 * (B+256)) ≤
      k * 104600000000000000000000000000000000000000 +
      (654845-k) * 39000000000000000000000000000000000000000)
    (cap : (41665+k)*2*gain ≤ 2^22)
    (room : 128 * (L+1).choose 2 < (Fintype.card F-256) * (L+1-Fintype.card F/2^128))
    (δ : ℝ≥0)
    (hrad : (1-δ) * Fintype.card (Fin (4*2^6) × Fin m) ≤
      (((129+1)*m + (m-1) + m + gain : ℕ) : ℝ≥0)) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hu) ((129-1)*m) :
        Set (Fin (4*2^6) × Fin m → F)) δ := by
  classical
  obtain ⟨A,P,hA,mass,hcard,hP⟩ := select_gain masks (masks.filter fun x => cost 6 x ≤ 3)
    (fun x => (signatures 6 x).2) (filter_subset _ _) mass_all mass_three palette_all
    (filtered_palette masks (fun x => (signatures 6 x).2) (fun x => cost 6 x ≤ 3) palette_three) hk hc
  obtain ⟨family,K,c,v,hfam,hK,hS,hconst,hpos,hneg⟩ :=
    anchor_family (d := 6) (v := 7) (b := 129) (B := L) (by decide) hm g hu
      A P 192 (restrict_property hA mask_spec)
      hP (restrict_property hA omitted) ((Nat.mul_lt_mul_of_pos_left hL (by decide : 0 < 256)).trans_le mass)
  let a := ReservedFiberList.cyclicLabels hm g hu
  have hcap : K.card * gain ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin,hm']
    exact (Nat.mul_le_mul_right gain (hK.trans (Nat.mul_le_mul_right 2 hcard))).trans cap
  have hlow := locator_failure (I := Fin (4*2^6)) (J := Fin m) (B := Fintype.card F/2^128)
      (ReservedFiberList.cyclicDomain g hu) a
      (fun i => Units.ne_zero (g ^ (m * i.val))) (ReservedFiberList.cyclicDomain_pow hm g hu)
      0 128 192 (by decide) (by decide) (by decide) v K family c 129 gain (by decide)
      hS hconst hpos hneg hcap (by rw [hfam,Fintype.card_fin]; exact room)
      δ (by rw [Fintype.card_fin]; exact hrad)
  rw [Fintype.card_fin] at hlow
  exact (FourRateSmoothMca128.prize_band (Fintype.card F) Fintype.card_pos).2.trans_le hlow


set_option maxHeartbeats 2400000 in
/-- A field-specific budget allows more repetitions per anchor value. -/
theorem production_gain {k B gain : ℕ} (hk : k ≤ 654845) (hb : 256 ≤ B)
    (hc : 654845 * (256 * (B+256)) ≤
      k * 104600000000000000000000000000000000000000 +
      (654845-k) * 39000000000000000000000000000000000000000)
    (cap : (41665+k)*2*gain ≤ 2^22)
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2^30)
    (budget : Fintype.card F / 2^128 ≤ B)
    (field : Fintype.card F < 2^256) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (520093697-gain)) := by
  classical
  let m := 2^22
  have hm : 0 < m := by decide
  have hq : 256 < Fintype.card F := lt_of_lt_of_le (by rw [hn]; decide)
    (Fintype.card_le_of_embedding D)
  obtain ⟨L,hL,room⟩ := keep_small hb budget hq field
  have hd : prizeDimension (ι := I) 0 = (129-1)*m := by rw [prizeDimension,hn]; decide
  let δ := gridPt (ι := I) (520093697-gain)
  obtain ⟨g,hu,he⟩ := normalize D (m := 2^22) (d := 6) hn ((129-1)*m) δ
  rw [hd,epsMCA_interleaved_eq,he]
  refine cyclic_gain hm rfl g hu hL hk hc cap room δ ?_
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      show (4 * 2^6) * 2^22 = Fintype.card I by rw [hn]; decide]
    dsimp only [δ]
    rw [tsub_mul,one_mul,gridPt_mul_card,← Nat.cast_tsub,hn]
    exact_mod_cast (show 2^30-(520093697-gain) ≤ (129+1)*2^22+(2^22-1)+2^22+gain by omega)


/-- Four additional agreements across the full sponsor field range. -/
theorem production_four (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2^30)
    (field : Fintype.card F < 2^256) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) 520093693) :=
  production_gain (k := 482623) (B := 2^128) (gain := 4) (by decide) (by decide)
    (by decide) (by decide) D hn (by omega) field width

/-- On the lower half of the sponsor field range, 24 additional agreements. -/
theorem production_255 (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2^30)
    (field : Fintype.card F ≤ 2^255) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) 520093673) :=
  production_gain (k := 45716) (B := 2^127) (gain := 24) (by decide) (by decide)
    (by decide) (by decide) D hn (by omega) (by omega) width

/-- Up to and including the BLS12-381 scalar field, 45 additional agreements. -/
theorem production_bls (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2^30)
    (field : Fintype.card F ≤ BlsScalarSubgroup.P) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) 520093652) :=
  production_gain (k := 4938) (B := BlsScalarSubgroup.P/2^128) (gain := 45) (by decide) (by decide)
    (by decide) (by decide) D hn (Nat.div_le_div_right field) (field.trans_lt (by decide)) width

#print axioms production_gain
#print axioms production_four
#print axioms production_255
#print axioms production_bls
end ProximityGap.McaAnchorLift
