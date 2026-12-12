/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftBase
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLift
import Batteries.Tactic.OpenPrivate

/-! # Two-anchor locator values and the resulting half-rate MCA bound -/
set_option autoImplicit false
set_option maxRecDepth 10000
namespace ProximityGap.McaAnchorLift
open Code Finset Polynomial ProximityPrize
open QuotientSignatureCensus QuotientMaskSelections QuotientMaskBudget
open QuotientMaskPositions QuotientMaskNorms CarbonListConstBaseObstructions
open scoped NNReal ENNReal BigOperators

open private genNegNorm gen_tree genWeights root_nodeOK
     genLoc gen_loc_sq genBucket even_genExpSum genSubset_card genSubset_injective
    genSubset_omits quotient_half_turn from ArkLib.Research.ProximityGap.Frontier.CarbonListConstBaseObstructions

variable {F : Type} [Field F]

private theorem gen_neg_sq (d : ℕ) (z : F) (hz : z ^ (2 * 2 ^ d) = -1) (m : Mask d) :
    (genLoc d z (-1) m) ^ 2 = z ^ (genExpSum d m) *
      powered d (genWeights (4 * 2 ^ d) z d (2 ^ d)) (signatures d m).2 := by
  have hzM : z ^ (4 * 2 ^ d) = 1 := by
    rw [show 4 * 2 ^ d = (2 * 2 ^ d) * 2 by ring, pow_mul, hz, neg_one_sq]
  have hsq (i : Fin (4 * 2 ^ d)) :
      (-1 - z ^ i.val) ^ 2 = (z ^ i.val) * genNegNorm (4 * 2 ^ d) z i := by
    have hinv : z ^ i.val * z ^ (4 * 2 ^ d - i.val) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le i.isLt.le, hzM]
    unfold genNegNorm
    linear_combination -(z ^ i.val + 1) * hinv
  have hvalid := (gen_tree (M := 4 * 2 ^ d) (H := 2 * 2 ^ d) (by ring) z hz d (2 ^ d)
    (root_nodeOK d))
  have hn := (norm_products d (genWeights (4 * 2 ^ d) z d (2 ^ d)) m).2
  unfold genLoc
  rw [← prod_pow, prod_congr rfl (fun p _ => hsq (genOrdinary d p)), prod_mul_distrib,
    genExpSum, prod_pow_eq_pow_sum]
  have hstep (p : Position d) :
      genNegNorm (4 * 2 ^ d) z (genOrdinary d p) =
        nodeValue true d (genWeights (4 * 2 ^ d) z d (2 ^ d))
          (block d (genWeights (4 * 2 ^ d) z d (2 ^ d))) p := by
    rw [hvalid.1]
    have ht := (hvalid.2 p).2
    rw [show 2 * 2 ^ d - 2 ^ d = 2 ^ d by omega] at ht
    exact ht
  rw [prod_congr rfl (fun p _ => hstep p), hn]


private theorem omit_root {d : ℕ} (x : Mask (d+1)) (hc : root (d+1) x ≤ 1) :
    genOrdinary (d+1) (.inl true) ∉ genSubset (d+1) x := by
  intro h
  obtain ⟨p,hp,he⟩ := mem_map.mp h
  have ep : p = .inl true := (genOrdinary (d+1)).injective he
  subst p
  have ht : bit (root (d+1) x) true = true := (mem_filter.mp hp).2
  change (root (d+1) x).val ≤ 1 at hc
  simp [bit] at ht
  omega

set_option linter.constructorNameAsVariable false in
theorem omitted (x : Mask 6) (hx : x ∈ masks) :
    (192 : Fin 256) ∉ genSubset 6 x := by
  rw [masks,mem_filter] at hx
  exact omit_root (d := 5) x hx.2.1

set_option linter.constructorNameAsVariable false in
private theorem mask_spec (x : Mask 6) (hx : x ∈ masks) :
    (signatures 6 x).1 = flat 6 7 ∧ count 6 x = 130 := by
  rw [masks,mem_filter] at hx
  exact ⟨hx.2.2.1,hx.2.2.2.1⟩

private theorem palette [DecidableEq F] {α β : Type}
    (S : Finset α) (P : Finset β) (f : α → F) (e : α → β) (v : β → F)
    (hmem : ∀ x ∈ S, e x ∈ P) (he : ∀ x ∈ S, (f x)^2 = v (e x)) :
    (S.image f).card ≤ P.card * 2 := by
  classical
  let signs (y : β) := if h : ∃ a : F, a^2 = v y then ({h.choose,-h.choose} : Finset F) else ∅
  have hsub : S.image f ⊆ P.biUnion signs := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    refine mem_biUnion.mpr ⟨e x,hmem x hx,?_⟩
    have h : ∃ a : F, a^2 = v (e x) := ⟨f x,he x hx⟩
    rw [show signs (e x) = {h.choose,-h.choose} by simp [signs,h],mem_insert,mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((he x hx).trans h.choose_spec.symm)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y _
  unfold signs
  split
  · exact card_le_two
  · simp

set_option maxHeartbeats 1600000 in
/-- A flat positive signature and a bounded set of negative signatures give
a family with a common product, common first anchor and bounded second anchor. -/
theorem anchor_family [Finite F] [DecidableEq F] {d b v m B : ℕ}
    (hd : d ≠ 0) (hm : 0 < m) (g : Fˣ) (hu : orderOf g = m * (4 * 2 ^ d))
    (S₀ : Finset (Mask d)) (P : Finset (Leaves ℕ d)) (r : Fin (4 * 2 ^ d))
    (hS : ∀ x ∈ S₀, (signatures d x).1 = flat d v ∧ count d x = b + 1)
    (hP : ∀ x ∈ S₀, (signatures d x).2 ∈ P)
    (hr : ∀ x ∈ S₀, r ∉ genSubset d x)
    (hB : (4 * 2 ^ d) * B < S₀.card) :
    let a := ReservedFiberList.cyclicLabels hm g hu
    let p : Fin (4 * 2^d) := ⟨0,by positivity⟩
    let q : Fin (4 * 2^d) := ⟨2*2^d,by have : 0 < 2^d := (by positivity); omega⟩
    ∃ (family : Finset (Finset (Fin (4 * 2 ^ d)))) (K : Finset F) (c vStar : F),
      family.card = B + 1 ∧ K.card ≤ P.card * 2 ∧
      (∀ S ∈ family, S.card = b+1 ∧ p ∉ S ∧ q ∉ S ∧ r ∉ S) ∧
      (∀ S ∈ family, (TwoAnchorListWitness.locator a S).eval 0 = c) ∧
      (∀ S ∈ family, (TwoAnchorListWitness.locator a S).eval (a p) = vStar) ∧
      (∀ S ∈ family, (TwoAnchorListWitness.locator a S).eval (a q) ∈ K) := by
  classical
  obtain ⟨hzM, hzb⟩ := quotient_half_turn (⟨2 * 2 ^ d, by ring⟩ : Even (4 * 2 ^ d)) hm g hu
  let z : F := (g : F) ^ m
  have hzb' : z ^ (2 * 2 ^ d) = -1 := by
    have hdiv : (4 * 2 ^ d) / 2 = 2 * 2 ^ d := by
      have : 0 < 2 ^ d := by positivity
      omega
    simpa only [z, hdiv] using hzb
  have hmod (t : ℕ) : z ^ t = z ^ (t % (4 * 2 ^ d)) := by
    conv_lhs => rw [← Nat.mod_add_div t (4 * 2 ^ d)]
    rw [pow_add, pow_mul, hzM, one_pow, mul_one]
  obtain ⟨k, _, hk_card⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S₀) (t := (univ : Finset (Fin (2 * 2 ^ d)))) (f := genBucket d) (fun _ _ => mem_univ _)
    (show (univ : Finset (Fin (2 * 2 ^ d))).card * (2 * B) < S₀.card by
      rw [card_univ, Fintype.card_fin, show (2 * 2 ^ d) * (2 * B) = (4 * 2 ^ d) * B by ring]
      exact hB)
  let S₁ := S₀.filter fun x => genBucket d x = k
  obtain ⟨m₀, hm₀⟩ : S₁.Nonempty := card_pos.mp ((Nat.zero_le (2 * B)).trans_lt hk_card)
  obtain ⟨hm0_in, hm0_k⟩ := mem_filter.mp hm₀
  obtain ⟨hmsig, hmcnt⟩ := hS m₀ hm0_in
  have hpow_eq_m0 (x : Mask d) (hx : x ∈ S₁) : z ^ genExpSum d x = z ^ genExpSum d m₀ := by
    obtain ⟨hx0, hxk⟩ := mem_filter.mp hx
    obtain ⟨hxsig, _⟩ := hS x hx0
    have hres : genExpSum d x % (4 * 2 ^ d) = genExpSum d m₀ % (4 * 2 ^ d) := by
      have hk_eq : genExpSum d x % (4 * 2 ^ d) / 2 = genExpSum d m₀ % (4 * 2 ^ d) / 2 :=
        congrArg Fin.val (hxk.trans hm0_k.symm)
      have hxeven : genExpSum d x % (4 * 2 ^ d) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ ⟨2 * 2 ^ d, by ring⟩]
        exact Nat.even_iff.mp (even_genExpSum hd hxsig)
      have hmeven : genExpSum d m₀ % (4 * 2 ^ d) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ ⟨2 * 2 ^ d, by ring⟩]
        exact Nat.even_iff.mp (even_genExpSum hd hmsig)
      omega
    rw [hmod (genExpSum d x), hmod (genExpSum d m₀), hres]
  let r₀ : F := genLoc d z 1 m₀
  have htwo (x : Mask d) (hx : x ∈ S₁) : genLoc d z 1 x ∈ ({r₀, -r₀} : Finset F) := by
    obtain ⟨hx0, _⟩ := mem_filter.mp hx
    obtain ⟨hxsig, hxcnt⟩ := hS x hx0
    have hsq_eq : (genLoc d z 1 x) ^ 2 = r₀ ^ 2 := by
      dsimp only [r₀]
      rw [gen_loc_sq d z hzb' x, gen_loc_sq d z hzb' m₀, hxcnt, hmcnt,
        hxsig, hmsig, hpow_eq_m0 x hx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
    · simp only [mem_insert, mem_singleton, heq, true_or]
    · simp only [mem_insert, mem_singleton, hneg, or_true]
  obtain ⟨vStar, _, hv_card⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S₁) (t := ({r₀, -r₀} : Finset F)) (f := genLoc d z 1) htwo
    ((Nat.mul_le_mul_right B (card_le_two (a := r₀) (b := -r₀))).trans_lt hk_card)
  let G := S₁.filter fun x => genLoc d z 1 x = vStar
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let a := ReservedFiberList.cyclicLabels hm g hu
  have label (i : Fin (4 * 2 ^ d)) : a i = z ^ i.val := by
    change (g : F) ^ (m * i.val) = z ^ i.val
    rw [pow_mul]
  have evaluate (x : Mask d) (w : F) :
      (TwoAnchorListWitness.locator a (genSubset d x)).eval w = genLoc d z w x := by
    simp [TwoAnchorListWitness.locator, genSubset, eval_prod, genLoc, label]
  let posAnchor : Fin (4 * 2 ^ d) := ⟨0, by positivity⟩
  let negAnchor : Fin (4 * 2 ^ d) :=
    ⟨2 * 2 ^ d, by have : 0 < 2 ^ d := (by positivity); omega⟩

  obtain ⟨A,hAG,hA⟩ := exists_subset_card_eq (show B+1 ≤ G.card from hv_card)
  let family := A.image (genSubset d)
  let c : F := (-1 : F) ^ (b + 1) * z ^ (genExpSum d m₀)
  have h1 (x : Mask d) (hx : x ∈ A) : x ∈ S₁ := (mem_filter.mp (hAG hx)).1
  have h0 (x : Mask d) (hx : x ∈ A) : x ∈ S₀ := (mem_filter.mp (h1 x hx)).1
  refine ⟨family,A.image (genLoc d z (-1)),c,vStar,
    (card_image_of_injective _ (genSubset_injective d)).trans hA,?_,?_,?_,?_,?_⟩
  · apply palette A P _ (fun x => (signatures d x).2)
      (fun e => z ^ genExpSum d m₀ * powered d (genWeights (4 * 2 ^ d) z d (2 ^ d)) e)
      (fun x hx => hP x (h0 x hx))
    intro x hx
    rw [gen_neg_sq d z hzb' x,hpow_eq_m0 x (h1 x hx)]
  · intro S h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨(genSubset_card d x).trans (hS x (h0 x hx)).2,
      (genSubset_omits d x).1,(genSubset_omits d x).2,hr x (h0 x hx)⟩
  · intro S h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [evaluate x 0]
    unfold genLoc
    simp only [zero_sub, prod_neg, selected_card, (hS x (h0 x hx)).2, prod_pow_eq_pow_sum]
    rw [← genExpSum, hpow_eq_m0 x (h1 x hx)]
  · intro S h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [evaluate x (a posAnchor),label posAnchor, show z ^ posAnchor.val = 1 from pow_zero z]
    exact (mem_filter.mp (hAG hx)).2
  · intro S h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [evaluate x (a negAnchor),label negAnchor, show z ^ negAnchor.val = -1 from hzb']
    exact mem_image_of_mem _ hx

#print axioms gen_neg_sq
#print axioms omitted
#print axioms anchor_family
end ProximityGap.McaAnchorLift


set_option autoImplicit false
set_option maxRecDepth 10000
namespace ProximityGap.McaAnchorLift
open Code Finset ProximityPrize CoreDefinitions
open QuotientSignatureCensus QuotientMaskSelections QuotientMaskBudget
open scoped NNReal ENNReal

/-- Keep only the budget plus 256 labels for large fields. -/
theorem keep {q : ℕ} (hq : 256 < q) (hu : q < 2^256) :
    let B := q / 2^128
    ∃ L : ℕ, L < 2^128+256 ∧ 128 * (L+1).choose 2 < (q-256) * (L+1-B) := by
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

private theorem normalize (D : I ↪ F) [ReedSolomon.Smooth D] {m d : ℕ} [NeZero m]
    (hn : Fintype.card I = m * (4 * 2 ^ d)) (k : ℕ) (δ : ℝ≥0) :
    ∃ (g : Fˣ) (hu : orderOf g = m * (4 * 2 ^ d)),
      epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ =
        epsMCA (F := F) (ReedSolomon.code (ReservedFiberList.cyclicDomain g hu) k :
          Set (Fin (4 * 2 ^ d) × Fin m → F)) δ := by
  classical
  obtain ⟨sites, hsite⟩ := SmoothDomainMcaEquivalence.coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let _ : Fintype H := Fintype.ofEquiv I sites
  have hc : Nat.card H = m * (4 * 2 ^ d) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr sites, hn]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have ho : orderOf g = m * (4 * 2 ^ d) := hg.trans hc
  have hu : orderOf g.val = m * (4 * 2 ^ d) :=
    (orderOf_injective H.subtype Subtype.val_injective g).trans ho
  let A := Fin (4 * 2 ^ d) × Fin m
  let idx : A ≃ Fin (m * (4 * 2 ^ d)) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let point (j : A) : H := g ^ (idx j).val
  let powers : A ≃ H := Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun j t he => idx.injective (Fin.ext ((IsPrimitiveRoot.iff_orderOf.mpr ho).pow_inj
      (idx j).isLt (idx t).isLt he)),
     by rw [← Nat.card_eq_fintype_card (α := H), hc, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, Nat.mul_comm]⟩)
  let e := sites.trans powers.symm
  have scale (j : I) :
      D j = (ReedSolomon.Smooth.a D : F) * ReservedFiberList.cyclicDomain g.val hu (e j) := by
    rw [hsite]
    apply congrArg (_ * ·)
    have h : sites j = point (e j) := (powers.apply_symm_apply (sites j)).symm
    exact congrArg (fun x : H => ((x : Fˣ) : F)) h

  refine ⟨g.val,hu,?_⟩
  let _ : SampleableType F := SampleableType.ofFintype _
  rw [epsMCA_eq_mcaError,epsMCA_eq_mcaError]
  apply mcaError_comp_equiv _ _ _ e _ δ
  intro w
  let a := ReedSolomon.Smooth.a D
  refine ⟨fun h => ?_, SmoothDomainMcaEquivalence.mem_code_scale e a scale⟩
  have hback (j : A) : ReservedFiberList.cyclicDomain g.val hu j = (↑a⁻¹ : F) * D (e.symm j) := by
    rw [scale, Equiv.apply_symm_apply, ←mul_assoc, Units.inv_mul, one_mul]
  simpa [Function.comp_def] using SmoothDomainMcaEquivalence.mem_code_scale e.symm a⁻¹ hback h

set_option maxHeartbeats 2400000 in
private theorem cyclic {m L : ℕ} [NeZero m] (hm : 0 < m) (hm' : m = 2^22)
    (g : Fˣ) (hu : orderOf g = m*(4*2^6))
    (hL : L < 2^128+256)
    (room : 128 * (L+1).choose 2 < (Fintype.card F-256) * (L+1-Fintype.card F/2^128))
    (mass : 256 * (2^128+256) ≤ masks.card)
    (P : Finset (Leaves ℕ 6)) (hcard : P.card ≤ 699050)
    (hP : ∀ x ∈ masks, (signatures 6 x).2 ∈ P) (δ : ℝ≥0)
    (hrad : (1-δ) * Fintype.card (Fin (4*2^6) × Fin m) ≤
      (((129+1)*m + (m-1) + m + 3 : ℕ) : ℝ≥0)) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hu) ((129-1)*m) :
        Set (Fin (4*2^6) × Fin m → F)) δ := by
  classical
  obtain ⟨family,K,c,v,hfam,hK,hS,hconst,hpos,hneg⟩ :=
    anchor_family (d := 6) (v := 7) (b := 129) (B := L) (by decide) hm g hu
      masks P 192 mask_spec
      hP omitted ((Nat.mul_lt_mul_of_pos_left hL (by decide : 0 < 256)).trans_le mass)
  let a := ReservedFiberList.cyclicLabels hm g hu
  have hcap : K.card * 3 ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin,hm']
    exact (Nat.mul_le_mul_right 3 (hK.trans (Nat.mul_le_mul_right 2 hcard))).trans (by decide)
  have hlow := locator_failure (I := Fin (4*2^6)) (J := Fin m) (B := Fintype.card F/2^128)
      (ReservedFiberList.cyclicDomain g hu) a
      (fun i => Units.ne_zero (g ^ (m * i.val))) (ReservedFiberList.cyclicDomain_pow hm g hu)
      0 128 192 (by decide) (by decide) (by decide) v K family c 129 3 (by decide)
      hS hconst hpos hneg hcap (by rw [hfam,Fintype.card_fin]; exact room)
      δ (by rw [Fintype.card_fin]; exact hrad)
  rw [Fintype.card_fin] at hlow
  exact (FourRateSmoothMca128.prize_band (Fintype.card F) Fintype.card_pos).2.trans_le hlow

set_option maxHeartbeats 2400000 in
/-- The mask mass and rotated signature count suffice for the improved failure. -/
theorem of_counts (mass : 256 * (2^128+256) ≤ masks.card)
    (palette : ∃ P : Finset (Leaves ℕ 6), P.card ≤ 699050 ∧ ∀ m ∈ masks, (signatures 6 m).2 ∈ P)
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2^30)
    (field : Fintype.card F < 2^256) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) 520093694) := by
  classical
  let m := 2^22
  have hm : 0 < m := by decide
  have hq : 256 < Fintype.card F := lt_of_lt_of_le (by rw [hn]; decide)
    (Fintype.card_le_of_embedding D)
  obtain ⟨L,hL,room⟩ := keep hq field
  obtain ⟨P,hcard,hP⟩ := palette
  have hd : prizeDimension (ι := I) 0 = (129-1)*m := by rw [prizeDimension,hn]; decide
  let δ := gridPt (ι := I) 520093694
  obtain ⟨g,hu,he⟩ := normalize D (m := 2^22) (d := 6) hn ((129-1)*m) δ
  rw [hd,epsMCA_interleaved_eq,he]
  refine cyclic hm rfl g hu hL room mass P hcard hP δ ?_
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      show (4 * 2^6) * 2^22 = Fintype.card I by rw [hn]; decide]
    dsimp only [δ]
    rw [tsub_mul,one_mul,gridPt_mul_card,← Nat.cast_tsub,hn]
    exact_mod_cast (show 2^30-520093694 ≤ (129+1)*2^22+(2^22-1)+2^22+3 by decide)

#print axioms keep
#print axioms of_counts
end ProximityGap.McaAnchorLift
