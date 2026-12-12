/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeCeilings

/-!
# Odd block size and a partial second anchor for the full sponsor range

Remove the fixed root at exponent 192, leaving the blocks to supply all 129 sites.
Even exponent sums are preserved, and the extra cost level pays for this odd size.
Use the two existing signed locator identities before dividing out the fixed factor.
-/

namespace ProximityGap.SponsorListLift

open Code CoreDefinitions Finset Polynomial ProximityPrize SponsorRegimeCeilings
open scoped BigOperators NNReal ENNReal

set_option maxRecDepth 20000

@[irreducible] noncomputable def selected : Finset (Fin 9 × Fin 2 → Fin 272) :=
  univ.filter fun f => totalSize f = 129 ∧ famCost f ≤ 5

theorem mem_selected {f : Fin 9 × Fin 2 → Fin 272} :
    f ∈ selected ↔ totalSize f = 129 ∧ famCost f ≤ 5 := by
  unfold selected; simp

/-- The closed form of the count of admissible assignments. -/
theorem odd_count_value :
    (∑ c ∈ range 6,
      (∑ t1 : Fin 17, ∑ t2 : Fin 17, typeCount t1 * typeCount t2 * (2 ^ 150) ^ typeWt t1 t2) ^ 9
        / (2 ^ 150) ^ (129 + 256 * c) % 2 ^ 150) =
      92537313750055953681705839107700284194816 := by
  decide +kernel

set_option linter.constructorNameAsVariable false in
theorem card_selected : selected.card = 92537313750055953681705839107700284194816 := by
  classical
  let S (F : Fin 9 → Fin 272 × Fin 272) := ∑ i, (typeSize (typeOf (F i).1) + typeSize (typeOf (F i).2))
  let Cs (F : Fin 9 → Fin 272 × Fin 272) := ∑ i, pairCost (F i).1 (F i).2
  have h1 : selected.card = (univ.filter fun F => S F = 129 ∧ Cs F ≤ 5).card := by
    apply card_equiv pairEquiv
    intro f
    simp only [mem_selected, mem_filter, mem_univ, true_and, S, Cs, totalSize_eq, famCost_eq,
      pairEquiv, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, card_allowed]
  have h2 : (univ.filter fun F => S F = 129 ∧ Cs F ≤ 5).card =
      ∑ c ∈ range 6, (univ.filter fun F => vecWt F = 129 + 256 * c).card := by
    rw [card_eq_sum_card_fiberwise (f := Cs) (t := range 6)]
    · apply sum_congr rfl
      intro c hc
      refine congrArg Finset.card ?_
      ext F
      simp only [mem_filter, mem_univ, true_and]
      have hS := size_lt F
      rw [vecWt_eq]
      dsimp only [S, Cs]
      generalize ∑ i, (typeSize (typeOf (F i).1) + typeSize (typeOf (F i).2)) = s at hS ⊢
      generalize ∑ i, pairCost (F i).1 (F i).2 = cs
      have hc' := mem_range.mp hc
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; omega
      · intro h; omega
    · intro F hF
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hF
      exact mem_coe.mpr (mem_range.mpr (by omega))
  rw [h1, h2]
  simp only [count_digit]
  exact odd_count_value

/-- Vectors of nine d-triples of total cost at most `5`. -/
@[irreducible] noncomputable def vectors : Finset (Fin 9 → Fin 5 × Fin 5 × Fin 5) :=
  univ.filter fun v => ∑ i, cost5 (v i) ≤ 5

theorem mem_vectors {v : Fin 9 → Fin 5 × Fin 5 × Fin 5} : v ∈ vectors ↔ ∑ i, cost5 (v i) ≤ 5 := by
  unfold vectors; simp

theorem card_vectors : vectors.card = 1744525 := by
  classical
  have hc : (univ : Finset (Fin 9 → Fin 5 × Fin 5 × Fin 5)).card < 2 ^ 64 := by
    rw [card_univ]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hsplit : vectors.card =
      ∑ c ∈ range 6, (univ.filter fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 =>
        ∑ i, cost5 (v i) = c).card := by
    rw [card_eq_sum_card_fiberwise (f := fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 => ∑ i, cost5 (v i))
      (t := range 6)]
    · apply sum_congr rfl
      intro c hc
      refine congrArg Finset.card ?_
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_vectors]
      have := mem_range.mp hc
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨by omega, h⟩
    · intro v hv
      exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (mem_vectors.mp (mem_coe.mp hv))))
  have hdig (c : ℕ) : (univ.filter fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 =>
      ∑ i, cost5 (v i) = c).card =
      (∑ x : Fin 5 × Fin 5 × Fin 5, (2 ^ 64) ^ cost5 x) ^ 9 / (2 ^ 64) ^ c % 2 ^ 64 := by
    rw [← QuotientSignatureCensus.digit_count _ (fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 =>
      ∑ i, cost5 (v i)) (2 ^ 64) c hc, sum_tripWt]
  rw [hsplit]
  simp only [hdig]
  decide +kernel

theorem root_mem (f : Fin 9 × Fin 2 → Fin 272) : (192 : Fin 256) ∈ member f := by
  apply mem_map.mpr
  exact ⟨Sum.inr (), by simp [roles], rfl⟩

theorem erase_inj : Function.Injective (fun f => (member f).erase 192) := by
  intro f g he
  apply member_injective
  simpa only [insert_erase (root_mem _)] using
    congrArg (fun S : Finset (Fin 256) => insert 192 S) he

theorem large_class (B : ℕ) (hB : 256 * B < 92537313750055953681705839107700284194816) :
    ∃ ρ : ℕ, B < (selected.filter fun f => (∑ i ∈ member f, i.val) % 512 = ρ).card := by
  have ht : ((range 512).filter fun r => r % 2 = 0).card = 256 := by decide
  obtain ⟨ρ, -, hρ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := selected) (t := (range 512).filter fun r => r % 2 = 0)
    (f := fun f => (∑ i ∈ member f, i.val) % 512) (n := B)
    (by
      intro f _
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
      have := member_sum_even f
      omega)
    (by rw [ht, card_selected]; exact hB)
  exact ⟨ρ, hρ⟩

variable {F : Type} [Field F]

/-- Exact locator value at `-1` of a member. -/
theorem even_neg {ω : F} (hω : ω ^ 256 = -1) (f : Fin 9 × Fin 2 → Fin 272)
    (hcard : (member f).card = 130) :
    ∏ i ∈ member f, (-1 - (ω ^ i.val) ^ 2) =
      -negVal ω (∑ i ∈ member f, i.val) (sgn f) (dvec f) := by
  have hne := AnchoredHalfRateSponsorList.ne_zero_of_pow_eq_neg_one hω
  obtain ⟨hι, -, -⟩ := roots_of hω
  rw [prod_congr rfl (fun i _ => neg_one_factor (ω ^ 128) (ω ^ i.val) hι (pow_ne_zero _ hne)),
    prod_mul_distrib, prod_neg, hcard, prod_pow_eq_pow_sum, member_shift hω, negVal]
  ring

/-- Locator values at `-1` allowed for the label class `ρ`. -/
noncomputable def colors [DecidableEq F] (ω : F) (ρ : ℕ) : Finset F :=
  ((univ : Finset (Fin 2)) ×ˢ vectors).image fun x => negVal ω ρ x.1.val x.2

theorem card_colors [DecidableEq F] (ω : F) (ρ : ℕ) : (colors ω ρ).card ≤ 3489050 := by
  unfold colors
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_fin, card_vectors]

theorem color_mem [DecidableEq F] {ω : F} (hω : ω ^ 256 = -1) (f : Fin 9 × Fin 2 → Fin 272)
    (hcost : famCost f ≤ 5) (ρ : ℕ) (hρ : (∑ i ∈ member f, i.val) % 512 = ρ) :
    negVal ω (∑ i ∈ member f, i.val) (sgn f) (dvec f) ∈ colors ω ρ := by
  unfold colors
  refine mem_image.mpr ⟨(⟨sgn f % 2, Nat.mod_lt _ (by decide)⟩, dvec f), ?_, ?_⟩
  · refine mem_product.mpr ⟨mem_univ _, mem_vectors.mpr ?_⟩
    rw [famCost_eq] at hcost
    exact hcost
  · simp only [negVal]
    rw [neg_pow_mod hω (∑ i ∈ member f, i.val), hρ, neg_one_pow_eq_pow_mod_two (n := sgn f)]

theorem cyclic_failure [DecidableEq F] {m B width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (g : Fˣ) (hg : orderOf g = (2 * m) * 256)
    (hB : 256 * B < 92537313750055953681705839107700284194816) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
      (((125 * (2 * m) + 1 - (2 * m) / 3489050 : ℕ) : ℝ) / ((2 * m) * 256 : ℕ)) := by
  classical
  obtain ⟨hω, -⟩ := AnchoredHalfRateSponsorList.half_turn (F := F) g hm hg
  set ω : F := (g : F) ^ m with hωdef
  obtain ⟨ρ, hρ⟩ := large_class B hB
  let good := selected.filter fun f => (∑ i ∈ member f, i.val) % 512 = ρ
  let family := good.image fun f => (member f).erase 192
  have hs : 0 < 2 * m := by omega
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, hs⟩⟩
  let a := ReservedFiberList.cyclicLabels hs g hg
  have label (i : Fin 256) : a i = (ω ^ i.val) ^ 2 := by
    change (g : F) ^ ((2 * m) * i.val) = (((g : F) ^ m) ^ i.val) ^ 2
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have evalLoc (S : Finset (Fin 256)) (x : F) :
      (TwoAnchorListWitness.locator a S).eval x = ∏ i ∈ S, (x - (ω ^ i.val) ^ 2) := by
    simp only [TwoAnchorListWitness.locator, eval_prod, eval_sub, eval_X, eval_C, label]
  let p : Fin 256 := 0
  let q : Fin 256 := 128
  let r : Fin 256 := 64
  let u : Fin 256 := 192
  have hap : a p = 1 := by rw [label]; simp [p]
  have haq : a q = -1 := by
    rw [label]
    show (ω ^ 128) ^ 2 = -1
    rw [← pow_mul]
    exact hω
  have nz0 : 0 - a u ≠ 0 := sub_ne_zero.mpr (Ne.symm (Units.ne_zero (g ^ ((2 * m) * u.val))))
  have nzp : 1 - a u ≠ 0 := by
    rw [← hap]
    exact sub_ne_zero.mpr (a.injective.ne (by decide : p ≠ u))
  have nzq : -1 - a u ≠ 0 := by
    rw [← haq]
    exact sub_ne_zero.mpr (a.injective.ne (by decide : q ≠ u))
  have erase_eval (f : Fin 9 × Fin 2 → Fin 272) (x : F) (hx : x - a u ≠ 0) :
      (TwoAnchorListWitness.locator a ((member f).erase 192)).eval x =
        (∏ i ∈ member f, (x - (ω ^ i.val) ^ 2)) / (x - a u) := by
    rw [evalLoc, eq_div_iff hx, label]
    exact prod_erase_mul _ _ (root_mem f)
  have props (f) (hf : f ∈ good) : (member f).card = 130 ∧ famCost f ≤ 5 ∧
      (∑ i ∈ member f, i.val) % 512 = ρ ∧ ω ^ (∑ i ∈ member f, i.val) = ω ^ ρ := by
    obtain ⟨hs, he⟩ := mem_filter.mp hf
    obtain ⟨hsz, hc⟩ := mem_selected.mp hs
    exact ⟨by rw [card_member, hsz], hc, he, by rw [neg_pow_mod hω (∑ i ∈ member f, i.val), he]⟩
  have hshape (S : Finset (Fin 256)) (hS : S ∈ family) :
      S.card = 128 + 1 ∧ p ∉ S ∧ q ∉ S ∧ r ∉ S := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hS
    refine ⟨by rw [card_erase_of_mem (root_mem f), (props f hf).1],
      fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact (mem_member_val (mem_of_mem_erase h)).1 rfl
    · exact (mem_member_val (mem_of_mem_erase h)).2.2 rfl
    · exact (mem_member_val (mem_of_mem_erase h)).2.1 rfl
  have hconst (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval 0 = (-1) ^ 130 * (ω ^ ρ) ^ 2 / (0 - a u) := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hS
    rw [erase_eval f _ nz0, AnchoredHalfRateSponsorList.locator_zero,
      (props f hf).1, (props f hf).2.2.2]
  have hpv (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval (a p) =
        (-(ω ^ 128)) ^ 130 * ω ^ ρ * memberWeight ω / (1 - a u) := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hS
    rw [hap, erase_eval f _ nzp, locator_one hω, (props f hf).1, (props f hf).2.2.2]
  let vals := (colors ω ρ).image fun v => -v / (-1 - a u)
  have hqv (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval (a q) ∈ vals := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hS
    obtain ⟨hc, hcost, hr, -⟩ := props f hf
    rw [haq, erase_eval f _ nzq, even_neg hω f hc]
    exact mem_image.mpr ⟨_, color_mem hω f hcost ρ hr, rfl⟩
  have hcap : vals.card * ((2 * m) / 3489050) ≤ Fintype.card (Fin (2 * m)) := by
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ (card_image_le.trans (card_colors ω ρ))).trans (Nat.mul_div_le _ _)
  have hlow := SponsorRegimeTwoAnchor.locator_list_lower_pq
    (ReservedFiberList.cyclicDomain g hg) a
    (fun i => Units.ne_zero (g ^ ((2 * m) * i.val))) (ReservedFiberList.cyclicDomain_pow hs g hg)
    p q r (by decide) (by decide) (by decide)
    ((-(ω ^ 128)) ^ 130 * ω ^ ρ * memberWeight ω / (1 - a u)) vals family
    ((-1) ^ 130 * (ω ^ ρ) ^ 2 / (0 - a u)) 128 ((2 * m) / 3489050) (by decide) hshape hconst hpv hqv hcap
  simp only [Fintype.card_prod, Fintype.card_fin] at hlow
  have gain_le : (2 * m) / 3489050 ≤ 2 * m := Nat.div_le_self _ _
  have hnum : 256 * (2 * m) - ((128 + 1) * (2 * m) + (2 * m - 1) + 2 * m + (2 * m) / 3489050) =
      125 * (2 * m) + 1 - (2 * m) / 3489050 := by omega
  rw [hnum, show 256 * (2 * m) = (2 * m) * 256 from Nat.mul_comm _ _] at hlow
  have hpop : (B : ℕ∞) < family.card := by
    unfold family
    rw [card_image_of_injective _ erase_inj]
    exact_mod_cast hρ
  let rep (x : F) : Fin width → F := fun _ => x
  have hrep : Function.Injective rep := fun x y he => congrFun he ⟨0, hw⟩
  exact lt_of_lt_of_le (hpop.trans_le hlow) (Lambda_le_of_injective_comp (e := rep) hrep
    (C := (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
      Set (Fin 256 × Fin (2 * m) → F)))
    (D := interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
    (fun _ h _ => h) _)

/-- Every smooth domain of length `512 m` over a finite field. -/
theorem lift_from_cyclic [Finite F] [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] {m B width : ℕ} {K : ℕ}
    (hn : Fintype.card I = (2 * m) * 256)
    (hcyl : ∀ (g : Fˣ) (hg : orderOf g = (2 * m) * 256),
      (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
          Set (Fin 256 × Fin (2 * m) → F)))
        (((125 * (2 * m) + 1 - (2 * m) / K : ℕ) : ℝ) / ((2 * m) * 256 : ℕ))) :
    (B : ℕ∞) < Lambda (ListInterpolationBoundary.words D (128 * (2 * m)) width)
      (((125 * (2 * m) + 1 - (2 * m) / K : ℕ) : ℝ) / Fintype.card I) := by
  classical
  obtain ⟨sites, hsite⟩ := SmoothDomainMcaEquivalence.coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let _ : Fintype H := Fintype.ofEquiv I sites
  have hc : Nat.card H = (2 * m) * 256 := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr sites, hn]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have ho : orderOf g = (2 * m) * 256 := hg.trans hc
  have hu : orderOf g.val = (2 * m) * 256 :=
    (orderOf_injective H.subtype Subtype.val_injective g).trans ho
  let A := Fin 256 × Fin (2 * m)
  let idx : A ≃ Fin ((2 * m) * 256) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let point (j : A) : H := g ^ (idx j).val
  let powers : A ≃ H := Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun j t he => idx.injective (Fin.ext ((IsPrimitiveRoot.iff_orderOf.mpr ho).pow_inj
      (idx j).isLt (idx t).isLt he)),
     by rw [← Nat.card_eq_fintype_card (α := H), hc, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]; ring⟩)
  let e := sites.trans powers.symm
  have scale (j : I) :
      D j = (ReedSolomon.Smooth.a D : F) * ReservedFiberList.cyclicDomain g.val hu (e j) := by
    rw [hsite]
    apply congrArg (_ * ·)
    have h : sites j = point (e j) := (powers.apply_symm_apply (sites j)).symm
    exact congrArg (fun x : H => ((x : Fˣ) : F)) h
  rw [hn]
  exact (hcyl g.val hu).trans_le
    (SmoothSignedListProfile.list_le_of_scale e (ReedSolomon.Smooth.a D) scale
      (128 * (2 * m)) width _)

/-- Every smooth domain of length `512 m` over a finite field. -/
theorem smooth_failure [Finite F] [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] {m B width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (hn : Fintype.card I = (2 * m) * 256)
    (hB : 256 * B < 92537313750055953681705839107700284194816) :
    (B : ℕ∞) < Lambda (ListInterpolationBoundary.words D (128 * (2 * m)) width)
      (((125 * (2 * m) + 1 - (2 * m) / 3489050 : ℕ) : ℝ) / Fintype.card I) :=
  lift_from_cyclic D (K := 3489050) hn (fun g hg => cyclic_failure hm hw g hg hB)

variable {I : Type} [Fintype F] [DecidableEq F] [Fintype I]

/-- Half-rate failure for the full sponsor field range. -/
theorem list_failure (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 256) (width : ℕ)
    (hw : 0 < width) :
    ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) <
      Lambda (ListInterpolationBoundary.words D (2 ^ 29) width) ((524288000 : ℝ) / 2 ^ 30) := by
  have hb : Fintype.card F / 2 ^ 128 < 2 ^ 128 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 128)).mpr
    exact field
  have h := smooth_failure D (m := 2097152) (B := Fintype.card F / 2 ^ 128)
    (width := width) (by norm_num) hw (by rw [hn]; norm_num) (by omega)
  rw [hn] at h
  norm_num at h ⊢
  exact h

/-- The same statement in the prize contract form. -/
theorem prize_failure (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 256) (width : ℕ)
    [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        (gridPt (ι := I) 524288000 : ℝ) : ℝ≥0∞) := by
  have bad := list_failure D hn field width (NeZero.pos width)
  rw [← RankExecutable.prizeBudget] at bad
  have hdim : prizeDimension (ι := I) 0 = 2 ^ 29 := by
    simp only [prizeDimension, prizeDenominator, hn]
    norm_num
  have hgrid : (gridPt (ι := I) 524288000 : ℝ) = (524288000 : ℝ) / 2 ^ 30 := by
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hn]
    norm_num
  rw [hdim, hgrid]
  apply lt_of_not_ge
  intro safe
  exact bad.not_ge ((ListSupportRank.lambda_le_floor_iff (K := F) _ _ _).mp safe)

/-- The operational list answer at rate `1/2` is at most `524,288,000` for every field with
`|F| < 2^256` and every positive width. -/
theorem first_failure_le (D : I ↪ F) [ReedSolomon.Smooth D] [DecidableEq I]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 256) (width : ℕ)
    [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧ e.val ≤ 524288000 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; positivity)
  have fail := prize_failure D hn field width
  have room : 524288000 ≤ Fintype.card I := by rw [hn]; norm_num
  have cert := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0)
    (prizeDimension (ι := I) 0) width (Nat.div_le_self _ _)
    (gridPt (ι := I) 524288000) (gridPt_le_one room)
  cases ans : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := I) 0) width with
  | none => rw [ans] at cert; exact (fail.not_ge (cert.mpr trivial)).elim
  | some e =>
    refine ⟨e, rfl, ?_⟩
    rw [ans] at cert
    have cutoff := le_of_not_gt fun h => fail.not_ge (cert.mpr h)
    change (e.val : ℝ≥0) / Fintype.card I ≤ ((524288000 : ℕ) : ℝ≥0) / Fintype.card I at cutoff
    exact_mod_cast (div_le_div_iff_of_pos_right (show (0 : ℝ≥0) < Fintype.card I by
      exact_mod_cast Fintype.card_pos)).mp cutoff


end ProximityGap.SponsorListLift

/-!
# A smaller palette for half-rate sponsor fields below 2^255

One shell suffices. Dropping all vectors of cost below four still leaves enough
members for the budget, while ten sites now fit per value at the second anchor.
-/

namespace ProximityGap.SponsorListLift

open Code CoreDefinitions Finset Polynomial ProximityPrize SponsorRegimeCeilings
open scoped BigOperators NNReal ENNReal

set_option maxRecDepth 20000

/-- The admissible assignments: size `128` and cost exactly `4`. -/
@[irreducible] noncomputable def shell : Finset (Fin 9 × Fin 2 → Fin 272) :=
  univ.filter fun f => totalSize f = 128 ∧ famCost f = 4

theorem mem_shell {f : Fin 9 × Fin 2 → Fin 272} :
    f ∈ shell ↔ totalSize f = 128 ∧ famCost f = 4 := by
  unfold shell; simp

/-- The members of size `129` and cost exactly `4`. -/
@[irreducible] noncomputable def familyShell : Finset (Finset (Fin 256)) := shell.image member

theorem mem_familyShell {S : Finset (Fin 256)} (h : S ∈ familyShell) :
    ∃ f, S = member f ∧ totalSize f = 128 ∧ famCost f = 4 := by
  unfold familyShell at h
  obtain ⟨f, hf, rfl⟩ := mem_image.mp h
  exact ⟨f, rfl, mem_shell.mp hf⟩

/-- The closed form of the count of admissible assignments. -/
theorem shell_count_value :
    (∑ c ∈ ({4} : Finset ℕ),
      (∑ t1 : Fin 17, ∑ t2 : Fin 17, typeCount t1 * typeCount t2 * (2 ^ 150) ^ typeWt t1 t2) ^ 9
        / (2 ^ 150) ^ (128 + 256 * c) % 2 ^ 150) =
      46625026261015828785399382186198195765248 := by
  decide +kernel

set_option linter.constructorNameAsVariable false in
theorem card_shell : shell.card = 46625026261015828785399382186198195765248 := by
  classical
  let S (F : Fin 9 → Fin 272 × Fin 272) := ∑ i, (typeSize (typeOf (F i).1) + typeSize (typeOf (F i).2))
  let Cs (F : Fin 9 → Fin 272 × Fin 272) := ∑ i, pairCost (F i).1 (F i).2
  have h1 : shell.card = (univ.filter fun F => S F = 128 ∧ Cs F = 4).card := by
    apply card_equiv pairEquiv
    intro f
    simp only [mem_shell, mem_filter, mem_univ, true_and, S, Cs, totalSize_eq, famCost_eq,
      pairEquiv, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, card_allowed]
  have h2 : (univ.filter fun F => S F = 128 ∧ Cs F = 4).card =
      ∑ c ∈ ({4} : Finset ℕ), (univ.filter fun F => vecWt F = 128 + 256 * c).card := by
    rw [card_eq_sum_card_fiberwise (f := Cs) (t := ({4} : Finset ℕ))]
    · apply sum_congr rfl
      intro c hc
      refine congrArg Finset.card ?_
      ext F
      simp only [mem_filter, mem_univ, true_and]
      have hS := size_lt F
      rw [vecWt_eq]
      dsimp only [S, Cs]
      generalize ∑ i, (typeSize (typeOf (F i).1) + typeSize (typeOf (F i).2)) = s at hS ⊢
      generalize ∑ i, pairCost (F i).1 (F i).2 = cs
      have hc' := mem_singleton.mp hc
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; omega
      · intro h; omega
    · intro F hF
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hF
      exact mem_coe.mpr (mem_singleton.mpr hF.2)
  rw [h1, h2]
  simp only [count_digit]
  exact shell_count_value

theorem card_familyShell : familyShell.card = 46625026261015828785399382186198195765248 := by
  unfold familyShell
  rw [card_image_of_injective _ member_injective, card_shell]

/-- Vectors of nine d-triples of total cost exactly `4`. -/
@[irreducible] noncomputable def layer : Finset (Fin 9 → Fin 5 × Fin 5 × Fin 5) :=
  univ.filter fun v => ∑ i, cost5 (v i) = 4

theorem mem_layer {v : Fin 9 → Fin 5 × Fin 5 × Fin 5} : v ∈ layer ↔ ∑ i, cost5 (v i) = 4 := by
  unfold layer; simp

theorem card_layer : layer.card = 203706 := by
  classical
  have hc : (univ : Finset (Fin 9 → Fin 5 × Fin 5 × Fin 5)).card < 2 ^ 64 := by
    rw [card_univ]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hsplit : layer.card =
      ∑ c ∈ ({4} : Finset ℕ), (univ.filter fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 =>
        ∑ i, cost5 (v i) = c).card := by
    rw [card_eq_sum_card_fiberwise (f := fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 => ∑ i, cost5 (v i))
      (t := ({4} : Finset ℕ))]
    · apply sum_congr rfl
      intro c hc
      refine congrArg Finset.card ?_
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_layer]
      have := mem_singleton.mp hc
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨by omega, h⟩
    · intro v hv
      exact mem_coe.mpr (mem_singleton.mpr (mem_layer.mp (mem_coe.mp hv)))
  have hdig (c : ℕ) : (univ.filter fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 =>
      ∑ i, cost5 (v i) = c).card =
      (∑ x : Fin 5 × Fin 5 × Fin 5, (2 ^ 64) ^ cost5 x) ^ 9 / (2 ^ 64) ^ c % 2 ^ 64 := by
    rw [← QuotientSignatureCensus.digit_count _ (fun v : Fin 9 → Fin 5 × Fin 5 × Fin 5 =>
      ∑ i, cost5 (v i)) (2 ^ 64) c hc, sum_tripWt]
  rw [hsplit]
  simp only [hdig]
  decide +kernel

/-- Some exponent-sum class modulo `512` has more than `B` members, whenever `256 B` is below the
exact family size. Only the `256` even residues occur. -/
theorem classShell (B : ℕ) (hB : 256 * B < 46625026261015828785399382186198195765248) :
    ∃ ρ : ℕ, B < (familyShell.filter fun S => (∑ i ∈ S, i.val) % 512 = ρ).card := by
  have ht : ((range 512).filter fun r => r % 2 = 0).card = 256 := by decide
  obtain ⟨ρ, -, hρ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := familyShell) (t := (range 512).filter fun r => r % 2 = 0)
    (f := fun S => (∑ i ∈ S, i.val) % 512) (n := B)
    (by
      intro S hS
      obtain ⟨f, rfl, -, -⟩ := mem_familyShell hS
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
      have := member_sum_even f
      omega)
    (by rw [ht, card_familyShell]; exact hB)
  exact ⟨ρ, hρ⟩

variable {F : Type} [Field F]

/-- Locator values at `-1` allowed for the label class `ρ`. -/
noncomputable def shellPalette [DecidableEq F] (ω : F) (ρ : ℕ) : Finset F :=
  ((univ : Finset (Fin 2)) ×ˢ layer).image fun x => negVal ω ρ x.1.val x.2

theorem card_shellPalette [DecidableEq F] (ω : F) (ρ : ℕ) : (shellPalette ω ρ).card ≤ 407412 := by
  unfold shellPalette
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_fin, card_layer]

theorem shell_mem [DecidableEq F] {ω : F} (hω : ω ^ 256 = -1) (f : Fin 9 × Fin 2 → Fin 272)
    (hcost : famCost f = 4) (ρ : ℕ) (hρ : (∑ i ∈ member f, i.val) % 512 = ρ) :
    negVal ω (∑ i ∈ member f, i.val) (sgn f) (dvec f) ∈ shellPalette ω ρ := by
  unfold shellPalette
  refine mem_image.mpr ⟨(⟨sgn f % 2, Nat.mod_lt _ (by decide)⟩, dvec f), ?_, ?_⟩
  · refine mem_product.mpr ⟨mem_univ _, mem_layer.mpr ?_⟩
    rw [famCost_eq] at hcost
    exact hcost
  · simp only [negVal]
    rw [neg_pow_mod hω (∑ i ∈ member f, i.val), hρ, neg_one_pow_eq_pow_mod_two (n := sgn f)]

/-- On the cyclic domain of order `512 m`, grouped into 256 fibers of size `2m`: whenever
`256 B` is below the family size, the interleaved code of dimension `128 (2m)` has more than `B`
codewords in a closed ball of radius `125 (2m) + 1 - ⌊2m / 407412⌋` errors. -/
theorem cyclic_shell [DecidableEq F] {m B width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (g : Fˣ) (hg : orderOf g = (2 * m) * 256)
    (hB : 256 * B < 46625026261015828785399382186198195765248) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
      (((125 * (2 * m) + 1 - (2 * m) / 407412 : ℕ) : ℝ) / ((2 * m) * 256 : ℕ)) := by
  classical
  obtain ⟨hω, hω512⟩ := AnchoredHalfRateSponsorList.half_turn (F := F) g hm hg
  set ω : F := (g : F) ^ m with hωdef
  obtain ⟨ρ, hρ⟩ := classShell B hB
  set family := familyShell.filter fun S => (∑ i ∈ S, i.val) % 512 = ρ with hfam
  have hs : 0 < 2 * m := by omega
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, hs⟩⟩
  let a := ReservedFiberList.cyclicLabels hs g hg
  have label (i : Fin 256) : a i = (ω ^ i.val) ^ 2 := by
    change (g : F) ^ ((2 * m) * i.val) = (((g : F) ^ m) ^ i.val) ^ 2
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have evalLoc (S : Finset (Fin 256)) (x : F) :
      (TwoAnchorListWitness.locator a S).eval x = ∏ i ∈ S, (x - (ω ^ i.val) ^ 2) := by
    simp only [TwoAnchorListWitness.locator, eval_prod, eval_sub, eval_X, eval_C, label]
  have hpow (S : Finset (Fin 256)) (hS : S ∈ family) : ω ^ (∑ i ∈ S, i.val) = ω ^ ρ := by
    have hr := (mem_filter.mp hS).2
    rw [← Nat.mod_add_div (∑ i ∈ S, i.val) 512, pow_add, pow_mul, hω512, one_pow, mul_one, hr]
  have hmem (S : Finset (Fin 256)) (hS : S ∈ family) :
      ∃ f, S = member f ∧ S.card = 129 ∧ famCost f = 4 := by
    obtain ⟨f, hSf, hsize, hcost⟩ := mem_familyShell (mem_filter.mp hS).1
    exact ⟨f, hSf, by rw [hSf, card_member, hsize], hcost⟩
  let p : Fin 256 := 0
  let q : Fin 256 := 128
  let r : Fin 256 := 64
  have hshape (S : Finset (Fin 256)) (hS : S ∈ family) :
      S.card = 128 + 1 ∧ p ∉ S ∧ q ∉ S ∧ r ∉ S := by
    obtain ⟨f, rfl, hcard, -⟩ := hmem S hS
    refine ⟨hcard, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact (mem_member_val h).1 rfl
    · exact (mem_member_val h).2.2 rfl
    · exact (mem_member_val h).2.1 rfl
  have hconst (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval 0 = (-1) ^ 129 * (ω ^ ρ) ^ 2 := by
    obtain ⟨f, -, hcard, -⟩ := hmem S hS
    rw [evalLoc, AnchoredHalfRateSponsorList.locator_zero, hcard, hpow S hS]
  have hap : a p = 1 := by rw [label]; simp [p]
  have haq : a q = -1 := by
    rw [label]
    show (ω ^ 128) ^ 2 = -1
    rw [← pow_mul]
    exact hω
  have hpv (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval (a p) =
        (-(ω ^ 128)) ^ 129 * ω ^ ρ * memberWeight ω := by
    obtain ⟨f, hSe, hcard, -⟩ := hmem S hS
    have hS' := hS
    rw [hSe] at hS' hcard
    rw [hap, evalLoc, hSe, locator_one hω, hcard, hpow _ hS']
  have hqv (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval (a q) ∈ shellPalette ω ρ := by
    obtain ⟨f, hSe, hcard, hcost⟩ := hmem S hS
    have hS' := hS
    rw [hSe] at hS' hcard
    have hr : (∑ i ∈ member f, i.val) % 512 = ρ := (mem_filter.mp hS').2
    rw [haq, evalLoc, hSe, locator_neg_one hω f hcard]
    exact shell_mem hω f hcost ρ hr
  have hcap : (shellPalette ω ρ).card * ((2 * m) / 407412) ≤ Fintype.card (Fin (2 * m)) := by
    rw [Fintype.card_fin]
    calc (shellPalette ω ρ).card * ((2 * m) / 407412) ≤ 407412 * ((2 * m) / 407412) :=
          Nat.mul_le_mul_right _ (card_shellPalette ω ρ)
      _ ≤ 2 * m := Nat.mul_div_le _ _
  have hlow := SponsorRegimeTwoAnchor.locator_list_lower_pq
    (ReservedFiberList.cyclicDomain g hg) a
    (fun i => Units.ne_zero (g ^ ((2 * m) * i.val))) (ReservedFiberList.cyclicDomain_pow hs g hg)
    p q r (by decide) (by decide) (by decide)
    ((-(ω ^ 128)) ^ 129 * ω ^ ρ * memberWeight ω) (shellPalette ω ρ) family
    ((-1) ^ 129 * (ω ^ ρ) ^ 2) 128 ((2 * m) / 407412) (by decide) hshape hconst hpv hqv hcap
  simp only [Fintype.card_prod, Fintype.card_fin] at hlow
  have gain_le : (2 * m) / 407412 ≤ 2 * m := Nat.div_le_self _ _
  have hnum : 256 * (2 * m) - ((128 + 1) * (2 * m) + (2 * m - 1) + 2 * m + (2 * m) / 407412) =
      125 * (2 * m) + 1 - (2 * m) / 407412 := by omega
  rw [hnum, show 256 * (2 * m) = (2 * m) * 256 from Nat.mul_comm _ _] at hlow
  have hpop : (B : ℕ∞) < family.card := by exact_mod_cast hρ
  let rep (x : F) : Fin width → F := fun _ => x
  have hrep : Function.Injective rep := fun x y he => congrFun he ⟨0, hw⟩
  exact lt_of_lt_of_le (hpop.trans_le hlow) (Lambda_le_of_injective_comp (e := rep) hrep
    (C := (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
      Set (Fin 256 × Fin (2 * m) → F)))
    (D := interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
    (fun _ h _ => h) _)

/-- Every smooth domain of length `512 m` over a finite field. -/
theorem smooth_shell [Finite F] [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] {m B width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (hn : Fintype.card I = (2 * m) * 256)
    (hB : 256 * B < 46625026261015828785399382186198195765248) :
    (B : ℕ∞) < Lambda (ListInterpolationBoundary.words D (128 * (2 * m)) width)
      (((125 * (2 * m) + 1 - (2 * m) / 407412 : ℕ) : ℝ) / Fintype.card I) :=
  lift_from_cyclic D (K := 407412) hn (fun g hg => cyclic_shell hm hw g hg hB)

variable {I : Type} [Fintype F] [DecidableEq F] [Fintype I]

/-- The cost-four shell pays for the full budget below 2^255. -/
theorem shell_list_failure (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 255) (width : ℕ)
    (hw : 0 < width) :
    ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) <
      Lambda (ListInterpolationBoundary.words D (2 ^ 29) width) ((524287991 : ℝ) / 2 ^ 30) :=
  by
    have hb : Fintype.card F / 2 ^ 128 < 2 ^ 127 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 128)).mpr field
    have h := smooth_shell D (m := 2097152) (B := Fintype.card F / 2 ^ 128)
      (width := width) (by norm_num) hw (by rw [hn]; norm_num) (by omega)
    rw [hn] at h
    norm_num at h ⊢
    exact h

/-- The same statement in the prize contract form. -/
theorem shell_prize_failure (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 255) (width : ℕ)
    [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        (gridPt (ι := I) 524287991 : ℝ) : ℝ≥0∞) := by
  have bad := shell_list_failure D hn field width (NeZero.pos width)
  rw [← RankExecutable.prizeBudget] at bad
  have hdim : prizeDimension (ι := I) 0 = 2 ^ 29 := by
    simp only [prizeDimension, prizeDenominator, hn]
    norm_num
  have hgrid : (gridPt (ι := I) 524287991 : ℝ) = (524287991 : ℝ) / 2 ^ 30 := by
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hn]
    norm_num
  rw [hdim, hgrid]
  apply lt_of_not_ge
  intro safe
  exact bad.not_ge ((ListSupportRank.lambda_le_floor_iff (K := F) _ _ _).mp safe)

/-- The operational list answer at rate `1/2` is at most `524,287,991` for every field with
`|F| < 2^255` and every positive width. -/
theorem shell_first_failure_le (D : I ↪ F) [ReedSolomon.Smooth D] [DecidableEq I]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 255) (width : ℕ)
    [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧ e.val ≤ 524287991 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; positivity)
  have fail := shell_prize_failure D hn field width
  have room : 524287991 ≤ Fintype.card I := by rw [hn]; norm_num
  have cert := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0)
    (prizeDimension (ι := I) 0) width (Nat.div_le_self _ _)
    (gridPt (ι := I) 524287991) (gridPt_le_one room)
  cases ans : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := I) 0) width with
  | none => rw [ans] at cert; exact (fail.not_ge (cert.mpr trivial)).elim
  | some e =>
    refine ⟨e, rfl, ?_⟩
    rw [ans] at cert
    have cutoff := le_of_not_gt fun h => fail.not_ge (cert.mpr h)
    change (e.val : ℝ≥0) / Fintype.card I ≤ ((524287991 : ℕ) : ℝ≥0) / Fintype.card I at cutoff
    exact_mod_cast (div_le_div_iff_of_pos_right (show (0 : ℝ≥0) < Fintype.card I by
      exact_mod_cast Fintype.card_pos)).mp cutoff

#print axioms shell_first_failure_le
#print axioms shell_prize_failure

end ProximityGap.SponsorListLift

namespace ProximityGap.SponsorListLift

open Code CoreDefinitions Finset Polynomial ProximityPrize SponsorRegimeCeilings
open scoped BigOperators NNReal ENNReal

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]

/-- Use the smaller palette whenever its exact population pays for the list. -/
def paletteSize (q : ℕ) : ℕ :=
  if 256 * (q / 2 ^ 128) < 46625026261015828785399382186198195765248 then 407412
  else if 256 * (q / 2 ^ 128) < 51421584063013983279802427472414605574144 then 450074
  else 3489050

/-- A first-failure bound for every smooth length divisible by 512.
The three palette sizes use their exact population cutoffs. -/
theorem first_failure_multiple (D : I ↪ F) [ReedSolomon.Smooth D]
    {m : ℕ} (hm : 0 < m) (hn : Fintype.card I = (2 * m) * 256)
    (field : Fintype.card F < 2 ^ 256) (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧
      e.val ≤ 125 * (2 * m) + 1 - (2 * m) / paletteSize (Fintype.card F) := by
  let E := 125 * (2 * m) + 1 - (2 * m) / paletteSize (Fintype.card F)
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; positivity)
  have room : E ≤ Fintype.card I := by
    unfold E
    exact (Nat.sub_le _ _).trans (by omega)
  have hdim : prizeDimension (ι := I) 0 = 128 * (2 * m) := by
    simp only [prizeDimension, prizeDenominator, hn]
    change (2 * m) * 256 / 2 = 128 * (2 * m)
    omega
  have bad : ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) <
      Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        (gridPt (ι := I) E : ℝ) := by
    rw [hdim]
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, E, paletteSize]
    split
    · exact smooth_shell D hm (NeZero.pos width) hn (by assumption)
    split
    · exact SponsorRegimeCeilings.smooth_failure D hm (NeZero.pos width) hn (by assumption)
    · have hb : Fintype.card F / 2 ^ 128 < 2 ^ 128 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 128)).mpr field
      exact smooth_failure D hm (NeZero.pos width) hn (by omega)
  rw [← RankExecutable.prizeBudget] at bad
  have fail : ¬ (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        (gridPt (ι := I) E : ℝ) : ℝ≥0∞) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F :=
    fun safe => bad.not_ge ((ListSupportRank.lambda_le_floor_iff (K := F) _ _ _).mp safe)
  have cert := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0)
    (prizeDimension (ι := I) 0) width (Nat.div_le_self _ _)
    (gridPt (ι := I) E) (gridPt_le_one room)
  cases ans : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := I) 0) width with
  | none => rw [ans] at cert; exact (fail (cert.mpr trivial)).elim
  | some e =>
    refine ⟨e, rfl, ?_⟩
    rw [ans] at cert
    have cutoff := le_of_not_gt fun h => fail (cert.mpr h)
    change (e.val : ℝ≥0) / Fintype.card I ≤ (E : ℝ≥0) / Fintype.card I at cutoff
    change e.val ≤ E
    exact_mod_cast (div_le_div_iff_of_pos_right (show (0 : ℝ≥0) < Fintype.card I by
      exact_mod_cast Fintype.card_pos)).mp cutoff

#print axioms first_failure_multiple

#print axioms first_failure_le
#print axioms prize_failure

end ProximityGap.SponsorListLift
