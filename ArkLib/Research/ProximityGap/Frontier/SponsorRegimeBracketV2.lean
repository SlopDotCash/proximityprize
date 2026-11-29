/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeBracket
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderAllWidthLists
import ArkLib.Research.ProximityGap.Frontier.AnchoredHalfRateSponsorList
import ArkLib.Research.ProximityGap.Frontier.SameDomainListMca

/-! # Sponsor-regime brackets, second version

This file sharpens `SponsorRegimeBracket` in three places and keeps every other endpoint.

* **List floors, `P_BLS ≤ p`.** The order-three bound
  `ThirdOrderAllWidthLists.bls_production` replaces the order-two bound. The first failing
  list count is at least `343717678`, `589792335`, `752465496`, `858958761` in rate order.
* **Rate-`1/2` list ceiling.** `AnchoredHalfRateSponsorList.sponsor_first_failure_le` gives
  `524288001` in place of `528482305`.
* **Rate-`1/2` MCA ceiling.** The line-MCA test also fails at `524288001` errors
  (`half_mca_fail`). One exponent-sum class of the anchored family has more than
  `2^128 + 2^125` members (`quotient_family_large`). The lifted scalar list at `524288001` errors
  therefore exceeds `2^128 + 2^125` (`half_scalar_list`).
  `SameDomainListMca.from_list` turns this list into one line with at least
  `(L+1)(q+1) / (q+1+L(k-1))` bad scalars. For `q < 2^256` that count exceeds `⌊q/2^128⌋`
  (`count_room`). A class of exactly `2^128` members would not be enough when `q` is within
  `2^157` of `2^256`, so the class-size version is needed.

Main statements:

* `bls_bracket_v2`: for every prime `P_BLS ≤ p < 2^256` and smooth `D : Fin (2^30) ↪ ZMod p`,
  at every rate and every positive width, the list answer lies in
  `[blsListFloor j, listCeiling j]` and the MCA answer in `[blsMcaFloor j, mcaCeiling j]`.
* `prime246_bracket_v2`: for every prime `2^246 ≤ p < 2^256`. The list floors are still the
  order-two `SponsorRegimeBracket.listFloor`, from `SecondOrderAllWidthLists.production_budget`
  (`2^222 ≤ p`). Both order-three results need more: `bls_production` needs `P_BLS ≤ p` and
  `ThirdOrderAllWidthLists.production_budget` needs `2^255 ≤ p`. Neither covers the whole
  range `[2^246, 2^256)`. The ceilings are the new ones, and the MCA floors are
  `mcaFloor246`.
* `prime255_bracket_v2` (extra): for every prime `2^255 ≤ p < 2^256`. The list floors are the
  order-three budget-`2^127` values `343791977`, `589897483`, `752565292`, `859049194`. The MCA
  floors are the BLS ones, since `P_BLS < 2^255`.
* `bls_mca_deltaStar_v2`, `prime246_mca_deltaStar_v2`: the MCA endpoints for
  `MCAThresholdLedger.mcaDeltaStar` at every width.
* `domain30_bracket_v2`: the full BLS bracket on the explicit smooth domain
  `SponsorRegimeBracket.domain30`, with no hypotheses left.
-/

set_option autoImplicit false

namespace ProximityGap.SponsorRegimeBracketV2

open Code CoreDefinitions ProximityPrize Finset
open scoped NNReal ENNReal BigOperators

/-! ### Endpoints at length `2^30`, in rate order `1/2, 1/4, 1/8, 1/16` -/

/-- Largest list error counts certified safe for every prime `P_BLS ≤ p` (order three). -/
def blsListSafeErrors : Fin 4 → ℕ := ![343717677, 589792334, 752465495, 858958760]

/-- Lower endpoints for the first failing list count, for every prime `P_BLS ≤ p`. -/
def blsListFloor : Fin 4 → ℕ := ![343717678, 589792335, 752465496, 858958761]

/-- Largest list error counts certified safe for every prime `2^255 ≤ p` (order three,
budget `2^127`). -/
def listSafeErrors255 : Fin 4 → ℕ := ![343791976, 589897482, 752565291, 859049193]

/-- Lower endpoints for the first failing list count, for every prime `2^255 ≤ p`. -/
def listFloor255 : Fin 4 → ℕ := ![343791977, 589897483, 752565292, 859049194]

/-- Upper endpoints for the first failing list count. -/
def listCeiling : Fin 4 → ℕ := ![524288001, 796917761, 931135489, 1002438657]

/-- Upper endpoints for the first failing line-MCA count. -/
def mcaCeiling : Fin 4 → ℕ := ![524288001, 796917761, 931135489, 1002438657]

theorem mcaCeiling_eq_listCeiling : mcaCeiling = listCeiling := rfl

theorem blsListFloor_eq (j : Fin 4) : blsListFloor j = blsListSafeErrors j + 1 := by
  fin_cases j <;> rfl

theorem listFloor255_eq (j : Fin 4) : listFloor255 j = listSafeErrors255 j + 1 := by
  fin_cases j <;> rfl

/-- Away from rate `1/2` the ceilings are those of the first version. -/
theorem listCeiling_eq_v1 (j : Fin 4) (hj : j ≠ 0) :
    listCeiling j = CarbonListTightFirstOrder.productionReservedCeiling j := by
  fin_cases j
  · exact absurd rfl hj
  all_goals rfl

theorem mcaCeiling_eq_v1 (j : Fin 4) (hj : j ≠ 0) :
    mcaCeiling j = SponsorRegimeBracket.mcaCeiling j := by
  fin_cases j
  · exact absurd rfl hj
  all_goals rfl

/-- What changed against `SponsorRegimeBracket`: both rate-`1/2` ceilings drop by `2^22` errors,
and every BLS list floor rises. -/
theorem improvement (j : Fin 4) :
    listCeiling 0 + 2 ^ 22 = CarbonListTightFirstOrder.productionReservedCeiling 0 ∧
    mcaCeiling 0 + 2 ^ 22 = SponsorRegimeBracket.mcaCeiling 0 ∧
    SponsorRegimeBracket.listFloor j < blsListFloor j ∧ blsListFloor j < listFloor255 j := by
  fin_cases j <;> decide

/-! ### Rate `1/2`: a class-size list and its line-MCA transfer -/

section Half

open AnchoredHalfRateSponsorList

variable {F : Type} [Field F]

/-- The list size certified at rate `1/2`: `2^128 + 2^125`. -/
def bigList : ℕ := 2 ^ 128 + 2 ^ 125

/-- Class-size form of `AnchoredHalfRateSponsorList.quotient_family`: whenever
`512 B` is below the exact family size, some exponent-sum class modulo `512` has more than `B`
members. The original statement asks for `B < 2^128`. -/
theorem quotient_family_large (B : ℕ)
    (hB : 512 * B < 217086736916601413743052182360046649429240) :
    ∃ ρ : ℕ, B < (members.filter fun S => (∑ i ∈ S, i.val) % 512 = ρ).card := by
  obtain ⟨ρ, -, hρ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := members) (t := range 512) (f := fun S => (∑ i ∈ S, i.val) % 512) (n := B)
    (fun S _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
    (by rw [card_range, card_members]; exact hB)
  exact ⟨ρ, hρ⟩

/-- `AnchoredHalfRateSponsorList.cyclic_failure` with the class-size hypothesis of
`quotient_family_large` in place of `B < 2^128`. The proof is the same. -/
theorem cyclic_failure_large {m B width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (g : Fˣ) (hg : orderOf g = (2 * m) * 256)
    (hB : 512 * B < 217086736916601413743052182360046649429240) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
      (((125 * (2 * m) + 1 : ℕ) : ℝ) / ((2 * m) * 256 : ℕ)) := by
  classical
  obtain ⟨hω, hω512⟩ := half_turn (F := F) g hm hg
  set ω : F := (g : F) ^ m with hωdef
  obtain ⟨ρ, hρ⟩ := quotient_family_large B hB
  set family := members.filter fun S => (∑ i ∈ S, i.val) % 512 = ρ with hfam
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
    simp only [TwoAnchorListWitness.locator, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, label]
  have hpow (S : Finset (Fin 256)) (hS : S ∈ family) : ω ^ (∑ i ∈ S, i.val) = ω ^ ρ := by
    have hr := (mem_filter.mp hS).2
    rw [← Nat.mod_add_div (∑ i ∈ S, i.val) 512, pow_add, pow_mul, hω512, one_pow, mul_one, hr]
  have hmem (S : Finset (Fin 256)) (hS : S ∈ family) : ∃ b f, S = member b f ∧ S.card = 129 :=
    mem_members (mem_filter.mp hS).1
  let p : Fin 256 := 0
  let q : Fin 256 := 128
  have hpq : p ≠ q := by decide
  have hshape (S : Finset (Fin 256)) (hS : S ∈ family) : S.card = 128 + 1 ∧ p ∉ S ∧ q ∉ S := by
    obtain ⟨b, f, rfl, hcard⟩ := hmem S hS
    refine ⟨hcard, fun h => ?_, fun h => ?_⟩
    · exact absurd (mem_member_val h).1 (by decide)
    · exact (mem_member_val h).2 rfl
  have hconst (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval 0 = (-1) ^ 129 * (ω ^ ρ) ^ 2 := by
    obtain ⟨b, f, -, hcard⟩ := hmem S hS
    rw [evalLoc, locator_zero, hcard, hpow S hS]
  have hap : a p = 1 := by rw [label]; simp [p]
  have hanchor (S : Finset (Fin 256)) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval (a p) ∈
          ({(-(ω ^ 128)) ^ 129 * ω ^ ρ * memberWeight ω} : Finset F) ∨
        (TwoAnchorListWitness.locator a S).eval (a q) ∈ (∅ : Finset F) := by
    left
    obtain ⟨b, f, hSe, hcard⟩ := hmem S hS
    have hS' := hS
    rw [hSe] at hS' hcard
    rw [mem_singleton, hap, evalLoc, hSe, locator_one hω, hcard, hpow _ hS']
  have hlow := TwoAnchorListWitness.locator_list_lower (ReservedFiberList.cyclicDomain g hg) a
    (fun i => Units.ne_zero (g ^ ((2 * m) * i.val))) (ReservedFiberList.cyclicDomain_pow hs g hg)
    p q hpq
    ({(-(ω ^ 128)) ^ 129 * ω ^ ρ * memberWeight ω} : Finset F) (∅ : Finset F) family
    ((-1) ^ 129 * (ω ^ ρ) ^ 2) 128 (2 * m) (by decide) hshape hconst hanchor
    (by simp) (by simp) (by simp; omega)
  simp only [Fintype.card_prod, Fintype.card_fin] at hlow
  have hnum : 256 * (2 * m) - ((128 + 1) * (2 * m) + (2 * m - 1) + 2 * m) =
      125 * (2 * m) + 1 := by omega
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

/-- `AnchoredHalfRateSponsorList.smooth_failure` with the class-size hypothesis. -/
theorem smooth_failure_large [Finite F] [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] {m B width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (hn : Fintype.card I = (2 * m) * 256)
    (hB : 512 * B < 217086736916601413743052182360046649429240) :
    (B : ℕ∞) < Lambda (ListInterpolationBoundary.words D (128 * (2 * m)) width)
      (((125 * (2 * m) + 1 : ℕ) : ℝ) / Fintype.card I) := by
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
  exact (cyclic_failure_large hm hw g.val hu hB).trans_le
    (SmoothSignedListProfile.list_le_of_scale e (ReedSolomon.Smooth.a D) scale
      (128 * (2 * m)) width _)

/-- **Scalar rate-`1/2` list at the sponsor length.** On every smooth domain of length `2^30`
over a finite field, the closed ball of radius `524288001` errors (agreement `549453823`)
contains more than `2^128 + 2^125` codewords of `RS[D, 2^29]`. -/
theorem half_scalar_list [Finite F] [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30) :
    (bigList : ℕ∞) < Lambda (ReedSolomon.code D (2 ^ 29) : Set (I → F))
      (((Fintype.card I - 549453823 : ℕ) : ℝ) / (Fintype.card I : ℝ)) := by
  have h := smooth_failure_large D (m := 2097152) (B := bigList) (width := 1) (by norm_num)
    one_pos (by rw [hn]; norm_num) (by unfold bigList; norm_num)
  have hk : 128 * (2 * 2097152) = 2 ^ 29 := by norm_num
  have ht : 125 * (2 * 2097152) + 1 = Fintype.card I - 549453823 := by rw [hn]; norm_num
  rw [hk, ht] at h
  refine h.trans_le (Lambda_le_of_injective_comp (ι := I) (A := Fin 1 → F) (B := F)
    (C := ListInterpolationBoundary.words D (2 ^ 29) 1)
    (D := (ReedSolomon.code D (2 ^ 29) : Set (I → F)))
    (e := fun x => x 0) ?_ ?_ _)
  · intro x y hxy
    funext i
    rw [Subsingleton.elim i 0]
    exact hxy
  · intro c hc
    exact hc 0

/-- The counting step: with a list of `2^128 + 2^125 + 1` codewords at `k = 2^29`, the bound of
`SameDomainListMca.from_list` forces more than `⌊q/2^128⌋` bad scalars for every `q < 2^256`. -/
theorem count_room {q G : ℕ} (hq : q < 2 ^ 256)
    (h : (bigList + 1) * (q + 1) ≤ G * (q + 1 + bigList * (2 ^ 29 - 1))) :
    q / 2 ^ 128 < G := by
  by_contra! hG
  have hB1 : q / 2 ^ 128 * 2 ^ 128 ≤ q := Nat.div_mul_le_self q _
  have hB2 : q / 2 ^ 128 < 2 ^ 128 := by omega
  generalize q / 2 ^ 128 = B at hB1 hB2 hG
  have h1 := h.trans (Nat.mul_le_mul_right (q + 1 + bigList * (2 ^ 29 - 1)) hG)
  have hB3 : B * (q + 1) ≤ (2 ^ 128 - 1) * (q + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hB2)
  unfold bigList at h1
  norm_num at h1 hB1 hB3
  nlinarith

/-- **Rate-`1/2` line-MCA failure at `524288001` errors.** On every smooth domain of length
`2^30` over a field with fewer than `2^256` elements, the line-MCA error of `RS[D, 2^29]` at
relative radius `524288001 / 2^30` exceeds `2^-128`. -/
theorem half_mca_fail [Fintype F] [DecidableEq F] {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (field : Fintype.card F < 2 ^ 256) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      (ReedSolomon.code D (2 ^ 29) : Set (I → F)) (gridPt (ι := I) 524288001) := by
  classical
  have hδ : (1 - gridPt (ι := I) 524288001) * (Fintype.card I : ℝ≥0) ≤
      ((549453823 : ℕ) : ℝ≥0) := by
    have hle : gridPt (ι := I) 524288001 ≤ 1 := gridPt_le_one (by rw [hn]; norm_num)
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub hle, NNReal.coe_one]
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hn]
    norm_num
  obtain ⟨u, v, hcount⟩ := SameDomainListMca.from_list D (gridPt (ι := I) 524288001)
    (k := 2 ^ 29) (t := 549453823) (L := bigList) (by norm_num) (by norm_num)
    (by rw [hn]; norm_num) hδ (half_scalar_list D hn)
  let C := (ReedSolomon.code D (2 ^ 29) : Set (I → F))
  let G := univ.filter (mcaEvent (F := F) C (gridPt (ι := I) 524288001) u v)
  have hrate := MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set C
    (gridPt (ι := I) 524288001) (![u, v] : WordStack F (Fin 2) I) G
    (fun γ hγ => (mem_filter.mp hγ).2)
  rw [SponsorRegimeBracket.threshold_eq]
  apply lt_of_not_ge
  intro hle
  have hsmall := (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos
    (by positivity)).1 (hrate.trans hle)
  exact (count_room field hcount).not_ge hsmall

end Half

/-! ### Prize-level statements over `ZMod p` at length `2^30` -/

section Prize

variable {p : ℕ} [Fact p.Prime]

theorem prizeDimension_zero : prizeDimension (ι := Fin (2 ^ 30)) 0 = 2 ^ 29 := by
  rw [prizeDimension, Fintype.card_fin]
  decide

/-- Every new certified safe count `e` lies beyond the Johnson count at length `n = 2^30`:
`(n - e)^2 ≤ n (k - 1)` with `k = n / 2^(j+1)`. -/
theorem safe_beyond_johnson_v2 (j : Fin 4) :
    (2 ^ 30 - blsListSafeErrors j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) ∧
    (2 ^ 30 - listSafeErrors255 j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) := by
  fin_cases j <;> decide

/-- The real radius of `2^30 - A` errors at length `2^30` is `1 - A/2^30`. -/
theorem grid_real30 {a A : ℕ} (hA : A ≤ 2 ^ 30) (ha : a = 2 ^ 30 - A) :
    ((gridPt (ι := Fin (2 ^ 30)) a : ℝ≥0) : ℝ) = 1 - (A : ℝ) / 2 ^ 30 := by
  subst ha
  have hcast : ((2 ^ 30 - A : ℕ) : ℝ) = (2 : ℝ) ^ 30 - A := by
    rw [Nat.cast_sub hA, Nat.cast_pow, Nat.cast_ofNat]
  rw [gridPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, Fintype.card_fin, hcast,
    Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self (by positivity)]

/-! #### Safety side: order-three hidden-derivative lists -/

/-- Order-three list safety at the four rates, at every width, for `P_BLS ≤ p`
(`ThirdOrderAllWidthLists.bls_production`). -/
theorem list_safe_bls (hlo : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4)
    (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
          Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) (blsListSafeErrors j) : ℝ≥0) : ℝ) ≤
      ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have h := ThirdOrderAllWidthLists.bls_production hlo j D width
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = (ThirdOrderAllWidthLists.blsProfiles j).k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have hr : ((gridPt (ι := Fin (2 ^ 30)) (blsListSafeErrors j) : ℝ≥0) : ℝ) =
      1 - ((ThirdOrderAllWidthLists.blsProfiles j).A : ℝ) / 2 ^ 30 :=
    grid_real30 (ThirdOrderAllWidthLists.bls_sound j).An
      (ThirdOrderAllWidthLists.bls_errors j).1.symm
  rw [hk, hr]
  exact h

/-- Order-three list safety at the four rates, at every width, for `2^255 ≤ p`
(`ThirdOrderAllWidthLists.production_budget`). -/
theorem list_safe_255 (hp : 2 ^ 255 ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4)
    (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
          Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) (listSafeErrors255 j) : ℝ≥0) : ℝ) ≤
      ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have h := ThirdOrderAllWidthLists.production_budget hp j D width
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = (ThirdOrderAllWidthLists.profiles j).k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have hr : ((gridPt (ι := Fin (2 ^ 30)) (listSafeErrors255 j) : ℝ≥0) : ℝ) =
      1 - ((ThirdOrderAllWidthLists.profiles j).A : ℝ) / 2 ^ 30 :=
    grid_real30 (ThirdOrderAllWidthLists.sound j).An (ThirdOrderAllWidthLists.errors j).1.symm
  rw [hk, hr]
  exact h

/-! #### Failure side -/

/-- The list answer exists and is at most `listCeiling j`, at every positive width: at rate
`1/2` by `AnchoredHalfRateSponsorList.sponsor_first_failure_le`, at the other rates by
`SponsorRegimeBracket.list_ceiling`. -/
theorem list_ceiling_v2 (hhi : p < 2 ^ 256) (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D]
    (j : Fin 4) (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧ e.val ≤ listCeiling j := by
  by_cases hj : j = 0
  · subst hj
    exact AnchoredHalfRateSponsorList.sponsor_first_failure_le D (Fintype.card_fin _)
      (by rwa [ZMod.card]) width
  · obtain ⟨e, he, hle⟩ := SponsorRegimeBracket.list_ceiling hhi D j width
    exact ⟨e, he, hle.trans_eq (listCeiling_eq_v1 j hj).symm⟩

/-- Line-MCA failure at `mcaCeiling j` errors, at every positive width: at rate `1/2` by
`half_mca_fail`, at the other rates by `SponsorRegimeBracket.mca_fail`. -/
theorem mca_fail_v2 (hhi : p < 2 ^ 256) (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D]
    (j : Fin 4) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) (mcaCeiling j)) := by
  by_cases hj : j = 0
  · subst hj
    rw [epsMCA_interleaved_eq, prizeDimension_zero]
    exact half_mca_fail D (Fintype.card_fin _) (by rwa [ZMod.card])
  · rw [mcaCeiling_eq_v1 j hj]
    exact SponsorRegimeBracket.mca_fail hhi D j width

/-- The MCA answer exists and is at most `mcaCeiling j`. -/
theorem mca_ceiling_v2 [SampleableType (ZMod p)] (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧ e.val ≤ mcaCeiling j := by
  have hfail := mca_fail_v2 hhi D j 1
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError] at hfail
  exact SponsorRegimeBracket.mca_le_of_fail D
    (by rw [Fintype.card_fin]; fin_cases j <;> decide) hfail

/-! #### The consolidated brackets -/

/-- **Sponsor-regime bracket, BLS range, second version.** For every prime `P_BLS ≤ p < 2^256`,
every smooth domain `D : Fin (2^30) ↪ ZMod p`, every prize rate index `j` and every positive
interleaving width, the exact list answer and the exact line-MCA answer both exist, with
`blsListFloor j ≤ e_list ≤ listCeiling j` and `blsMcaFloor j ≤ e_mca ≤ mcaCeiling j`. In rate
order the list brackets are `[343717678, 524288001]`, `[589792335, 796917761]`,
`[752465496, 931135489]`, `[858958761, 1002438657]` and the MCA brackets are
`[332922881, 524288001]`, `[570425345, 796917761]`, `[734003201, 931135489]`,
`[843055105, 1002438657]`. -/
theorem bls_bracket_v2 (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      blsListFloor j ≤ e.val ∧ e.val ≤ listCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      SponsorRegimeBracket.blsMcaFloor j ≤ e.val ∧ e.val ≤ mcaCeiling j) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he, hle⟩ := list_ceiling_v2 hhi D j width
    have hfloor := SponsorRegimeBracket.list_floor_of_safe D
      (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le j)
      (by rw [Fintype.card_fin]; fin_cases j <;> decide)
      (list_safe_bls hlo D j width) he
    exact ⟨e, he, (blsListFloor_eq j).trans_le hfloor, hle⟩
  · obtain ⟨e, he, hle⟩ := mca_ceiling_v2 hhi D j
    have hfloor := SponsorRegimeBracket.mca_floor_of_safe D
      (by rw [Fintype.card_fin]; fin_cases j <;> decide)
      (SponsorRegimeBracket.mca_safe_bls hlo D j) he
    exact ⟨e, he, (SponsorRegimeBracket.blsMcaFloor_eq j).trans_le hfloor, hle⟩

/-- **Sponsor-regime bracket, every prime above `2^246`, second version.** The list floors are
the order-two `SponsorRegimeBracket.listFloor` (`SecondOrderAllWidthLists.production_budget`,
valid for `2^222 ≤ p`): no order-three bound covers the whole range `[2^246, 2^256)`. The MCA
floors are `SponsorRegimeBracket.mcaFloor246`. In rate order the list brackets are
`[338952193, 524288001]`, `[581959681, 796917761]`, `[743964673, 931135489]`,
`[850657281, 1002438657]` and the MCA brackets are `[332922881, 524288001]`,
`[570163201, 796917761]`, `[731119617, 931135489]`, `[839385089, 1002438657]`. -/
theorem prime246_bracket_v2 (hlo : 2 ^ 246 ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      SponsorRegimeBracket.listFloor j ≤ e.val ∧ e.val ≤ listCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      SponsorRegimeBracket.mcaFloor246 j ≤ e.val ∧ e.val ≤ mcaCeiling j) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he, hle⟩ := list_ceiling_v2 hhi D j width
    have hfloor := SponsorRegimeBracket.list_floor_of_safe D
      (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le j)
      (by rw [Fintype.card_fin]; fin_cases j <;> decide)
      (SponsorRegimeBracket.list_safe (le_trans (by decide) hlo) D j width) he
    exact ⟨e, he, (SponsorRegimeBracket.listFloor_eq j).trans_le hfloor, hle⟩
  · obtain ⟨e, he, hle⟩ := mca_ceiling_v2 hhi D j
    have hfloor := SponsorRegimeBracket.mca_floor_of_safe D
      (by rw [Fintype.card_fin]; fin_cases j <;> decide)
      (SponsorRegimeBracket.mca_safe_squarefree hlo D j) he
    exact ⟨e, he, (SponsorRegimeBracket.mcaFloor246_eq j).trans_le hfloor, hle⟩

/-- **Sponsor-regime bracket, every prime above `2^255`.** The order-three budget-`2^127` list
floors `listFloor255` (`ThirdOrderAllWidthLists.production_budget`) and, since `P_BLS < 2^255`,
the BLS MCA floors. In rate order the list brackets are `[343791977, 524288001]`,
`[589897483, 796917761]`, `[752565292, 931135489]`, `[859049194, 1002438657]`. -/
theorem prime255_bracket_v2 (hlo : 2 ^ 255 ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      listFloor255 j ≤ e.val ∧ e.val ≤ listCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      SponsorRegimeBracket.blsMcaFloor j ≤ e.val ∧ e.val ≤ mcaCeiling j) := by
  refine ⟨?_, (bls_bracket_v2 (le_trans (by decide) hlo) hhi D j width).2⟩
  obtain ⟨e, he, hle⟩ := list_ceiling_v2 hhi D j width
  have hfloor := SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le j)
    (by rw [Fintype.card_fin]; fin_cases j <;> decide)
    (list_safe_255 hlo D j width) he
  exact ⟨e, he, (listFloor255_eq j).trans_le hfloor, hle⟩

/-- The second-version bracket on the named BLS12-381 scalar field. -/
theorem bls_field_bracket_v2 (D : Fin (2 ^ 30) ↪ ZMod BlsScalarSubgroup.P)
    [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ) [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      blsListFloor j ≤ e.val ∧ e.val ≤ listCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      SponsorRegimeBracket.blsMcaFloor j ≤ e.val ∧ e.val ≤ mcaCeiling j) :=
  bls_bracket_v2 le_rfl (by decide) D j width

/-! #### The operational line-MCA threshold `δ*` -/

/-- **Line-MCA `δ*`, BLS range, second version.** At every positive width,
`blsMcaSafeErrors j / 2^30 ≤ δ* ≤ mcaCeiling j / 2^30`. -/
theorem bls_mca_deltaStar_v2 (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    gridPt (ι := Fin (2 ^ 30)) (SponsorRegimeBracket.blsMcaSafeErrors j) ≤
        MCAThresholdLedger.mcaDeltaStar (F := ZMod p)
          ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
            Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width)) ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ∧
      MCAThresholdLedger.mcaDeltaStar (F := ZMod p)
          ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
            Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width)) ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ≤
        gridPt (ι := Fin (2 ^ 30)) (mcaCeiling j) :=
  ⟨(SponsorRegimeBracket.bls_mca_deltaStar hlo hhi D j width).1,
    MCAThresholdLedger.mcaDeltaStar_le_of_bad _ _ (mca_fail_v2 hhi D j width)⟩

/-- **Line-MCA `δ*`, every prime above `2^246`, second version.** At every positive width,
`mcaSafeErrors246 j / 2^30 ≤ δ* ≤ mcaCeiling j / 2^30`. -/
theorem prime246_mca_deltaStar_v2 (hlo : 2 ^ 246 ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    gridPt (ι := Fin (2 ^ 30)) (SponsorRegimeBracket.mcaSafeErrors246 j) ≤
        MCAThresholdLedger.mcaDeltaStar (F := ZMod p)
          ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
            Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width)) ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ∧
      MCAThresholdLedger.mcaDeltaStar (F := ZMod p)
          ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
            Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width)) ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ≤
        gridPt (ι := Fin (2 ^ 30)) (mcaCeiling j) :=
  ⟨(SponsorRegimeBracket.prime246_mca_deltaStar hlo hhi D j width).1,
    MCAThresholdLedger.mcaDeltaStar_le_of_bad _ _ (mca_fail_v2 hhi D j width)⟩

/-! #### Non-vacuity on the explicit BLS12-381 domain of order `2^30` -/

/-- The hypotheses of `bls_bracket_v2` are satisfiable: on the explicit smooth domain
`SponsorRegimeBracket.domain30` (the order-`2^30` subgroup of the BLS12-381 scalar field), both
answers exist and lie in the second-version brackets at every rate and every positive width. -/
theorem domain30_bracket_v2 (j : Fin 4) (width : ℕ) [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer SponsorRegimeBracket.domain30 (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) width = some e ∧
      blsListFloor j ≤ e.val ∧ e.val ≤ listCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer SponsorRegimeBracket.domain30 (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      SponsorRegimeBracket.blsMcaFloor j ≤ e.val ∧ e.val ≤ mcaCeiling j) :=
  bls_field_bracket_v2 SponsorRegimeBracket.domain30 j width

end Prize

end ProximityGap.SponsorRegimeBracketV2

#print axioms ProximityGap.SponsorRegimeBracketV2.half_scalar_list
#print axioms ProximityGap.SponsorRegimeBracketV2.half_mca_fail
#print axioms ProximityGap.SponsorRegimeBracketV2.bls_bracket_v2
#print axioms ProximityGap.SponsorRegimeBracketV2.prime246_bracket_v2
#print axioms ProximityGap.SponsorRegimeBracketV2.prime255_bracket_v2
#print axioms ProximityGap.SponsorRegimeBracketV2.bls_field_bracket_v2
#print axioms ProximityGap.SponsorRegimeBracketV2.bls_mca_deltaStar_v2
#print axioms ProximityGap.SponsorRegimeBracketV2.prime246_mca_deltaStar_v2
#print axioms ProximityGap.SponsorRegimeBracketV2.domain30_bracket_v2
#print axioms ProximityGap.SponsorRegimeBracketV2.improvement
#print axioms ProximityGap.SponsorRegimeBracketV2.safe_beyond_johnson_v2
