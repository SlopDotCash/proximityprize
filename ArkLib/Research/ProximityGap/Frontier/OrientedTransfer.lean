/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/

import ArkLib.Research.ProximityGap.Frontier.DoubleRoot
import ArkLib.Research.ProximityGap.Frontier.PoleLambda
import ArkLib.Research.ProximityGap.Frontier.SiblingScore

/-! # Improved half-rate first-failure bounds with the two orientations

Select a common phase class of the doubled assignment family. The palette
uses two signs per signature vector and costs no more than before doubling.
The pole lift realizes a single centre on the cyclic domain, and transport
gives operational bounds on every smooth domain of the specified size.
-/

namespace ProximityGap.DoubleRoot

open Code CoreDefinitions Finset Polynomial ProximityPrize SponsorRegimeCeilings
open SiblingScore
open scoped BigOperators NNReal ENNReal

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

variable (cost : Triple → ℕ) (mask : Finset ℕ)

theorem large (B : ℕ) (hB : 256 * B < population cost mask * 2) :
    ∃ ρ : ℕ, B < (((picks cost mask) ×ˢ (univ : Finset Bool)).filter
      fun z => phase z % 512 = ρ).card := by
  have ht : ((range 512).filter fun r => r % 2 = 0).card = 256 := by decide
  obtain ⟨ρ, -, hρ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (picks cost mask) ×ˢ (univ : Finset Bool))
    (t := (range 512).filter fun r => r % 2 = 0)
    (f := fun z => phase z % 512) (n := B)
    (by
      intro z _
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
      have := member_sum_even z.1
      unfold phase
      split <;> omega)
    (by rw [ht, card_product, card_picks, card_univ, Fintype.card_bool]; exact hB)
  exact ⟨ρ, hρ⟩

variable {F : Type} [Field F]

noncomputable def palette [DecidableEq F] (ω : F) (ρ : ℕ) : Finset F :=
  ((univ : Finset (Fin 2)) ×ˢ ball cost mask).image fun x => -negVal ω ρ x.1.val x.2

theorem palette_size [DecidableEq F] (ω : F) (ρ : ℕ) :
    (palette cost mask ω ρ).card ≤ 2 * volume cost mask := by
  unfold palette
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_fin, card_ball]

theorem packet [DecidableEq F] {ω : F} (hω : ω ^ 256 = -1)
    (a : Fin 256 ↪ F) (ha : ∀ i, a i = (ω ^ i.val) ^ 2)
    (z : Choice) (hz : z.1 ∈ picks cost mask) (ρ : ℕ) (hρ : phase z % 512 = ρ) :
    (sites z).card = 130 ∧ (0 : Fin 256) ∉ sites z ∧ (128 : Fin 256) ∉ sites z ∧
    (PolePalette.loc a (sites z)).eval 0 = (-1) ^ 130 * (ω ^ ρ) ^ 2 ∧
    (PolePalette.loc a (sites z)).eval 1 = (-(ω ^ 128)) ^ 130 * ω ^ ρ * memberWeight ω ∧
    (PolePalette.loc a (sites z)).eval (-1) ∈ palette cost mask ω ρ := by
  have ⟨hs, hv⟩ := (mem_picks cost mask _).mp hz
  have hc : (member z.1).card = 130 := by rw [card_member, hs]
  have hl (x : F) : (PolePalette.loc a (sites z)).eval x = atPoint ω (sites z) x := by
    simp only [PolePalette.loc, eval_prod, eval_sub, eval_X, eval_C, ha, atPoint]
  obtain ⟨hsize, hp, hq⟩ := shape z hc
  obtain ⟨h0, h1, hn⟩ := three hω z hc
  rw [hl, hl, hl, h0, h1, hn, neg_pow_mod hω (phase z), hρ]
  refine ⟨hsize, hp, hq, rfl, rfl, mem_image.mpr
    ⟨(⟨signIdx z % 2, Nat.mod_lt _ (by decide)⟩, dvec z.1), ?_, ?_⟩⟩
  · exact mem_product.mpr ⟨mem_univ _, (mem_ball cost mask _).mpr hv⟩
  · simp only [negVal]
    rw [neg_pow_mod hω (phase z), hρ, neg_one_pow_eq_pow_mod_two (n := signIdx z)]

theorem cyclic [DecidableEq F] {m B width K : ℕ} (hm : 0 < m) (hw : 0 < width)
    (g : Fˣ) (hg : orderOf g = (2 * m) * 256)
    (hB : 256 * B < population cost mask * 2) (hK : 2 * volume cost mask = K) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
      (((125 * (2 * m) + 1 - (2 * m) / K : ℕ) : ℝ) / ((2 * m) * 256 : ℕ)) := by
  classical
  obtain ⟨hω, -⟩ := AnchoredHalfRateSponsorList.half_turn (F := F) g hm hg
  set ω : F := (g : F) ^ m with hωdef
  obtain ⟨ρ, hρ⟩ := large cost mask B hB
  let good := ((picks cost mask) ×ˢ (univ : Finset Bool)).filter fun z => phase z % 512 = ρ
  let family := good.image sites
  have hpop : B < family.card := by
    unfold family
    rw [card_image_of_injective _ sites_inj]
    exact hρ
  have hne : family.Nonempty := card_pos.mp (Nat.zero_le B |>.trans_lt hpop)
  have hs : 0 < 2 * m := by omega
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, hs⟩⟩
  let a := ReservedFiberList.cyclicLabels hs g hg
  have label (i : Fin 256) : a i = (ω ^ i.val) ^ 2 := by
    change (g : F) ^ ((2 * m) * i.val) = (((g : F) ^ m) ^ i.val) ^ 2
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have hap : a 0 = 1 := by rw [label]; simp
  have haq : a 128 = -1 := by
    rw [label]
    exact (roots_of hω).1
  have hpowers (i j) : ReservedFiberList.cyclicDomain g hg (i,j) ^ (2 * m) = a i := by
    simpa only [Fintype.card_fin] using ReservedFiberList.cyclicDomain_pow hs g hg (i,j)
  have hcap : (palette cost mask ω ρ).card * (2 * m / K) ≤ 2 * m :=
    (Nat.mul_le_mul_right _ ((palette_size cost mask ω ρ).trans hK.le)).trans (Nat.mul_div_le _ _)
  have hlow := PolePalette.lower (ReservedFiberList.cyclicDomain g hg) a 0 128
    hap (by decide) (fun i => Units.ne_zero (g ^ ((2 * m) * i.val)))
    (b := 128) (Fintype.card_fin _) hs (by decide) hpowers family hne
    ((-1) ^ 130 * (ω ^ ρ) ^ 2) ((-(ω ^ 128)) ^ 130 * ω ^ ρ * memberWeight ω)
    (palette cost mask ω ρ) hcap (by
      intro S hS
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hS
      obtain ⟨hp, he⟩ := mem_filter.mp hz
      rw [haq]
      exact packet cost mask hω a label z (mem_product.mp hp).1 ρ he)
  simp only [Fintype.card_prod, Fintype.card_fin] at hlow
  have gain_le : (2 * m) / K ≤ 2 * m := Nat.div_le_self _ _
  have hnum : 256 * (2 * m) - ((128 + 2) * (2 * m) + (2 * m - 1) + (2 * m) / K) =
      125 * (2 * m) + 1 - (2 * m) / K := by omega
  rw [hnum, show 256 * (2 * m) = (2 * m) * 256 from Nat.mul_comm _ _] at hlow
  have hpop' : (B : ℕ∞) < family.card := by exact_mod_cast hpop
  let rep (x : F) : Fin width → F := fun _ => x
  have hrep : Function.Injective rep := fun x y he => congrFun he ⟨0, hw⟩
  exact lt_of_lt_of_le (hpop'.trans_le hlow) (Lambda_le_of_injective_comp (e := rep) hrep
    (C := (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
      Set (Fin 256 × Fin (2 * m) → F)))
    (D := interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hg) (128 * (2 * m)) :
        Set (Fin 256 × Fin (2 * m) → F)))
    (fun _ h _ => h) _)

variable {I : Type} [Fintype F] [DecidableEq F] [Fintype I]

/-- First failing list answer for any sibling selection with enough assignments. -/
theorem first_failure (D : I ↪ F) [ReedSolomon.Smooth D]
    {m K : ℕ} (hm : 0 < m) (hn : Fintype.card I = (2 * m) * 256)
    (hB : 256 * (Fintype.card F / 2 ^ 128) < population cost mask * 2)
    (hK : 2 * volume cost mask = K) (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧
      e.val ≤ 125 * (2 * m) + 1 - (2 * m) / K := by
  let E := 125 * (2 * m) + 1 - (2 * m) / K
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
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, E]
    exact SponsorListLift.lift_from_cyclic D (K := K) hn (fun g hg =>
      cyclic cost mask hm (NeZero.pos width) g hg hB hK)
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

#print axioms packet
#print axioms cyclic
#print axioms first_failure

end ProximityGap.DoubleRoot
