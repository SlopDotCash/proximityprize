/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.UniformThreeHeadExclusions
import ArkLib.Research.ProximityGap.Frontier.DimensionRaiseMCA
import ArkLib.Research.ProximityGap.Frontier.ExceptionalHeadLocatorMass
import ArkLib.Research.ProximityGap.Frontier.PrimitiveReceivedInterpolation
import ArkLib.Research.ProximityGap.Frontier.SecondPrimePrimitiveSurface
import ArkLib.Research.ProximityGap.Frontier.PlateauThreeHeadPredecessor
import ArkLib.Research.ProximityGap.Frontier._MCAAdjacentFloorExactPin
import ArkLib.Research.ProximityGap.Frontier._MCAReindexThresholdEquiv
import ArkLib.Research.ProximityGap.Frontier.BoundarySecurityBudget
import ArkLib.Data.CodingTheory.ProximityGap.InterleavingStabilityLedger
import ArkLib.Data.CodingTheory.ProximityGap.InterleavingStabilityMCA

/-! # Uniform three-head threshold and rate-one-sixteenth five-eighths plateau

Formalizes the length-uniform opening theorems of
`docs/research/proximity-gap/uniform-three-head-threshold.md` and
`docs/research/proximity-gap/rate-sixteenth-three-head-plateau.md` across EVERY
domain length `n = 16 * k ≥ 2^30`, EVERY finite field `F` of characteristic `p > 3 * n^2`,
EVERY injective `n`-point evaluation domain, and EVERY positive interleaving width. The
fixed-length (`n = 2^30`) sections of those notes are the subject of other modules
(`DimensionThreeHeadWindow`, `FiveEighthsPlateauThreshold`, `DegreeTenDeficitWindow`), which
need only characteristic above `1,744,830,589` at that length. Here the characteristic
hypothesis enters only through `2 * n < p` (upper bounds) and `3 * n ^ 2 < |F|` (three-head
constructions), as the statements of `uniform_three_head_eps_upper`,
`uniform_three_head_eps_lower` and `uniform_plateau_predecessor_cap` show.

1. **Exact three-head numerator (`uniform_three_head_epsMCA_eq`)**:
   For `2 ≤ k' ≤ n / 16` and `e_min = ⌊2(n - k') / 3⌋ + 1 ≤ e ≤ n - (⌊n / 3⌋ - 1) = e_max`,
   `epsMCA ((ReedSolomon.code dom k') ^⋈ (Fin width)) (e / n) = 3 * (e + 1) / |F|`.
2. **Exact operational real threshold (`uniform_three_head_threshold`, `uniform_three_head_threshold_128`)**:
   For every integer budget `3 * e_min ≤ B ≤ 3 * (e_max + 1) + 2`,
   `mcaDeltaStar = ⌊B / 3⌋ / n` and `epsMCA ... δ ≤ tol ↔ δ < ⌊B / 3⌋ / n`.
3. **Exact five-eighths plateau at rate `1/16` (`uniform_five_eighths_plateau`,
   `uniform_five_eighths_plateau_128`)**:
   For every integer budget `20 * k + 1 + ⌊(10 * k - 1) / 3⌋ ≤ B ≤ 30 * k + 2`,
   `mcaDeltaStar = 5 / 8` and `epsMCA ... δ ≤ tol ↔ δ < 5 / 8`.
-/

set_option autoImplicit false
noncomputable section

open Polynomial Finset Code
open scoped NNReal ENNReal BigOperators

namespace ArkLib.ProximityGap.Frontier.UniformThreeHeadThreshold

open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open SecondPrimeQuarticInterpolation SecondPrimeSectionResultant
open SecondPrimeActualPopulations UniformThreeHeadExclusions
open HalfPredecessorBadEventRichPointBridge HalfPredecessorLineCoreGeometry
open HalfPredecessorSecantLines HalfPredecessorRateEighthFullWiring
open HalfPredecessorRateQuarterDeterminantMultiplicity
open HalfPredecessorRateQuarterDeterminantCollapse
open ThreeHeadDeterminantCover TerminalCollinearHeadCount

/-! ## General arithmetic and field helpers -/

private theorem char_le_card {F : Type*} [Field F] [Fintype F] {p : ℕ} [CharP F p] :
    p ≤ Fintype.card F := by
  have hinj : Function.Injective (fun i : Fin p => (i.val : F)) := by
    intro a b hab
    wlog hle : a.val ≤ b.val generalizing a b
    · exact (this hab.symm (by omega)).symm
    have hsub : ((b.val - a.val : ℕ) : F) = 0 := by
      dsimp only at hab
      rw [Nat.cast_sub hle, hab, sub_self]
    have hdvd : p ∣ b.val - a.val := (CharP.cast_eq_zero_iff F p _).mp hsub
    have h0 : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective _ hinj

private theorem agreement_ceiling_general {I : Type*} [Fintype I] {n e : ℕ}
    (hn : Fintype.card I = n) (hn0 : 0 < n) :
    ⌈(1 - (e : ℝ≥0) / (n : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ = n - e := by
  rw [hn, tsub_mul, one_mul, div_mul_cancel₀ _ (by positivity), ← Nat.cast_tsub, Nat.ceil_natCast]

private theorem factor_sum_le {A : Type*} [DecidableEq A] (U : Multiset A) (D : A → ℕ) :
    ∑ f ∈ U.toFinset, D f ≤ (U.map D).sum := by
  change (U.dedup.map D).sum ≤ _
  obtain ⟨R, h⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le U)
  calc _ ≤ (U.dedup.map D).sum + (R.map D).sum := Nat.le_add_right _ _
       _ = _ := by conv_rhs => rw [h, Multiset.map_add, Multiset.sum_add]

private theorem card_monomials_sum (s v d t : ℕ) :
    Fintype.card (Monomials s v d t) = ∑ j ∈ Finset.range (v + 1), (s + 1 - j) * (t - j * d) := by
  simp only [Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => (s + 1 - j) * (t - j * d))]

private theorem line_occupancy_le_general {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F] {dom : I ↪ F} {k : ℕ} {δ : ℝ≥0}
    {u : WordStack F (Fin 2) I} (fam : BadScalarRichPointFamily dom k δ u)
    {n t e : ℕ} (hn : Fintype.card I = n) (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hte : t + e = n) {h : LineParameter F} (hh : h ∈ lineParameters fam) :
    (pointsOn fam h).card ≤ e + 1 := by
  let c := (jointCore dom (u 0) (u 1) h.1 h.2).card
  have hpack := pointsOn_card_mul_max_add_core_le fam hh
  have hsub : max 1 (t - c) ≤ max 1 (⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ - c) :=
    max_le_max_left 1 (Nat.sub_le_sub_right ht c)
  have h1 : (pointsOn fam h).card * max 1 (t - c) + c ≤ n := by
    have h0 := (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsub) c).trans hpack
    rwa [hn] at h0
  by_cases hct : t ≤ c
  · have hm : (pointsOn fam h).card ≤ (pointsOn fam h).card * max 1 (t - c) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · by_cases hp0 : (pointsOn fam h).card = 0
    · omega
    · have hmax : t - c ≤ max 1 (t - c) := Nat.le_max_right 1 (t - c)
      have hmul : (pointsOn fam h).card * (t - c) + c ≤ n :=
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hmax) c).trans h1
      have hge1 : 1 ≤ t - c := by omega
      have hsplit : (pointsOn fam h).card * (t - c) =
          ((pointsOn fam h).card - 1) * (t - c) + (t - c) := by
        cases hq : (pointsOn fam h).card with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
      have hlow : (pointsOn fam h).card - 1 ≤ ((pointsOn fam h).card - 1) * (t - c) :=
        Nat.le_mul_of_pos_right _ hge1
      omega

private theorem core_lower_of_rich {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F] {dom : I ↪ F} {k : ℕ} {δ : ℝ≥0}
    {u : WordStack F (Fin 2) I} (fam : BadScalarRichPointFamily dom k δ u)
    {n t e : ℕ} (hn : Fintype.card I = n) (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hte : t + e = n) {h : LineParameter F} (hh : h ∈ lineParameters fam)
    {L : ℕ} (hL : 0 < L) (hrich : L < (pointsOn fam h).card) :
    t - e / L ≤ (jointCore dom (u 0) (u 1) h.1 h.2).card := by
  have hpack := pointsOn_card_mul_max_add_core_le fam hh
  set c := (jointCore dom (u 0) (u 1) h.1 h.2).card
  by_cases hct : t ≤ c
  · exact (Nat.sub_le t (e / L)).trans hct
  · push Not at hct
    have h1 : (pointsOn fam h).card * (t - c) + c ≤ n := by
      have hsub : t - c ≤ max 1 (⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ - c) :=
        (Nat.sub_le_sub_right ht c).trans (Nat.le_max_right 1 _)
      have h0 := (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsub) c).trans hpack
      rwa [hn] at h0
    have h2 : L * (t - c) ≤ e := by
      have hmul : (L + 1) * (t - c) ≤ (pointsOn fam h).card * (t - c) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul
      omega
    have h3 : t - c ≤ e / L := (Nat.le_div_iff_mul_le hL).mpr (by rw [Nat.mul_comm]; exact h2)
    omega

/-! ## Part 1: Uniform Three-Head Upper Bound (`5n/8 ≤ e ≤ e_max`) -/

section UniformUpper

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Uniform rate-`1/16` bad-scalar cap `fam.G.card ≤ 3 * (e + 1)` across the full three-head
window `10 * k ≤ e ≤ 16 * k - (16 * k / 3 - 1)` for every `k ≥ 2^26` and `p > 2 * (16 * k)`. -/
theorem uniform_three_head_badCount_le {k e p : ℕ} (hk : 2 ^ 26 ≤ k)
    [CharP F p] (hp : 2 * (16 * k) < p)
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom k δ u)
    (hn : Fintype.card I = 16 * k)
    (hl : 10 * k ≤ e) (hu : e ≤ 16 * k - (16 * k / 3 - 1))
    (ht : ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ = 16 * k - e) :
    fam.G.card ≤ 3 * (e + 1) := by
  classical
  let K := AlgebraicClosure F
  let φ : F →+* K := algebraMap F K
  let _ : CharP K p := charP_of_injective_ringHom φ.injective p
  let dom' : I ↪ K := dom.trans ⟨φ, φ.injective⟩
  let u₀ (i : I) := φ (u 0 i)
  let u₁ (i : I) := φ (u 1 i)
  let n := 16 * k
  let d := k - 1
  let t₀ := n / 3 - 1
  have ht0 : t₀ ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ := by rw [ht]; dsimp [t₀, n]; omega
  have hfit (z : F) (hz : z ∈ fam.G) :
      ((fam.q z).map φ).natDegree ≤ d ∧
      ∃ S : Finset I, t₀ ≤ S.card ∧ ∀ i ∈ S, ((fam.q z).map φ).eval (dom' i) = u₀ i + φ z * u₁ i := by
    refine ⟨natDegree_map_le.trans (by have := fam.degree_lt z hz; dsimp [d]; omega),
      fullAgreement dom (u 0) (u 1) z (fam.q z), ht0.trans (fam.threshold_le z hz), ?_⟩
    intro i hi
    change ((fam.q z).map φ).eval (φ (dom i)) = _
    rw [eval_map_apply]
    simpa only [u₀, u₁, map_add, map_mul] using congrArg φ (mem_filter.mp hi).2
  obtain ⟨c, hc, hline, _⟩ := exists_curve (s := 34) (v := 4) (d := d) (t := t₀) dom' u₀ u₁
    (by dsimp [t₀, n]; omega) (by
      rw [hn, card_monomials_sum]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      dsimp only [n, d, t₀] at *
      omega)
  let Q := surface c
  have hQ : Q ≠ 0 := surface_ne_zero hc
  have hQtri : ∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ 34 :=
    fun j i a h => (surface_support c h).2.1
  have hQshape : ∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ 34 ∧ a < t₀ :=
    fun j i a h => ⟨(surface_support c h).2.1, by have := (surface_support c h).2.2; omega⟩
  have hQdeg : Q.natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj; ext i a; simp only [coeff_zero]; by_contra h
    exact hj.not_ge (surface_support c h).1
  let P := Q.primPart
  have hP : P ≠ 0 := primPart_ne_zero _
  have hPdiv : P ∣ Q := primPart_dvd _
  have hPdeg : P.natDegree ≤ 4 := (natDegree_primPart Q).le.trans hQdeg
  have hPcov (z : F) (hz : z ∈ fam.G) : P.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0 := by
    obtain ⟨hdeg, S, hS, ha⟩ := hfit z hz
    exact PrimitiveReceivedInterpolation.raw_primitive_section dom' u₀ u₁ hc
      (by dsimp [t₀, n]; omega) hline (φ z) _ hdeg S hS ha
  obtain ⟨T, hT, hTsum, hTcard, hcover⟩ :=
    SecondPrimePrimitiveSurface.factor_cover P hP (isPrimitive_primPart _)
  let U := T.toFinset
  let pop (f : K[X][X][X]) := fam.G.filter fun z => f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0
  have hUsum : ∑ f ∈ U, f.natDegree ≤ 4 := (factor_sum_le T _).trans (hTsum.le.trans hPdeg)
  have hUcard : U.card ≤ 4 := T.toFinset_card_le.trans (hTcard.trans hPdeg)
  have hUcov : fam.G ⊆ U.biUnion pop := by
    intro z hz
    obtain ⟨f, hf, hroot⟩ := hcover _ _ (hPcov z hz)
    exact mem_biUnion.mpr ⟨f, Multiset.mem_toFinset.mpr hf, mem_filter.mpr ⟨hz, hroot⟩⟩
  have hmass : fam.G.card ≤ ∑ f ∈ U, (pop f).card :=
    (card_le_card hUcov).trans card_biUnion_le
  have hocc (L : LineParameter F) (hL : L ∈ lineParameters fam) : (pointsOn fam L).card ≤ e + 1 :=
    line_occupancy_le_general fam hn ht.ge (by omega) hL
  have hfacBounds (f : K[X][X][X]) (hf : f ∈ U) :
      0 < f.natDegree ∧
      (f.natDegree = 4 → (pop f).card ≤ 268435546) ∧
      (f.natDegree = 3 → (pop f).card < 5 * n / 4 - 34) ∧
      (f.natDegree = 2 → (pop f).card ≤ 263) ∧
      (f.natDegree = 1 → (185 ≤ (pop f).card →
        ∃ L ∈ lineParameters fam, pop f ⊆ pointsOn fam L) ∧ (pop f).card ≤ e + 1) := by
    obtain ⟨hi, hpos, hfP⟩ := hT f (Multiset.mem_toFinset.mp hf)
    have hfQ : f ∣ Q := hfP.trans hPdiv
    have hft := factor_triangle hQ hfQ hQtri
    refine ⟨hpos, ?_, ?_, ?_, ?_⟩
    · intro h4
      exact uniform_quartic_label_cap hk φ (p := p) (by omega) dom δ u hn ht0 fam Q f hQ hfQ hi h4
        hQtri (pop f) (filter_subset ..) (fun z hz => (mem_filter.mp hz).2)
    · intro h3
      exact uniform_cubic_label_cap hk φ (p := p) hp dom δ u hn ht0 fam Q f hQ hi hfQ h3 hQtri
        (pop f) (filter_subset ..) (fun z hz => (mem_filter.mp hz).2)
    · intro h2
      exact uniform_quadratic_cap hk fam φ (p := p) (by dsimp [n] at *; omega) Q f hQ hfQ hi h2
        hQshape hn ht0 (pop f) (filter_subset ..) (fun z hz => (mem_filter.mp hz).2)
    · intro h1
      have hhead (j : ℕ) : (f.coeff j).natDegree ≤ 34 - j := by
        by_cases hz : f.coeff j = 0
        · simp [hz]
        · have := hft j hz; omega
      have hextr : 185 ≤ (pop f).card → ∃ L ∈ lineParameters fam, pop f ⊆ pointsOn fam L :=
        fun hbig => uniform_linear_extraction hk fam φ hn ht0 f hi h1 (hhead 0) (hhead 1)
          (pop f) (filter_subset ..) hbig (fun z hz => (mem_filter.mp hz).2)
      refine ⟨hextr, ?_⟩
      by_cases hbig : 185 ≤ (pop f).card
      · obtain ⟨L, hL, hsub⟩ := hextr hbig
        exact (card_le_card hsub).trans (hocc L hL)
      · omega
  by_contra! hbig
  -- Eliminate any nonlinear factor f ∈ U (natDegree ≥ 2)
  have hallLin : ∀ f ∈ U, f.natDegree = 1 := by
    intro f hf
    have hpos := (hfacBounds f hf).1
    by_contra hn1
    let V := U.erase f
    have hVsum : (∑ g ∈ V, g.natDegree) + f.natDegree ≤ 4 := by
      simpa [V, sum_erase_add _ _ hf] using hUsum
    have hVpop : ∀ g ∈ V, (pop g).card ≤ e + 1 := by
      intro g hg
      have hgU := mem_of_mem_erase hg
      have hgp := (hfacBounds g hgU).1
      have hgle : g.natDegree ≤ ∑ t ∈ V, t.natDegree :=
        single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) hg
      rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with h1 | h2
      · exact ((hfacBounds g hgU).2.2.2.2 h1).2
      · exact ((hfacBounds g hgU).2.2.2.1 h2).trans (by omega)
    have hVcard : V.card ≤ ∑ g ∈ V, g.natDegree := by
      simpa using sum_le_sum (s := V) fun g hg => (show 1 ≤ g.natDegree from (hfacBounds g (mem_of_mem_erase hg)).1)
    have hVbound : ∑ g ∈ V, (pop g).card ≤ V.card * (e + 1) := by
      simpa using sum_le_sum (s := V) hVpop
    have hsplit : (∑ g ∈ V, (pop g).card) + (pop f).card = ∑ g ∈ U, (pop g).card :=
      sum_erase_add U (fun g => (pop g).card) hf
    have hfDegLe : f.natDegree ≤ 4 :=
      (single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) hf).trans hUsum
    rcases (show f.natDegree = 2 ∨ f.natDegree = 3 ∨ f.natDegree = 4 by omega) with h2 | h3 | h4
    · have h2b := (hfacBounds f hf).2.2.2.1 h2
      have hmul := Nat.mul_le_mul_right (e + 1) (show V.card ≤ 2 by omega)
      omega
    · have h3b := (hfacBounds f hf).2.2.1 h3
      have hmul := Nat.mul_le_mul_right (e + 1) (show V.card ≤ 1 by omega)
      rw [one_mul] at hmul
      dsimp [n] at h3b; omega
    · have h4b := (hfacBounds f hf).2.1 h4
      have hV0 : V.card = 0 := by omega
      rw [hV0, zero_mul] at hVbound
      omega
  -- All factors are linear; extract all rich heads (> 512 labels)
  let Ubig := U.filter fun f => 512 < (pop f).card
  let Usmall := U.filter fun f => ¬ (512 < (pop f).card)
  have hbigEx (f : Ubig) : ∃ L ∈ lineParameters fam, pop f.val ⊆ pointsOn fam L := by
    have hfU : f.val ∈ U := (mem_filter.mp f.property).1
    have hgt : 512 < (pop f.val).card := (mem_filter.mp f.property).2
    exact ((hfacBounds f.val hfU).2.2.2.2 (hallLin f.val hfU)).1 (by omega)
  choose line hline hsub using hbigEx
  let H : Finset (LineParameter F) := Finset.univ.image line
  have hHsub : H ⊆ lineParameters fam := by
    intro L hL; obtain ⟨f, _, rfl⟩ := mem_image.mp hL; exact hline f
  have hHcard : H.card ≤ 4 :=
    card_image_le.trans (by
      simpa using (card_le_card (filter_subset (fun f => 512 < (pop f).card) U)).trans hUcard)
  have hHrich : ∀ L ∈ H, 512 < (pointsOn fam L).card := by
    intro L hL; obtain ⟨f, _, rfl⟩ := mem_image.mp hL
    exact (mem_filter.mp f.property).2.trans_le (card_le_card (hsub f))
  have hSmallSum : ∑ f ∈ Usmall, (pop f).card ≤ 2048 := by
    have hs1 : ∑ f ∈ Usmall, (pop f).card ≤ Usmall.card * 512 := by
      simpa using sum_le_sum fun f hf => show (pop f).card ≤ 512 by
        have := (mem_filter.mp hf).2; omega
    have hs2 : Usmall.card ≤ 4 :=
      (card_le_card (filter_subset _ U)).trans hUcard
    omega
  have hCovH : fam.G \ H.biUnion (pointsOn fam) ⊆ Usmall.biUnion pop := by
    intro z hz
    obtain ⟨hzG, hzH⟩ := mem_sdiff.mp hz
    obtain ⟨f, hfU, hzf⟩ := mem_biUnion.mp (hUcov hzG)
    by_cases hgt : 512 < (pop f).card
    · exfalso; apply hzH
      have hfB : f ∈ Ubig := mem_filter.mpr ⟨hfU, hgt⟩
      exact mem_biUnion.mpr ⟨line ⟨f, hfB⟩, mem_image_of_mem _ (mem_univ _), hsub ⟨f, hfB⟩ hzf⟩
    · exact mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨hfU, hgt⟩, hzf⟩
  have hExc : (fam.G \ H.biUnion (pointsOn fam)).card ≤ 2048 :=
    (card_le_card hCovH).trans (card_biUnion_le.trans hSmallSum)
  have hGsplit : fam.G.card ≤ (H.biUnion (pointsOn fam)).card + 2048 := by
    have hsubG : fam.G ⊆ (fam.G \ H.biUnion (pointsOn fam)) ∪ H.biUnion (pointsOn fam) := by
      intro z hz; by_cases h : z ∈ H.biUnion (pointsOn fam)
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, h⟩)
    exact (card_le_card hsubG).trans ((card_union_le ..).trans (by omega))
  by_cases hH2 : H.card ≤ 2
  · have hHb : (H.biUnion (pointsOn fam)).card ≤ H.card * (e + 1) :=
      card_biUnion_le.trans ((sum_le_sum fun L hL => hocc L (hHsub hL)).trans_eq (by simp))
    have hm := Nat.mul_le_mul_right (e + 1) hH2
    omega
  have hH34 : H.card = 3 ∨ H.card = 4 := by omega
  let D (L : LineParameter F) := jointCore dom (u 0) (u 1) L.1 L.2
  have hcoreAll (L : LineParameter F) (hL : L ∈ H) :
      331 * n / 1000 ≤ (D L).card := by
    have hc := core_lower_of_rich (t := 16 * k - e) (e := e) fam hn ht.ge (by omega) (hHsub hL)
      (by decide : 0 < 512) (hHrich L hL)
    dsimp [n, D] at *; omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < H.card by omega)
  by_cases hcoll : ∀ c ∈ H, lineDeterminant a b c = 0
  · have hc := collinear_card fam H hHsub a b hab hcoll
    change (H.biUnion (pointsOn fam)).card ≤ (H.biUnion D).card + (Fintype.card I - (H.biUnion D).card) * H.card at hc
    have hp (i : LineParameter F) (hi : i ∈ H) (j : LineParameter F) (hj : j ∈ H) (hij : i ≠ j) :
        (D i ∩ D j).card ≤ d := by
      have h1 := lineParameter_degree_lt fam (hHsub hi)
      have h2 := lineParameter_degree_lt fam (hHsub hj)
      have hne' : i.1 ≠ j.1 ∨ i.2 ≠ j.2 := by
        by_contra! heq; exact hij (Prod.ext heq.1 heq.2)
      exact FSMBCoreAbsorptionLadder.jointCore_inter_jointCore_card_le dom (u 0) (u 1)
        (by omega : 1 ≤ k) h1.1 h1.2 h2.1 h2.2 hne'
    have hu_low := union_lower H D hcoreAll hp
    have hUn : (H.biUnion D).card ≤ n := (card_le_univ _).trans_eq hn
    rw [hn] at hc
    rcases hH34 with h3 | h4
    · rw [h3] at hc hu_low
      norm_num [Nat.choose] at hu_low
      dsimp [n, d] at *
      omega
    · rw [h4] at hc hu_low
      norm_num [Nat.choose] at hu_low
      dsimp [n, d] at *
      omega
  · push Not at hcoll
    obtain ⟨c, hc, hdet⟩ := hcoll
    have hdet' : threeLineDeterminant a b c ≠ 0 := by
      intro hz; apply hdet; unfold lineDeterminant; unfold threeLineDeterminant at hz; linear_combination hz
    have hcov3 := cover_of_three_noncollinear fam (by omega : 1 ≤ k) a b c
      (hHsub ha) (hHsub hb) (hHsub hc) hdet' (by
        have ha' := hcoreAll a ha
        have hb' := hcoreAll b hb
        have hc' := hcoreAll c hc
        rw [ht, hn]
        dsimp [D, n] at *
        omega)
    have h1 := (card_le_card hcov3).trans (card_union_le ..)
    have h2 := card_union_le (pointsOn fam a) (pointsOn fam b)
    have ha_occ := hocc a (hHsub ha)
    have hb_occ := hocc b (hHsub hb)
    have hc_occ := hocc c (hHsub hc)
    omega

/-- Uniform three-head upper bound on `epsMCA` for every `1 ≤ k' ≤ n / 16`, every
`5 * n / 8 ≤ e ≤ n - (n / 3 - 1)`, every injective domain, and every positive width. -/
theorem uniform_three_head_eps_upper {k k' e p : ℕ} (hk : 2 ^ 26 ≤ k)
    (hk'0 : 0 < k') (hk'le : k' ≤ k) [CharP F p] (hp : 2 * (16 * k) < p)
    (dom : I ↪ F) (hn : Fintype.card I = 16 * k)
    (hl : 10 * k ≤ e) (hu : e ≤ 16 * k - (16 * k / 3 - 1))
    (width : ℕ) [NeZero width] :
    epsMCA (F := F) ((ReedSolomon.code dom k' : Set (I → F)) ^⋈ (Fin width)) ((e : ℝ≥0) / (16 * k : ℕ)) ≤
      ((3 * (e + 1) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  rw [epsMCA_interleaved_eq]
  have ha := agreement_ceiling_general (e := e) hn (by omega : 0 < 16 * k)
  have hmono := DimensionRaiseMCA.eps_mono_dimension dom hk'0 hk'le ((e : ℝ≥0) / (16 * k : ℕ))
    (by rw [ha]; omega)
  refine hmono.trans (epsMCA_le_of_badCount_le _ _ (3 * (e + 1)) ?_)
  intro u
  let fam := canonicalBadScalarRichPointFamily dom ((e : ℝ≥0) / (16 * k : ℕ)) u (by omega : 1 ≤ k)
  exact uniform_three_head_badCount_le hk hp fam hn hl hu ha

end UniformUpper

/-! ## Part 2: Uniform Three-Head Lower Bound & Exact Threshold Classification -/

section UniformThreeHeadExact

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Uniform three-head lower bound `3 * (e + 1) / |F| ≤ epsMCA` for all `2 ≤ k' ≤ n / 16`,
`3 * (n - e) ≤ n + 2 * k'` (and `3 * (n - e - 1) ≤ n` if `k' = 2`), `e ≤ n - (⌊n / 3⌋ - 1) + 1`,
and `3 * n ^ 2 < |F|`. -/
theorem uniform_three_head_eps_lower {k k' e : ℕ} (hk : 2 ^ 26 ≤ k)
    (hk'2 : 2 ≤ k') (hk'le : k' ≤ k)
    (dom : I ↪ F) (hn : Fintype.card I = 16 * k)
    (hF : 3 * (16 * k) ^ 2 < Fintype.card F)
    (hl : 3 * (16 * k - e) ≤ 16 * k + 2 * k')
    (hl2 : k' = 2 → 3 * (16 * k - e - 1) ≤ 16 * k)
    (hu : e ≤ 16 * k - (16 * k / 3 - 1) + 1)
    (width : ℕ) [NeZero width] :
    ((3 * (e + 1) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤
      epsMCA (F := F) ((ReedSolomon.code dom k' : Set (I → F)) ^⋈ (Fin width)) ((e : ℝ≥0) / (16 * k : ℕ)) := by
  classical
  rw [epsMCA_interleaved_eq]
  let n := 16 * k
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  let eqv := Fintype.equivFinOfCardEq hn
  let x : Fin n ↪ F := eqv.symm.toEmbedding.trans dom
  rw [MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv.symm x dom (fun _ => rfl)]
  have hsize : (1 - (e : ℝ≥0) / (n : ℕ)) * (n : ℝ≥0) ≤ ((n - e : ℕ) : ℝ≥0) := by
    rw [tsub_mul, one_mul, div_mul_cancel₀ _ (by dsimp [n]; positivity), ← Nat.cast_tsub]
  have hfit : 3 * (n - e) ≤ n + 2 * k' := hl
  have hlt : k' < n - e := by dsimp [n] at *; omega
  have hle : n - e ≤ n := Nat.sub_le ..
  have hcnt : n - (n - e) = e := by dsimp [n] at *; omega
  have hmass :
      ((AveragedPencilProjection.retained (3 * (e + 1)) (Fintype.card F) : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) ≤
      epsMCA (F := F) (ReedSolomon.code x k' : Set (Fin n → F)) ((e : ℝ≥0) / (n : ℕ)) := by
    by_cases h3 : 3 ≤ k'
    · have h := ExceptionalHeadLocatorMass.grid_mass (m := 3) (k := k') (t := n - e) x _
        (by decide) h3 hlt hle (by omega) hsize
      rwa [hcnt] at h
    · have hk'eq : k' = 2 := by omega
      have h3t : 3 * (n - e - 1) ≤ n := hl2 hk'eq
      subst hk'eq
      have h := ManyHeadLocatorMass.mass_over_field (h := 0) (d := 2) (r := n - e - 1) (k := 2) x _
        (by omega) (by decide) (by omega)
        (by simpa only [show 0 + (n - e - 1) + 1 = n - e by omega] using hsize)
      simpa only [show n - (0 + (n - e - 1)) = e + 1 by omega] using h
  have hchoose : (3 * (e + 1)).choose 2 ≤ Fintype.card F := by
    rw [Nat.choose_two_right]
    have he2 : 3 * (e + 1) ≤ 2 * n + 12 := by dsimp [n] at *; omega
    have hmul : 3 * (e + 1) * (3 * (e + 1) - 1) ≤ (2 * n + 12) * (2 * n + 12) :=
      Nat.mul_le_mul he2 (by omega)
    have hsq : (2 * n + 12) * (2 * n + 12) ≤ 2 * (3 * n ^ 2) := by
      dsimp [n] at *; nlinarith
    have hdiv := Nat.div_le_div_right (c := 2) (hmul.trans hsq)
    dsimp only [n] at hdiv; omega
  have hretain : 3 * (e + 1) ≤ AveragedPencilProjection.retained (3 * (e + 1)) (Fintype.card F) := by
    unfold AveragedPencilProjection.retained
    rw [Nat.div_eq_of_lt (Nat.lt_succ_of_le hchoose), Nat.sub_zero]
    exact le_max_left ..
  exact (ENNReal.div_le_div_right (by exact_mod_cast hretain) _).trans hmass

/-- Exact two-row (and arbitrary positive-width interleaved) MCA numerator `3 * (e + 1)`
uniformly across every length `16 ∣ n, n ≥ 2^30`, every dimension `2 ≤ k' ≤ n / 16`,
every characteristic `p > 3 * n^2`, and every `e_min ≤ e ≤ e_max`. -/
theorem uniform_three_head_epsMCA_eq {n k' e p : ℕ}
    (h16 : 16 ∣ n) (hn0 : 2 ^ 30 ≤ n) (hk'2 : 2 ≤ k') (hk'le : k' ≤ n / 16)
    [CharP F p] (hp : 3 * n ^ 2 < p)
    (dom : I ↪ F) (hn : Fintype.card I = n)
    (hl : 2 * (n - k') / 3 + 1 ≤ e) (hu : e ≤ n - (n / 3 - 1))
    (width : ℕ) [NeZero width] :
    epsMCA (F := F) ((ReedSolomon.code dom k' : Set (I → F)) ^⋈ (Fin width)) ((e : ℝ≥0) / (n : ℕ)) =
      ((3 * (e + 1) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  obtain ⟨k, rfl⟩ := h16
  have hk : 2 ^ 26 ≤ k := by omega
  have hk'le' : k' ≤ k := by omega
  have hp2 : 2 * (16 * k) < p := by nlinarith
  have hF : 3 * (16 * k) ^ 2 < Fintype.card F := lt_of_lt_of_le hp char_le_card
  have he10 : 10 * k ≤ e := by omega
  exact le_antisymm
    (uniform_three_head_eps_upper hk (by omega) hk'le' hp2 dom hn he10 hu width)
    (uniform_three_head_eps_lower hk hk'2 hk'le' dom hn hF (by omega) (fun h2 => by omega) (by omega) width)

/-- General budget-threshold classification: for any tolerance `tol = B / |F|` with
`3 * e_min ≤ B ≤ 3 * (e_max + 1) + 2`, the exact operational real threshold is `⌊B / 3⌋ / n`. -/
theorem uniform_three_head_threshold {n k' B p : ℕ}
    (h16 : 16 ∣ n) (hn0 : 2 ^ 30 ≤ n) (hk'2 : 2 ≤ k') (hk'le : k' ≤ n / 16)
    [CharP F p] (hp : 3 * n ^ 2 < p)
    (dom : I ↪ F) (hn : Fintype.card I = n)
    (hBl : 3 * (2 * (n - k') / 3 + 1) ≤ B)
    (hBu : B ≤ 3 * (n - (n / 3 - 1) + 1) + 2)
    (width : ℕ) [NeZero width] :
    let tol : ℝ≥0∞ := (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
    let cut : ℝ≥0 := ((B / 3 : ℕ) : ℝ≥0) / (n : ℕ)
    mcaDeltaStar (F := F) ((ReedSolomon.code dom k' : Set (I → F)) ^⋈ (Fin width)) tol = cut ∧
      ∀ δ : ℝ≥0, epsMCA (F := F) ((ReedSolomon.code dom k' : Set (I → F)) ^⋈ (Fin width)) δ ≤ tol ↔
        δ < cut := by
  classical
  obtain ⟨k, rfl⟩ := h16
  have hk : 2 ^ 26 ≤ k := by omega
  have hk'le' : k' ≤ k := by omega
  have hp2 : 2 * (16 * k) < p := by nlinarith
  have hF : 3 * (16 * k) ^ 2 < Fintype.card F := lt_of_lt_of_le hp char_le_card
  let n := 16 * k
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  let e := B / 3
  let tol : ℝ≥0∞ := (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  let cut : ℝ≥0 := (e : ℝ≥0) / (n : ℕ)
  let prev : ℝ≥0 := ((e - 1 : ℕ) : ℝ≥0) / (n : ℕ)
  have hprev : epsMCA (F := F) (ReedSolomon.code dom k' : Set (I → F)) prev ≤ tol := by
    have hup := uniform_three_head_eps_upper hk (by omega : 0 < k') hk'le' hp2 dom hn (e := e - 1)
      (by dsimp [e]; omega) (by dsimp [e]; omega) 1
    rw [epsMCA_interleaved_eq] at hup
    exact hup.trans (ENNReal.div_le_div_right (by exact_mod_cast (show 3 * ((e - 1) + 1) ≤ B by dsimp [e]; omega)) _)
  have hbad : tol < epsMCA (F := F) (ReedSolomon.code dom k' : Set (I → F)) cut := by
    have hlo := uniform_three_head_eps_lower hk hk'2 hk'le' dom hn hF (e := e)
      (by dsimp [e]; omega) (fun h2 => by dsimp [e]; omega) (by dsimp [e]; omega) 1
    rw [epsMCA_interleaved_eq] at hlo
    have hlt : tol < ((3 * (e + 1) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      dsimp only [tol]
      exact ENNReal.div_lt_div_right (by positivity) (by simp)
        (by exact_mod_cast (show B < 3 * (e + 1) by dsimp [e]; omega))
    exact hlt.trans_le hlo
  let eqv := Fintype.equivFinOfCardEq hn
  let x : Fin n ↪ F := eqv.symm.toEmbedding.trans dom
  have hre := MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv.symm x dom (fun _ => rfl) k'
  have hpin : mcaDeltaStar (F := F) (ReedSolomon.code dom k' : Set (I → F)) tol = cut := by
    rw [MCAReindexThresholdEquiv.mcaDeltaStar_reindex_reedSolomon_eq eqv.symm x dom (fun _ => rfl)]
    exact MCAAdjacentFloorExactPin.mcaDeltaStar_eq_latticeRadius_of_predecessor_good_of_bad
      (a := e) (by dsimp [e]; omega) (by dsimp [e, n]; omega) _ _
      (by rw [← hre]; exact hprev) (by rw [← hre]; exact hbad)
  refine ⟨by rw [mcaDeltaStar_interleaved_eq]; exact hpin, ?_⟩
  intro δ
  rw [epsMCA_interleaved_eq]
  constructor
  · intro good
    by_contra! hδ
    exact hbad.not_ge ((epsMCA_mono _ hδ).trans good)
  · intro hδ
    by_contra! bad
    have hle := mcaDeltaStar_le_of_bad (ReedSolomon.code dom k' : Set (I → F)) tol bad
    rw [hpin] at hle
    exact hδ.not_ge hle

/-- 128-bit specialization (`B = |F| / 2^128`, `tol = 1 / 2^128`) of the uniform three-head threshold. -/
theorem uniform_three_head_threshold_128 {n k' p : ℕ}
    (h16 : 16 ∣ n) (hn0 : 2 ^ 30 ≤ n) (hk'2 : 2 ≤ k') (hk'le : k' ≤ n / 16)
    [CharP F p] (hp : 3 * n ^ 2 < p)
    (dom : I ↪ F) (hn : Fintype.card I = n)
    (hBl : 3 * (2 * (n - k') / 3 + 1) ≤ Fintype.card F / 2 ^ 128)
    (hBu : Fintype.card F / 2 ^ 128 ≤ 3 * (n - (n / 3 - 1) + 1) + 2)
    (width : ℕ) [NeZero width] :
    let B := Fintype.card F / 2 ^ 128
    let cut : ℝ≥0 := ((B / 3 : ℕ) : ℝ≥0) / (n : ℕ)
    mcaDeltaStar (F := F) ((ReedSolomon.code dom k' : Set (I → F)) ^⋈ (Fin width)) (1 / (2 : ℝ≥0∞) ^ 128) = cut ∧
      ∀ δ : ℝ≥0, epsMCA (F := F) ((ReedSolomon.code dom k' : Set (I → F)) ^⋈ (Fin width)) δ ≤
        1 / (2 : ℝ≥0∞) ^ 128 ↔ δ < cut := by
  classical
  obtain ⟨k, rfl⟩ := h16
  have hk : 2 ^ 26 ≤ k := by omega
  have hk'le' : k' ≤ k := by omega
  have hp2 : 2 * (16 * k) < p := by nlinarith
  have hF : 3 * (16 * k) ^ 2 < Fintype.card F := lt_of_lt_of_le hp char_le_card
  let n := 16 * k
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  let B := Fintype.card F / 2 ^ 128
  let e := B / 3
  let tol : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ 128
  let cut : ℝ≥0 := (e : ℝ≥0) / (n : ℕ)
  let prev : ℝ≥0 := ((e - 1 : ℕ) : ℝ≥0) / (n : ℕ)
  have hprev : epsMCA (F := F) (ReedSolomon.code dom k' : Set (I → F)) prev ≤ tol := by
    have hup := uniform_three_head_eps_upper hk (by omega : 0 < k') hk'le' hp2 dom hn (e := e - 1)
      (by dsimp [e, B]; omega) (by dsimp [e, B]; omega) 1
    rw [epsMCA_interleaved_eq] at hup
    have hrat := (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by decide : 0 < 2 ^ 128)).2
      (show 3 * ((e - 1) + 1) ≤ Fintype.card F / 2 ^ 128 by dsimp [e, B]; omega)
    exact hup.trans (by simpa only [tol, Nat.cast_pow, Nat.cast_ofNat] using hrat)
  have hbad : tol < epsMCA (F := F) (ReedSolomon.code dom k' : Set (I → F)) cut := by
    have hlo := uniform_three_head_eps_lower hk hk'2 hk'le' dom hn hF (e := e)
      (by dsimp [e, B]; omega) (fun h2 => by dsimp [e, B]; omega) (by dsimp [e, B]; omega) 1
    rw [epsMCA_interleaved_eq] at hlo
    by_contra! hgood
    have hle := (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by decide : 0 < 2 ^ 128)).mp
      (hlo.trans (by simpa only [tol, Nat.cast_pow, Nat.cast_ofNat] using hgood))
    dsimp [e, B] at hle; omega
  let eqv := Fintype.equivFinOfCardEq hn
  let x : Fin n ↪ F := eqv.symm.toEmbedding.trans dom
  have hre := MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv.symm x dom (fun _ => rfl) k'
  have hpin : mcaDeltaStar (F := F) (ReedSolomon.code dom k' : Set (I → F)) tol = cut := by
    rw [MCAReindexThresholdEquiv.mcaDeltaStar_reindex_reedSolomon_eq eqv.symm x dom (fun _ => rfl)]
    exact MCAAdjacentFloorExactPin.mcaDeltaStar_eq_latticeRadius_of_predecessor_good_of_bad
      (a := e) (by dsimp [e, B]; omega) (by dsimp [e, B, n]; omega) _ _
      (by rw [← hre]; exact hprev) (by rw [← hre]; exact hbad)
  refine ⟨by rw [mcaDeltaStar_interleaved_eq]; exact hpin, ?_⟩
  intro δ
  rw [epsMCA_interleaved_eq]
  constructor
  · intro good
    by_contra! hδ
    exact hbad.not_ge ((epsMCA_mono _ hδ).trans good)
  · intro hδ
    by_contra! bad
    have hle := mcaDeltaStar_le_of_bad (ReedSolomon.code dom k' : Set (I → F)) tol bad
    rw [hpin] at hle
    exact hδ.not_ge hle

end UniformThreeHeadExact

/-! ## Part 3: Uniform Five-Eighths Plateau at Rate `1/16` (`rate-sixteenth-three-head-plateau.md`) -/

section UniformPlateau

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Parametric predecessor cap at `e = 10 * k - 1` (`t = 6 * k + 1`): every received pair has
at most `20 * k + 1 + (10 * k - 1) / 3` bad scalars uniformly for all `k ≥ 2^26` and `p > 2 * (16 * k)`. -/
theorem uniform_plateau_predecessor_cap {k p : ℕ} (hk : 2 ^ 26 ≤ k)
    [CharP F p] (hp : 2 * (16 * k) < p)
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom k δ u)
    (hn : Fintype.card I = 16 * k)
    (ht : ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ = 6 * k + 1) :
    fam.G.card ≤ 20 * k + 1 + (10 * k - 1) / 3 := by
  classical
  let K := AlgebraicClosure F
  let φ : F →+* K := algebraMap F K
  let _ : CharP K p := charP_of_injective_ringHom φ.injective p
  let dom' : I ↪ K := dom.trans ⟨φ, φ.injective⟩
  let u₀ (i : I) := φ (u 0 i)
  let u₁ (i : I) := φ (u 1 i)
  let n := 16 * k
  let d := k - 1
  let e := 10 * k - 1
  let t := 6 * k + 1
  let t₀ := n / 3 - 1
  have ht0 : t₀ ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ := by rw [ht]; dsimp [t₀, n]; omega
  have hfit (z : F) (hz : z ∈ fam.G) :
      ((fam.q z).map φ).natDegree ≤ d ∧
      ∃ S : Finset I, t ≤ S.card ∧ ∀ i ∈ S, ((fam.q z).map φ).eval (dom' i) = u₀ i + φ z * u₁ i := by
    refine ⟨natDegree_map_le.trans (by have := fam.degree_lt z hz; dsimp [d]; omega),
      fullAgreement dom (u 0) (u 1) z (fam.q z), ht.ge.trans (fam.threshold_le z hz), ?_⟩
    intro i hi
    change ((fam.q z).map φ).eval (φ (dom i)) = _
    rw [eval_map_apply]
    simpa only [u₀, u₁, map_add, map_mul] using congrArg φ (mem_filter.mp hi).2
  -- Degree-10 primitive cubic interpolant at t = 6k + 1
  obtain ⟨c₁₀, hc₁₀, hline₁₀, _⟩ := exists_curve (s := 10) (v := 3) (d := d) (t := t) dom' u₀ u₁
    (by dsimp [t]; omega) (by
      rw [hn, card_monomials_sum]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      dsimp only [d, t] at *
      omega)
  let C₀ := surface c₁₀
  have hC₀ : C₀ ≠ 0 := surface_ne_zero hc₁₀
  have hC₀tri : ∀ j i a, ((C₀.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ 10 :=
    fun j i a h => (surface_support c₁₀ h).2.1
  have hC₀deg : C₀.natDegree ≤ 3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj; ext i a; simp only [coeff_zero]; by_contra h
    exact hj.not_ge (surface_support c₁₀ h).1
  let P := C₀.primPart
  have hP : P ≠ 0 := primPart_ne_zero _
  have hPdiv : P ∣ C₀ := primPart_dvd _
  have hPdeg : P.natDegree ≤ 3 := (natDegree_primPart C₀).le.trans hC₀deg
  have hPcov (z : F) (hz : z ∈ fam.G) : P.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0 := by
    obtain ⟨hdeg, S, hS, ha⟩ := hfit z hz
    exact PrimitiveReceivedInterpolation.raw_primitive_section dom' u₀ u₁ hc₁₀
      (by dsimp [t]; omega) hline₁₀ (φ z) _ hdeg S hS ha
  obtain ⟨T, hT, hTsum, hTcard, hcover⟩ :=
    SecondPrimePrimitiveSurface.factor_cover P hP (isPrimitive_primPart _)
  let U := T.toFinset
  let pop (f : K[X][X][X]) := fam.G.filter fun z => f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0
  have hUsum : ∑ f ∈ U, f.natDegree ≤ 3 := (factor_sum_le T _).trans (hTsum.le.trans hPdeg)
  have hUcard : U.card ≤ 3 := T.toFinset_card_le.trans (hTcard.trans hPdeg)
  have hUcov : fam.G ⊆ U.biUnion pop := by
    intro z hz
    obtain ⟨f, hf, hroot⟩ := hcover _ _ (hPcov z hz)
    exact mem_biUnion.mpr ⟨f, Multiset.mem_toFinset.mpr hf, mem_filter.mpr ⟨hz, hroot⟩⟩
  -- Companion degree-34 quartic interpolant at t₀ = n / 3 - 1
  obtain ⟨c₃₄, hc₃₄, _, hQroot⟩ := exists_curve (s := 34) (v := 4) (d := d) (t := t₀) dom' u₀ u₁
    (by dsimp [t₀, n]; omega) (by
      rw [hn, card_monomials_sum]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      dsimp only [n, d, t₀] at *
      omega)
  let Q := surface c₃₄
  have hQ : Q ≠ 0 := surface_ne_zero hc₃₄
  have hQtri : ∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ 34 :=
    fun j i a h => (surface_support c₃₄ h).2.1
  have hQshape : ∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ 34 ∧ a < t₀ :=
    fun j i a h => ⟨(surface_support c₃₄ h).2.1, by have := (surface_support c₃₄ h).2.2; omega⟩
  have hQdeg : Q.natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj; ext i a; simp only [coeff_zero]; by_contra h
    exact hj.not_ge (surface_support c₃₄ h).1
  have hQtot := factor_triangle hQ dvd_rfl hQtri
  have hQvan (z : F) (hz : z ∈ fam.G) : Q.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0 := by
    obtain ⟨hdeg, S, hS, ha⟩ := hfit z hz
    rw [surface_eval]
    exact hQroot (φ z) _ hdeg S (by dsimp [t, t₀, n] at *; omega) ha
  have hocc (L : LineParameter F) (hL : L ∈ lineParameters fam) : (pointsOn fam L).card ≤ e + 1 :=
    line_occupancy_le_general fam hn ht.ge (by dsimp [t, e]; omega) hL
  have hdivQ (f : K[X][X][X]) (hf : f ∈ U) (hbig : 142 < (pop f).card) : f ∣ Q := by
    obtain ⟨hi, hpos, hfP⟩ := hT f (Multiset.mem_toFinset.mp hf)
    have hft := factor_triangle hC₀ (hfP.trans hPdiv) hC₀tri
    have hdegf := (natDegree_le_of_dvd hfP hP).trans hPdeg
    apply divides_of_many_sections φ f Q hi hpos hft hQtot (pop f) (fun z => (fam.q z).map φ)
      (fun z hz => ⟨(mem_filter.mp hz).2, hQvan z ((filter_subset _ _) hz)⟩)
    have hh := Nat.add_le_add (Nat.mul_le_mul_right 34 hdegf) (Nat.mul_le_mul_right 10 hQdeg)
    omega
  by_contra! hbig
  -- Every factor f ∈ U must be value-linear
  have hallLin : ∀ f ∈ U, f.natDegree = 1 := by
    intro f hf
    obtain ⟨hi, hpos, hfP⟩ := hT f (Multiset.mem_toFinset.mp hf)
    by_contra hn1
    let V := U.erase f
    have hVsum : (∑ g ∈ V, g.natDegree) + f.natDegree ≤ 3 := by
      simpa [V, sum_erase_add _ _ hf] using hUsum
    have hVcard : V.card ≤ ∑ g ∈ V, g.natDegree := by
      simpa using sum_le_sum (s := V) fun g hg =>
        (show 1 ≤ g.natDegree from (hT g (Multiset.mem_toFinset.mp (mem_of_mem_erase hg))).2.1)
    have hVpop : ∀ g ∈ V, (pop g).card ≤ e + 1 := by
      intro g hg
      have hgU := mem_of_mem_erase hg
      obtain ⟨hgi, hgp, hgP⟩ := hT g (Multiset.mem_toFinset.mp hgU)
      have hgle : g.natDegree ≤ ∑ s ∈ V, s.natDegree :=
        single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) hg
      have hg1 : g.natDegree = 1 := by omega
      have hgt := factor_triangle hC₀ (hgP.trans hPdiv) hC₀tri
      have hhead (j : ℕ) : (g.coeff j).natDegree ≤ 10 - j := by
        by_cases hz : g.coeff j = 0
        · simp [hz]
        · have := hgt j hz; omega
      by_cases h49 : 49 ≤ (pop g).card
      · obtain ⟨L, hL, hsub⟩ := uniform_plateau_linear_extraction hk fam φ hn ht.ge g hgi hg1
          (hhead 0) (hhead 1) (pop g) (filter_subset ..) h49 (fun z hz => (mem_filter.mp hz).2)
        exact (card_le_card hsub).trans (hocc L hL)
      · dsimp [e]; omega
    have hVbound : ∑ g ∈ V, (pop g).card ≤ V.card * (e + 1) := by
      simpa using sum_le_sum (s := V) hVpop
    have hmass : fam.G.card ≤ (∑ g ∈ V, (pop g).card) + (pop f).card := by
      rw [sum_erase_add U (fun g => (pop g).card) hf]
      exact (card_le_card hUcov).trans card_biUnion_le
    have hfDegLe : f.natDegree ≤ 3 := (natDegree_le_of_dvd hfP hP).trans hPdeg
    rcases (show f.natDegree = 2 ∨ f.natDegree = 3 by omega) with h2 | h3
    · have hf2 : (pop f).card ≤ 263 := by
        by_cases h142 : 142 < (pop f).card
        · exact uniform_quadratic_cap hk fam φ (p := p) (by dsimp [n] at *; omega)
            Q f hQ (hdivQ f hf h142) hi h2 hQshape hn ht0
            (pop f) (filter_subset ..) (fun z hz => (mem_filter.mp hz).2)
        · omega
      have hm := Nat.mul_le_mul_right (e + 1) (show V.card ≤ 1 by omega)
      rw [one_mul] at hm
      dsimp [e] at *; omega
    · have hf3 : (pop f).card < 5 * n / 4 - 34 := by
        by_cases h142 : 142 < (pop f).card
        · exact uniform_cubic_label_cap hk φ (p := p) hp dom δ u hn ht0 fam Q f hQ hi
            (hdivQ f hf h142) h3 hQtri
            (pop f) (filter_subset ..) (fun z hz => (mem_filter.mp hz).2)
        · dsimp [n]; omega
      have hV0 : V.card = 0 := by omega
      rw [hV0, zero_mul] at hVbound
      dsimp [n] at *; omega
  -- All factors are linear and U.card ≤ 3, so every factor carries > 512 labels -> 3 distinct heads!
  have hlinOcc (f : K[X][X][X]) (hf : f ∈ U) : (pop f).card ≤ e + 1 := by
    obtain ⟨hi, _, hfP⟩ := hT f (Multiset.mem_toFinset.mp hf)
    have h1 := hallLin f hf
    have hft := factor_triangle hC₀ (hfP.trans hPdiv) hC₀tri
    have hhead (j : ℕ) : (f.coeff j).natDegree ≤ 10 - j := by
      by_cases hz : f.coeff j = 0
      · simp [hz]
      · have := hft j hz; omega
    by_cases h49 : 49 ≤ (pop f).card
    · obtain ⟨L, hL, hsub⟩ := uniform_plateau_linear_extraction hk fam φ hn ht.ge f hi h1
        (hhead 0) (hhead 1) (pop f) (filter_subset ..) h49 (fun z hz => (mem_filter.mp hz).2)
      exact (card_le_card hsub).trans (hocc L hL)
    · dsimp [e]; omega
  have hAllRich (f : K[X][X][X]) (hf : f ∈ U) : 512 < (pop f).card := by
    by_contra! hsm
    have hrest := sum_le_sum (s := U.erase f) fun g hg => hlinOcc g (mem_of_mem_erase hg)
    simp only [sum_const, smul_eq_mul, card_erase_of_mem hf] at hrest
    have hm : fam.G.card ≤ (∑ g ∈ U.erase f, (pop g).card) + (pop f).card := by
      rw [sum_erase_add U (fun g => (pop g).card) hf]
      exact (card_le_card hUcov).trans card_biUnion_le
    have hr := Nat.mul_le_mul_right (e + 1) (show U.card - 1 ≤ 2 by omega)
    dsimp [e] at *; omega
  have hExLine (f : U) : ∃ L ∈ lineParameters fam, pop f.val ⊆ pointsOn fam L := by
    obtain ⟨hi, _, hfP⟩ := hT f.val (Multiset.mem_toFinset.mp f.property)
    have hft := factor_triangle hC₀ (hfP.trans hPdiv) hC₀tri
    have hhead (j : ℕ) : (f.val.coeff j).natDegree ≤ 10 - j := by
      by_cases hz : f.val.coeff j = 0
      · simp [hz]
      · have := hft j hz; omega
    exact uniform_plateau_linear_extraction hk fam φ hn ht.ge f.val hi (hallLin f.val f.property)
      (hhead 0) (hhead 1) (pop f.val) (filter_subset ..)
      (by have := hAllRich f.val f.property; omega) (fun z hz => (mem_filter.mp hz).2)
  choose line hline hsub using hExLine
  let H : Finset (LineParameter F) := Finset.univ.image line
  have hHsub : H ⊆ lineParameters fam := by
    intro L hL; obtain ⟨f, _, rfl⟩ := mem_image.mp hL; exact hline f
  have hHcov : fam.G ⊆ H.biUnion (pointsOn fam) := by
    intro z hz
    obtain ⟨f, hf, hzf⟩ := mem_biUnion.mp (hUcov hz)
    exact mem_biUnion.mpr ⟨line ⟨f, hf⟩, mem_image_of_mem _ (mem_univ _), hsub ⟨f, hf⟩ hzf⟩
  have hHle3 : H.card ≤ 3 :=
    card_image_le.trans (by simpa using hUcard)
  have hH3 : H.card = 3 := by
    by_contra! hn3
    have hb : (H.biUnion (pointsOn fam)).card ≤ H.card * (e + 1) :=
      card_biUnion_le.trans ((sum_le_sum fun L hL => hocc L (hHsub hL)).trans_eq (by simp))
    have hm := Nat.mul_le_mul_right (e + 1) (show H.card ≤ 2 by omega)
    have hgc := card_le_card hHcov
    dsimp [e] at *; omega
  have hHrich : ∀ L ∈ H, 512 < (pointsOn fam L).card := by
    intro L hL; obtain ⟨f, _, rfl⟩ := mem_image.mp hL
    exact (hAllRich f.val f.property).trans_le (card_le_card (hsub f))
  -- Core analysis for the 3 distinct large heads covering fam.G
  let D (L : LineParameter F) := jointCore dom (u 0) (u 1) L.1 L.2
  have hcoreAll (L : LineParameter F) (hL : L ∈ H) : t - e / 512 ≤ (D L).card :=
    core_lower_of_rich fam hn ht.ge (by dsimp [t, e]; omega) (hHsub hL) (by decide : 0 < 512) (hHrich L hL)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < H.card by omega)
  by_cases hcoll : ∀ c ∈ H, lineDeterminant a b c = 0
  · have hc := collinear_card fam H hHsub a b hab hcoll
    change (H.biUnion (pointsOn fam)).card ≤ (H.biUnion D).card + (Fintype.card I - (H.biUnion D).card) * H.card at hc
    have hp' (i : LineParameter F) (hi : i ∈ H) (j : LineParameter F) (hj : j ∈ H) (hij : i ≠ j) :
        (D i ∩ D j).card ≤ d := by
      have h1 := lineParameter_degree_lt fam (hHsub hi)
      have h2 := lineParameter_degree_lt fam (hHsub hj)
      have hne' : i.1 ≠ j.1 ∨ i.2 ≠ j.2 := by
        by_contra! heq; exact hij (Prod.ext heq.1 heq.2)
      exact FSMBCoreAbsorptionLadder.jointCore_inter_jointCore_card_le dom (u 0) (u 1)
        (by omega : 1 ≤ k) h1.1 h1.2 h2.1 h2.2 hne'
    have hu_low := union_lower H D hcoreAll hp'
    have hUn : (H.biUnion D).card ≤ n := (card_le_univ _).trans_eq hn
    have hgc := card_le_card hHcov
    rw [hn, hH3] at hc
    rw [hH3] at hu_low
    norm_num [Nat.choose] at hu_low
    dsimp [n, d, t, e] at *
    omega
  · push Not at hcoll
    obtain ⟨c, hc, hdet⟩ := hcoll
    have hdet' : threeLineDeterminant a b c ≠ 0 := by
      intro hz; apply hdet; unfold lineDeterminant; unfold threeLineDeterminant at hz; linear_combination hz
    have hda := lineParameter_degree_lt fam (hHsub ha)
    have hdb := lineParameter_degree_lt fam (hHsub hb)
    have hdc := lineParameter_degree_lt fam (hHsub hc)
    have hdeg := natDegree_threeLineDeterminant_le_two_mul_sub_two hda.1 hda.2 hdb.1 hdb.2 hdc.1 hdc.2
    have hsum := core_sum_le_union_add_degree dom (u 0) (u 1) a b c hdet'
    simp only [coreSet_eq_jointCore] at hsum
    change (D a).card + (D b).card + (D c).card ≤ (D a ∪ D b ∪ D c).card + _ at hsum
    have hUn : (D a ∪ D b ∪ D c).card ≤ 16 * k := hn ▸ card_le_univ _
    have hcoreSum : (D a).card + (D b).card + (D c).card ≤ 18 * k - 2 := by omega
    have hcov3 := cover_of_three_noncollinear fam (by omega : 1 ≤ k) a b c
      (hHsub ha) (hHsub hb) (hHsub hc) hdet' (by
        have ha' := hcoreAll a ha; have hb' := hcoreAll b hb; have hc' := hcoreAll c hc
        rw [ht, hn]; dsimp [D, t, e] at *; omega)
    have hfresh (L : LineParameter F) (hL : L ∈ H) (j : ℕ) (hj : (D L).card + j ≤ t) :
        ((pointsOn fam L).card - 1) * j ≤ e := by
      have hpack := pointsOn_card_mul_max_add_core_le fam (hHsub hL)
      rw [ht, hn] at hpack
      exact PlateauThreeHeadPredecessor.fresh (by dsimp [t, e]; omega) hj hpack
    have hfa := hfresh a ha
    have hfb := hfresh b hb
    have hfc := hfresh c hc
    have hdiv3 (L : LineParameter F) (hL : L ∈ H) (h3 : (D L).card + 3 ≤ t) :
        (pointsOn fam L).card - 1 ≤ e / 3 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2 (hfresh L hL 3 h3)
    have h1 := (card_le_card hcov3).trans (card_union_le ..)
    have h2 := card_union_le (pointsOn fam a) (pointsOn fam b)
    have ha_occ := hocc a (hHsub ha)
    have hb_occ := hocc b (hHsub hb)
    have hc_occ := hocc c (hHsub hc)
    have ha2 := hfa 2; have hb2 := hfb 2; have hc2 := hfc 2
    have ha3 := hdiv3 a ha; have hb3 := hdiv3 b hb; have hc3 := hdiv3 c hc
    dsimp [t, e] at *
    omega

/-- Uniform five-eighths plateau at rate `1/16` (`n = 16 * k ≥ 2^30`, `p > 3 * n^2`) for
every integer budget `20 * k + 1 + ⌊(10 * k - 1) / 3⌋ ≤ B ≤ 30 * k + 2` with `tol = B / |F|`. -/
theorem uniform_five_eighths_plateau {k B p : ℕ} (hk : 2 ^ 26 ≤ k)
    [CharP F p] (hp : 3 * (16 * k) ^ 2 < p)
    (dom : I ↪ F) (hn : Fintype.card I = 16 * k)
    (hBl : 20 * k + 1 + (10 * k - 1) / 3 ≤ B) (hBu : B ≤ 30 * k + 2)
    (width : ℕ) [NeZero width] :
    let tol : ℝ≥0∞ := (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
    mcaDeltaStar (F := F) ((ReedSolomon.code dom k : Set (I → F)) ^⋈ (Fin width)) tol = 5 / 8 ∧
      ∀ δ : ℝ≥0, epsMCA (F := F) ((ReedSolomon.code dom k : Set (I → F)) ^⋈ (Fin width)) δ ≤ tol ↔
        δ < 5 / 8 := by
  classical
  have hp2 : 2 * (16 * k) < p := by nlinarith
  have hF : 3 * (16 * k) ^ 2 < Fintype.card F := lt_of_lt_of_le hp char_le_card
  let n := 16 * k
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  let tol : ℝ≥0∞ := (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  have h58 : ((10 * k : ℕ) : ℝ≥0) / (n : ℕ) = 5 / 8 := by
    dsimp [n]
    have hk0 : (k : ℝ≥0) ≠ 0 := by positivity
    push_cast
    rw [show (10 : ℝ≥0) * k = (5 : ℝ≥0) * (2 * k) by ring,
      show (16 : ℝ≥0) * k = (8 : ℝ≥0) * (2 * k) by ring,
      mul_div_mul_right _ _ (by positivity)]
  have hprev : epsMCA (F := F) (ReedSolomon.code dom k : Set (I → F))
      (((10 * k - 1 : ℕ) : ℝ≥0) / (n : ℕ)) ≤ tol := by
    have ha := agreement_ceiling_general (e := 10 * k - 1) hn (by omega : 0 < 16 * k)
    have ha' : ⌈(1 - ((10 * k - 1 : ℕ) : ℝ≥0) / (n : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ = 6 * k + 1 := by
      rw [ha]; omega
    have hcnt := epsMCA_le_of_badCount_le (ReedSolomon.code dom k : Set (I → F))
      (((10 * k - 1 : ℕ) : ℝ≥0) / (n : ℕ)) (20 * k + 1 + (10 * k - 1) / 3)
      (fun u => uniform_plateau_predecessor_cap hk hp2
        (canonicalBadScalarRichPointFamily dom (((10 * k - 1 : ℕ) : ℝ≥0) / (n : ℕ)) u (by omega))
        hn ha')
    exact hcnt.trans (ENNReal.div_le_div_right (by exact_mod_cast hBl) _)
  have hbad : tol < epsMCA (F := F) (ReedSolomon.code dom k : Set (I → F)) (5 / 8) := by
    rw [← h58]
    have hlo := uniform_three_head_eps_lower hk (by omega : 2 ≤ k) le_rfl dom hn hF (e := 10 * k)
      (by omega) (fun h2 => by omega) (by omega) 1
    rw [epsMCA_interleaved_eq] at hlo
    have hlt : tol < ((3 * (10 * k + 1) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      dsimp only [tol]
      exact ENNReal.div_lt_div_right (by positivity) (by simp)
        (by exact_mod_cast (show B < 3 * (10 * k + 1) by omega))
    exact hlt.trans_le hlo
  let eqv := Fintype.equivFinOfCardEq hn
  let x : Fin n ↪ F := eqv.symm.toEmbedding.trans dom
  have hre := MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv.symm x dom (fun _ => rfl) k
  have hpin : mcaDeltaStar (F := F) (ReedSolomon.code dom k : Set (I → F)) tol = 5 / 8 := by
    rw [MCAReindexThresholdEquiv.mcaDeltaStar_reindex_reedSolomon_eq eqv.symm x dom (fun _ => rfl), ← h58]
    exact MCAAdjacentFloorExactPin.mcaDeltaStar_eq_latticeRadius_of_predecessor_good_of_bad
      (a := 10 * k) (by omega) (by omega : 10 * k ≤ 16 * k) _ _
      (by rw [← hre]; exact hprev)
      (by rw [← hre]; change tol < epsMCA _ (((10 * k : ℕ) : ℝ≥0) / (n : ℕ)); rw [h58]; exact hbad)
  refine ⟨by rw [mcaDeltaStar_interleaved_eq]; exact hpin, ?_⟩
  intro δ
  rw [epsMCA_interleaved_eq]
  constructor
  · intro good
    by_contra! hδ
    exact hbad.not_ge ((epsMCA_mono _ hδ).trans good)
  · intro hδ
    by_contra! bad
    have hle := mcaDeltaStar_le_of_bad (ReedSolomon.code dom k : Set (I → F)) tol bad
    rw [hpin] at hle
    exact hδ.not_ge hle

/-- 128-bit specialization (`B = |F| / 2^128`, `tol = 1 / 2^128`) of the uniform five-eighths plateau. -/
theorem uniform_five_eighths_plateau_128 {k p : ℕ} (hk : 2 ^ 26 ≤ k)
    [CharP F p] (hp : 3 * (16 * k) ^ 2 < p)
    (dom : I ↪ F) (hn : Fintype.card I = 16 * k)
    (hBl : 20 * k + 1 + (10 * k - 1) / 3 ≤ Fintype.card F / 2 ^ 128)
    (hBu : Fintype.card F / 2 ^ 128 ≤ 30 * k + 2)
    (width : ℕ) [NeZero width] :
    mcaDeltaStar (F := F) ((ReedSolomon.code dom k : Set (I → F)) ^⋈ (Fin width)) (1 / (2 : ℝ≥0∞) ^ 128) = 5 / 8 ∧
      ∀ δ : ℝ≥0, epsMCA (F := F) ((ReedSolomon.code dom k : Set (I → F)) ^⋈ (Fin width)) δ ≤
        1 / (2 : ℝ≥0∞) ^ 128 ↔ δ < 5 / 8 := by
  classical
  have hp2 : 2 * (16 * k) < p := by nlinarith
  have hF : 3 * (16 * k) ^ 2 < Fintype.card F := lt_of_lt_of_le hp char_le_card
  let n := 16 * k
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  let tol : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ 128
  have h58 : ((10 * k : ℕ) : ℝ≥0) / (n : ℕ) = 5 / 8 := by
    dsimp [n]
    push_cast
    rw [show (10 : ℝ≥0) * k = (5 : ℝ≥0) * (2 * k) by ring,
      show (16 : ℝ≥0) * k = (8 : ℝ≥0) * (2 * k) by ring,
      mul_div_mul_right _ _ (by positivity)]
  have hprev : epsMCA (F := F) (ReedSolomon.code dom k : Set (I → F))
      (((10 * k - 1 : ℕ) : ℝ≥0) / (n : ℕ)) ≤ tol := by
    have ha := agreement_ceiling_general (e := 10 * k - 1) hn (by omega : 0 < 16 * k)
    have ha' : ⌈(1 - ((10 * k - 1 : ℕ) : ℝ≥0) / (n : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ = 6 * k + 1 := by
      rw [ha]; omega
    have hcnt := epsMCA_le_of_badCount_le (ReedSolomon.code dom k : Set (I → F))
      (((10 * k - 1 : ℕ) : ℝ≥0) / (n : ℕ)) (20 * k + 1 + (10 * k - 1) / 3)
      (fun u => uniform_plateau_predecessor_cap hk hp2
        (canonicalBadScalarRichPointFamily dom (((10 * k - 1 : ℕ) : ℝ≥0) / (n : ℕ)) u (by omega))
        hn ha')
    have hrat := (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by decide : 0 < 2 ^ 128)).2 hBl
    exact hcnt.trans (by simpa only [tol, Nat.cast_pow, Nat.cast_ofNat] using hrat)
  have hbad : tol < epsMCA (F := F) (ReedSolomon.code dom k : Set (I → F)) (5 / 8) := by
    rw [← h58]
    have hlo := uniform_three_head_eps_lower hk (by omega : 2 ≤ k) le_rfl dom hn hF (e := 10 * k)
      (by omega) (fun h2 => by omega) (by omega) 1
    rw [epsMCA_interleaved_eq] at hlo
    by_contra! hgood
    have hle := (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by decide : 0 < 2 ^ 128)).mp
      (hlo.trans (by simpa only [tol, Nat.cast_pow, Nat.cast_ofNat] using hgood))
    omega
  let eqv := Fintype.equivFinOfCardEq hn
  let x : Fin n ↪ F := eqv.symm.toEmbedding.trans dom
  have hre := MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv.symm x dom (fun _ => rfl) k
  have hpin : mcaDeltaStar (F := F) (ReedSolomon.code dom k : Set (I → F)) tol = 5 / 8 := by
    rw [MCAReindexThresholdEquiv.mcaDeltaStar_reindex_reedSolomon_eq eqv.symm x dom (fun _ => rfl), ← h58]
    exact MCAAdjacentFloorExactPin.mcaDeltaStar_eq_latticeRadius_of_predecessor_good_of_bad
      (a := 10 * k) (by omega) (by omega : 10 * k ≤ 16 * k) _ _
      (by rw [← hre]; exact hprev)
      (by rw [← hre]; change tol < epsMCA _ (((10 * k : ℕ) : ℝ≥0) / (n : ℕ)); rw [h58]; exact hbad)
  refine ⟨by rw [mcaDeltaStar_interleaved_eq]; exact hpin, ?_⟩
  intro δ
  rw [epsMCA_interleaved_eq]
  constructor
  · intro good
    by_contra! hδ
    exact hbad.not_ge ((epsMCA_mono _ hδ).trans good)
  · intro hδ
    by_contra! bad
    have hle := mcaDeltaStar_le_of_bad (ReedSolomon.code dom k : Set (I → F)) tol bad
    rw [hpin] at hle
    exact hδ.not_ge hle

end UniformPlateau

#print axioms uniform_three_head_badCount_le
#print axioms uniform_three_head_eps_upper
#print axioms uniform_three_head_eps_lower
#print axioms uniform_three_head_epsMCA_eq
#print axioms uniform_three_head_threshold
#print axioms uniform_three_head_threshold_128
#print axioms uniform_plateau_predecessor_cap
#print axioms uniform_five_eighths_plateau
#print axioms uniform_five_eighths_plateau_128

end ArkLib.ProximityGap.Frontier.UniformThreeHeadThreshold
