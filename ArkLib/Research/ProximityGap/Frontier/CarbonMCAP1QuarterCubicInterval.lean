/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.UnrestrictedSectionPopulation
import ArkLib.Research.ProximityGap.Frontier.HalfRateJetCapacity
import ArkLib.Research.ProximityGap.Frontier.ScalarRegularJetSurface
import ArkLib.Research.ProximityGap.Frontier.SecondPrimePrimitiveSurface
import ArkLib.Research.ProximityGap.Frontier.TerminalLinearComponent
import ArkLib.Research.ProximityGap.Frontier.QuarterSuccessorOneHole
import ArkLib.Research.ProximityGap.Frontier.QuarterSuccessorSplitCriterion
import ArkLib.Research.ProximityGap.Frontier.QuarterCollinearInterval
import ArkLib.Research.ProximityGap.Frontier.QuarterRateTwoRichFloor
import ArkLib.Research.ProximityGap.Frontier.ApolarHalfBreakpoint

/-! # Kernel-checked cubic-jet reduction across 12,423,466 quarter-rate steps

`QuarterSuccessorSplitCriterion` characterizes quarter-rate MCA failure at the single successor
count `447,392,428` (`j = 0`). Further steps in `QuarterCollinearInterval` recorded numerical
cutoffs for the written weighted variance bound (`quartic_variance`), leaving the interval
`[447,392,428, 480,946,858]` outside the Lean kernel.

This module replaces the written variance step across the first `12,423,466` error counts
`e = 447,392,428 + j` (`0 ≤ j ≤ 12,423,465`, i.e. `447,392,428 ≤ e ≤ 459,815,893`) using a
single scalar-regular double-jet cubic surface (`s = 58`, `v = 3`, `r = 2`) at the worst-case
agreement `t₀ = 613,925,931`, combined with `UnrestrictedSectionPopulation` along the
denominator-free tangent chord through site orders `r ∈ {1, 2}` at `μ = 253`.

Main results:
* `three_collinear_cover_interval`: for `p > 468` and `447,392,428 ≤ e ≤ 459,815,893`, any
  received stack with more than `2^30` bad scalars is covered with zero exceptions by three
  distinct collinear affine heads, each of core size at least `t - 1` and with nonconstant
  primitive direction.
* `three_head_root_score_bound`: gcd reduction of the primitive factor pair yields coprime
  nonzero `P', Q'` satisfying the exact three-head root-score master inequality.
* `translated_splitPencil_iff`: across all `0 ≤ j ≤ 12,423,465`, exceeding `(2^30 + 6j) / |F|`
  is equivalent to `splitPencil dom`, and when `splitPencil dom` holds the worst-case MCA mass is
  `(2^30 + 2 + 6j) / |F|`.
* `over_budget_iff_hasRootScore` and `firstPrime_mcaDeltaStar_ge_iff`: exceeding `2^30 / |F|` is
  equivalent to `HasQuarterRootScore dom (805,306,361 - 6j)`; on the first designated prime
  `P = 2^30 * (2^128 + 192) + 1`, operational safety at `(447,392,429 + j) / 2^30` is equivalent
  to `¬ HasQuarterRootScore canonicalDomain (805,306,361 - 6j)`. These equivalences do not decide
  `HasQuarterRootScore` and do not move the first-prime quarter-rate bracket.
-/

set_option autoImplicit false

noncomputable section

namespace ArkLib.ProximityGap.Frontier.CarbonMCAP1QuarterCubicInterval

open Polynomial Finset Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open SecondPrimeQuarticInterpolation SecondPrimeCoordinateWeight
open HalfSuccessorJetInterpolation HalfRateUnrestrictedJetBudget
open IntrinsicCubicPopulation (originalOrder)
open HalfPredecessorBadEventRichPointBridge HalfPredecessorSecantLines
open HalfPredecessorLineCoreGeometry HalfPredecessorRateQuarterDeterminantCollapse
open HalfPredecessorRateQuarterDeterminantMultiplicity HalfPredecessorRateQuarterPrimitiveDirection
open HalfPredecessorRateQuarterPrimitiveFactorRecursion
open HalfPredecessorRateQuarterCollapsedClusterInjection
open HalfPredecessorRateEighthFullWiring
open QuarterRateSaturatedCores QuarterSuccessorSplitCriterion
open scoped NNReal ENNReal

/-! ## Unrestricted nonlinear section cap for the double-jet cubic at `t₀ = 613,925,931` -/

private abbrev n : ℕ := 1073741824
private abbrev d : ℕ := 268435455
private abbrev t₀ : ℕ := 613925931
private abbrev m : ℕ := 58
private abbrev μ : ℕ := 253
private abbrev s : ℕ := 30000000
private abbrev J : ℕ := 578
private abbrev U : ℕ := μ * t₀
private abbrev A : ℕ := μ * (μ + 1) / 2
private abbrev B : ℕ := s + 1 - m

/-- Six times the auxiliary jet dimension surplus along the `r ∈ {1, 2}` chord at `μ = 253`. -/
def cubicBudget (b w : ℤ) : ℤ :=
  6 * cap (s : ℤ) (d : ℤ) (U : ℤ) (J + 1) -
    6 * cap ((s : ℤ) - b) (d : ℤ) ((U : ℤ) - w) (J + 1) -
    6 * ((n : ℤ) * (m * A) +
      (B : ℤ) * (36 * ((6 * b - 2) * w - 3 * b ^ 2 * (d : ℤ)) + 217 * (n : ℤ)))

private theorem positive_cubic_endpoints (b : ℤ) (hb : 2 ≤ b) (hb' : b ≤ 3) :
    0 < cubicBudget b (b * (d : ℤ)) ∧ 0 < cubicBudget b (2 * (t₀ : ℤ) - 1) := by
  have h579 := six_cap (s : ℤ) (d : ℤ) (U : ℤ) 579 579 (le_refl _) (by norm_num [d])
    (by norm_num [d, U, μ, t₀]) (by norm_num [d, U, μ, t₀])
  interval_cases b
  · constructor <;> unfold cubicBudget <;> rw [h579]
    · rw [six_cap _ _ _ 577 579 (by decide) (by norm_num [d])
        (by norm_num [s, d, U, μ, t₀]) (by norm_num [s, d, U, μ, t₀])]
      norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B]
    · rw [six_cap _ _ _ 575 579 (by decide) (by norm_num [d])
        (by norm_num [s, d, U, μ, t₀]) (by norm_num [s, d, U, μ, t₀])]
      norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B]
  · constructor <;> unfold cubicBudget <;> rw [h579]
    · rw [six_cap _ _ _ 576 579 (by decide) (by norm_num [d])
        (by norm_num [s, d, U, μ, t₀]) (by norm_num [s, d, U, μ, t₀])]
      norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B]
    · rw [six_cap _ _ _ 575 579 (by decide) (by norm_num [d])
        (by norm_num [s, d, U, μ, t₀]) (by norm_num [s, d, U, μ, t₀])]
      norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B]

/-- Discrete convexity certifies positive auxiliary surplus across `[b * d, 2 * t₀ - 1]`. -/
theorem cubic_budget_pos (b w : ℤ) (hb : 2 ≤ b) (hb' : b ≤ 3)
    (hl : b * (d : ℤ) ≤ w) (hr : w ≤ 2 * (t₀ : ℤ) - 1) : 0 < cubicBudget b w := by
  let lo : ℤ := b * (d : ℤ)
  let hi : ℤ := 2 * (t₀ : ℤ) - 1
  have hlt : lo < hi := by dsimp [lo, hi, d, t₀]; omega
  have hL : 0 ≤ w - lo := sub_nonneg.mpr hl
  have hR : 0 ≤ hi - w := sub_nonneg.mpr hr
  have ch := capacity_chord ((s : ℤ) - b) (d : ℤ) (U : ℤ) lo hi w (J + 1)
    (by dsimp [s, J]; omega) hl hr
  have hs : (hi - w) * cubicBudget b lo + (w - lo) * cubicBudget b hi ≤
      (hi - lo) * cubicBudget b w := by
    unfold cubicBudget
    linear_combination 6 * ch
  obtain ⟨hlo, hhi⟩ := positive_cubic_endpoints b hb hb'
  change 0 < cubicBudget b lo at hlo
  change 0 < cubicBudget b hi at hhi
  have h1 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ cubicBudget b lo by omega) hR
  have h2 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ cubicBudget b hi by omega) hL
  have hpos : 0 < (hi - lo) * cubicBudget b w := by linarith only [h1, h2, hs, hlt]
  exact (mul_pos_iff_of_pos_left (sub_pos.mpr hlt)).mp hpos

private def kernelCost (r : ℕ) : ℕ := ((μ - r) * (μ - r + 1) / 2) * B
private def charge (r : ℕ) : ℕ := r * (3 * r - 2)

private theorem cubic_strict_count {I : Type*} [Fintype I] (r : I → ℕ) (b W : ℕ)
    (hb : 2 ≤ b) (hb' : b ≤ 3) (hn : Fintype.card I = n)
    (hs : ∀ i, r i ≤ b) (hl : b * d ≤ W) (hu : W ≤ 2 * t₀ - 1)
    (hc : (∑ i, r i * (3 * r i - 2)) + 3 * b ^ 2 * d ≤ (6 * b - 2) * W) :
    n * (A * (s + 1)) + Fintype.card (Monomials (s - b) J d (U - W)) <
      Fintype.card (Monomials s J d U) + ∑ i, ((μ - r i) * (μ - r i + 1) / 2) * B := by
  classical
  have cap₁ := _root_.ProximityGap.HalfRateJetCapacity.cast_monomials s J d U (by decide)
  have cap₂ := _root_.ProximityGap.HalfRateJetCapacity.cast_monomials (s - b) J d (U - W)
    (by dsimp [s, J]; omega)
  have hWU : W ≤ U := by dsimp [U, μ, t₀] at *; omega
  rw [Nat.cast_sub hWU, Nat.cast_sub (by dsimp [s]; omega)] at cap₂
  have hlocal (i : I) :
      A * (s + 1) ≤ kernelCost (r i) + m * A + B * (36 * charge (r i) + 217) := by
    have hi : r i ≤ 3 := (hs i).trans hb'
    interval_cases h : r i <;> norm_num [kernelCost, charge, A, B, μ, s, m]
  have hsums := sum_le_sum (s := (univ : Finset I)) (fun i _ => hlocal i)
  simp only [sum_add_distrib, sum_const, card_univ, hn, smul_eq_mul, ← mul_sum] at hsums
  have hch : (∑ i, charge (r i)) + 3 * b ^ 2 * d ≤ (6 * b - 2) * W := hc
  have hbZ := cubic_budget_pos (b : ℤ) (W : ℤ) (by exact_mod_cast hb) (by exact_mod_cast hb')
    (by exact_mod_cast hl) (by change (W : ℤ) ≤ 1227851861; exact_mod_cast hu)
  unfold cubicBudget at hbZ
  rw [← cap₁, ← cap₂] at hbZ
  change n * (A * (s + 1)) + _ < _ + ∑ i, kernelCost (r i)
  generalize hp : Fintype.card (Monomials s J d U) = C_val at hbZ ⊢
  generalize hq : Fintype.card (Monomials (s - b) J d (U - W)) = Q_val at hbZ ⊢
  generalize hx : (∑ i, charge (r i)) = chargeTotal at hch hsums
  generalize hy : (∑ i, kernelCost (r i)) = kernelTotal at hsums ⊢
  clear hp hq hx hy cap₁ cap₂ hlocal
  interval_cases b <;> norm_num [d, t₀, U, s, n, μ, A, B, m, J] at hbZ hsums hch ⊢ <;> omega

/-- Every nonlinear irreducible component (`2 ≤ deg_Y f ≤ 3`) of the cubic double-jet interpolant
at `t₀ = 613,925,931` carries at most `90,031,790` rich sections. -/
theorem cubic_nonlinear_population {F I : Type} [Field F] [DecidableEq F] [Fintype I]
    {p : ℕ} [CharP F p] (hp : 468 < p) (dom : I ↪ F) {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (hn : Fintype.card I = 1073741824) (ht₀ : 613925931 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (fam : BadScalarRichPointFamily dom 268435456 δ u) (f : F[X][X][X]) (hi : Irreducible f)
    (hb₂ : 2 ≤ f.natDegree) (hb₃ : f.natDegree ≤ 3)
    (htot : WeightedSylvesterDegree.TotalDegreeLe f 58)
    (hw : weight 268435455 f ≤ 2 * 613925931 - 1)
    (G : Finset F) (hsub : G ⊆ fam.G)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C z)) (fam.q z) = 0) :
    G.card ≤ 90031790 := by
  rcases UnrestrictedSectionPopulation.charge_or_singleton (m := 58) (d := d) hp (RingHom.id F)
      dom (u 0) (u 1) f hi hb₂ (hb₃.trans (by decide)) htot G fam.q hroot with hcharge | hs
  · have hcap := UnrestrictedSectionPopulation.population_of_capacity
      (s := s) (J := J) (d := d) (t := t₀) (μ := μ) (m := m)
      (by decide) (by decide) (by decide) (by decide) (RingHom.id F) dom (u 0) (u 1) f hi
      (by omega) (by dsimp [μ]; omega) htot (by
        rw [hn]
        refine cubic_strict_count (fun i => originalOrder f (dom i) (u 0 i) (u 1 i))
          f.natDegree _ hb₂ hb₃ hn ?_ (UnrestrictedSectionPopulation.degree_floor d f hi.ne_zero)
          hw hcharge
        intro i
        exact (CanonicalQuarticSiteOrder.siteOrder_le _ _ _).trans (by
          rw [TerminalQuarticLocalization.local_degree,
            TerminalQuarticHessianTransport.permute_degree]))
      G fam.q hroot (by
        intro z hz
        refine ⟨by have := fam.degree_lt z (hsub hz); unfold d; omega,
          fullAgreement dom (u 0) (u 1) z (fam.q z),
          ht₀.trans (fam.threshold_le z (hsub hz)), ?_⟩
        intro i hi_mem
        exact (Finset.mem_filter.mp hi_mem).2)
    interval_cases hy : f.natDegree <;> dsimp [s, J, m] at hcap ⊢ <;> omega
  · omega

/-! ## Value-linear secants and uniform primitive cubic surface -/

/-- Any `636` witnesses on an irreducible value-linear factor of total degree `≤ 58` lie on one
base-field affine secant throughout `t ≥ 613,925,931`. -/
theorem cubic_linear_secant {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [Nonempty I] [DecidableEq I] {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 268435456 δ u) (hn : Fintype.card I = 1073741824)
    (ht₀ : 613925931 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (f : F[X][X][X]) (hi : Irreducible f) (hl : f.natDegree = 1)
    (hm : WeightedSylvesterDegree.TotalDegreeLe f 58)
    (G : Finset F) (hG : G ⊆ fam.G) (hlarge : 636 ≤ G.card)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C z)) (fam.q z) = 0) :
    ∃ l ∈ lineParameters fam, G ⊆ pointsOn fam l := by
  have deg_bound (i : ℕ) (hh : i ≤ 58) : (f.coeff i).natDegree + i ≤ 58 := by
    by_cases he : f.coeff i = 0
    · simpa [he] using hh
    · exact hm i he
  apply _root_.ProximityGap.TerminalLinearComponent.secant_of_agreement_selection
    (d := 268435455) (m := 57) (N := 636) (RingHom.id F) fam f hi hl
    (by simpa using deg_bound 0 (by decide)) (by have := deg_bound 1 (by decide); omega)
    _ G hG hlarge (fun z hz => by simpa only [RingHom.id_apply, Polynomial.map_id] using hroot z hz)
  intro M S_set U_set hM hS off onI
  obtain ⟨hU, W, hWM, hW, htr⟩ :=
    _root_.ProximityGap.TerminalLinearComponent.triple_incidence_bounds
      M S_set U_set 578 57 613925931 (by decide) hM (fun z hz => ht₀.trans (hS z hz)) off onI
  rw [hn] at hU
  refine ⟨W, hWM, hW, ?_⟩
  intro a ha b hb c hc
  have h := htr a ha b hb c hc
  omega

/-- Uniform value-primitive cubic double-jet surface capturing every `t₀`-rich section with zero
scalar exceptions. -/
theorem cubic_primitive_surface {F I : Type} [Field F] [Fintype I]
    (dom : I ↪ F) (u v : I → F) (hn : Fintype.card I = 1073741824) :
    ∃ Q P : F[X][X][X], Q ≠ 0 ∧ P ≠ 0 ∧ P.IsPrimitive ∧ P ∣ Q ∧ P.natDegree ≤ 3 ∧
      (∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 →
        j ≤ 3 ∧ i + j ≤ 58 ∧ a + j * 268435455 < 2 * 613925931) ∧
      ∀ z : F, ∀ q : F[X], q.natDegree ≤ 268435455 → ∀ S : Finset I, 613925931 ≤ S.card →
        (∀ x ∈ S, q.eval (dom x) = u x + z * v x) →
        P.eval₂ (evalRingHom (C z)) q = 0 := by
  classical
  have hc : Fintype.card I * Fintype.card (JetRows 58 2) <
      Fintype.card (Monomials 58 3 268435455 (2 * 613925931)) := by
    rw [hn]
    simp only [JetRows, Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    norm_num [Fin.sum_univ_succ]
  obtain ⟨c, hc0, hjets, _⟩ := exists_surface dom u v (by decide : 0 < 2)
    (by decide : 0 < 613925931) (by decide : 2 ≤ 58 + 1) hc
  let Q := surface c
  have hQ : Q ≠ 0 := surface_ne_zero hc0
  have hsupp : ∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 →
      j ≤ 3 ∧ i + j ≤ 58 ∧ a + j * 268435455 < 2 * 613925931 :=
    fun _ _ _ hh => surface_support c hh
  have hval : Q.natDegree ≤ 3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i a
    simp only [coeff_zero]
    by_contra h
    exact hj.not_ge (hsupp j i a h).1
  refine ⟨Q, Q.primPart, hQ, primPart_ne_zero Q, isPrimitive_primPart Q, primPart_dvd Q,
    (natDegree_primPart Q).le.trans hval, hsupp, ?_⟩
  intro z q hq S hS ha
  exact ScalarRegularJetSurface.rich_on_primitive dom u v (by decide : 0 < 2)
    (by decide : 0 < 613925931) c hc0 hjets z q hq S hS ha

/-! ## Three-head collinear full cover across `[447,392,428, 459,815,893]` -/

private theorem trio_zero_exceptions {A B C : Type*} [DecidableEq A]
    (G : Finset A) (V : Finset B) (pop : B → Finset A) (pts : C → Finset A)
    (valid : C → Prop) {e : ℕ} (he : e ≤ 459815893) (hG : 1073741824 < G.card)
    (hV : V.card ≤ 3) (cover : G ⊆ V.biUnion pop)
    (cap : ∀ h, valid h → (pts h).card ≤ e + 1)
    (extract : ∀ f ∈ V, 90031790 < (pop f).card → ∃ h, valid h ∧ pop f ⊆ pts h) :
    ∃ H : Finset C, H.card = 3 ∧ G ⊆ H.biUnion pts ∧
      ∀ h ∈ H, valid h ∧ 154110037 ≤ (pts h).card := by
  classical
  let L := V.filter fun f => 90031790 < (pop f).card
  have lift (f : L) := extract f (mem_filter.mp f.property).1 (mem_filter.mp f.property).2
  choose line hline hcarry using lift
  let H := univ.image line
  let S := V \ L
  have small : ∀ f ∈ S, (pop f).card ≤ 90031790 := fun f hf =>
    not_lt.mp fun hh => (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨(mem_sdiff.mp hf).1, hh⟩)
  have hSmall := (card_biUnion_le (s := S) (t := pop)).trans (sum_le_sum small)
  simp only [sum_const, smul_eq_mul] at hSmall
  have val : ∀ h ∈ H, valid h := by
    intro h hh
    obtain ⟨f, _, rfl⟩ := mem_image.mp hh
    exact hline f
  have headCap (J_set : Finset C) (hJ : J_set ⊆ H) :
      (J_set.biUnion pts).card ≤ J_set.card * (e + 1) :=
    card_biUnion_le.trans ((sum_le_sum (fun j hj => cap j (val j (hJ hj)))).trans_eq (by simp))
  have pushed : G ⊆ H.biUnion pts ∪ S.biUnion pop := by
    intro z hz
    obtain ⟨f, hf, hzf⟩ := mem_biUnion.mp (cover hz)
    by_cases hfL : f ∈ L
    · let idx : L := ⟨f, hfL⟩
      exact mem_union_left _ (mem_biUnion.mpr
        ⟨line idx, mem_image.mpr ⟨idx, mem_univ _, rfl⟩, hcarry idx hzf⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨f, mem_sdiff.mpr ⟨hf, hfL⟩, hzf⟩)
  have size := (card_le_card pushed).trans (card_union_le ..)
  have lim := headCap H Subset.rfl
  have hHL : H.card ≤ L.card := by
    simpa only [H, card_univ, Fintype.card_coe] using
      (card_image_le (s := (univ : Finset L)) (f := line))
  have hLV : L ⊆ V := filter_subset ..
  have hLVcard := card_le_card hLV
  have hS : S.card = V.card - L.card := card_sdiff_of_subset hLV
  have eqH : H.card = 3 := by
    by_cases hH2 : H.card ≤ 2
    · interval_cases H.card <;> omega
    · omega
  have empty : S = ∅ := card_eq_zero.mp (by omega)
  have hcov : G ⊆ H.biUnion pts := by simpa [empty] using pushed
  refine ⟨H, eqH, hcov, fun h hh => ⟨val h hh, ?_⟩⟩
  have two := headCap (H.erase h) (erase_subset ..)
  rw [card_erase_of_mem hh, eqH] at two
  have rem : H.biUnion pts = pts h ∪ (H.erase h).biUnion pts := by
    conv_lhs => rw [← insert_erase hh]
    rw [biUnion_insert]
  have budget := card_le_card hcov
  rw [rem] at budget
  have split := card_union_le (pts h) ((H.erase h).biUnion pts)
  omega

/-- For `e ≤ 459,815,893`, any over-budget quarter-rate family is covered with zero exceptions by
three distinct collinear affine heads of core size `≥ t - 1` and nonconstant primitive
direction. -/
theorem three_collinear_cover_interval {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [Nonempty I] [DecidableEq I] {p : ℕ} [CharP F p] (hp : 468 < p)
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 268435456 δ u) {e t : ℕ}
    (hn : Fintype.card I = 1073741824) (hsum : e + t = 1073741824)
    (he_hi : e ≤ 459815893)
    (ht : ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ = t) (hG : 1073741824 < fam.G.card) :
    ∃ a b c : LineParameter F, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ h ∈ ({a, b, c} : Finset _),
        h ∈ lineParameters fam ∧ 154110037 ≤ (pointsOn fam h).card) ∧
      lineDeterminant a b c = 0 ∧
      ((primitiveIntercept a b).natDegree ≠ 0 ∨ (primitiveSlope a b).natDegree ≠ 0) ∧
      fam.G = pointsOn fam a ∪ pointsOn fam b ∪ pointsOn fam c ∧
      let D (h : LineParameter F) := jointCore dom (u 0) (u 1) h.1 h.2
      t - 1 ≤ (D a).card ∧ t - 1 ≤ (D b).card ∧ t - 1 ≤ (D c).card := by
  classical
  have ht₀ : 613925931 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ := by omega
  obtain ⟨Q, P, hQ, hP, hprim, hPQ, hvP, hsupp, hsec⟩ :=
    cubic_primitive_surface dom (u 0) (u 1) hn
  obtain ⟨U_fac, hfactors, _, hnum, hhits⟩ :=
    SecondPrimePrimitiveSurface.factor_cover P hP hprim
  let V := U_fac.toFinset
  let pop (f : F[X][X][X]) := fam.G.filter fun z => f.eval₂ (evalRingHom (C z)) (fam.q z) = 0
  have hcover : fam.G ⊆ V.biUnion pop := by
    intro z hz
    have hPz : P.eval₂ (evalRingHom (C z)) (fam.q z) = 0 :=
      hsec z (fam.q z) (by have := fam.degree_lt z hz; omega)
        (fullAgreement dom (u 0) (u 1) z (fam.q z)) (ht₀.trans (fam.threshold_le z hz))
        (fun i hi => (mem_filter.mp hi).2)
    obtain ⟨f, hf, hfz⟩ := hhits z (fam.q z) hPz
    exact mem_biUnion.mpr ⟨f, Multiset.mem_toFinset.mpr hf, mem_filter.mpr ⟨hz, hfz⟩⟩
  have hwQ : weight 268435455 Q ≤ 2 * 613925931 - 1 :=
    weight_le_of_coeff 268435455 Q (fun _ _ _ hh => by have := (hsupp _ _ _ hh).2.2; omega)
  have hextract (f : F[X][X][X]) (hf : f ∈ V) (hbig : 90031790 < (pop f).card) :
      ∃ l, l ∈ lineParameters fam ∧ pop f ⊆ pointsOn fam l := by
    obtain ⟨irr, hpos, hdivP⟩ := hfactors f (Multiset.mem_toFinset.mp hf)
    have hdivQ : f ∣ Q := hdivP.trans hPQ
    have htri := SecondPrimeSectionResultant.factor_triangle hQ hdivQ
      (fun _ _ _ hh => (hsupp _ _ _ hh).2.1)
    have hdeg : f.natDegree ≤ 3 := (natDegree_le_of_dvd hdivP hP).trans hvP
    have hw : weight 268435455 f ≤ 2 * 613925931 - 1 := by
      obtain ⟨r_rem, hr_eq⟩ := hdivQ
      have hr0 : r_rem ≠ 0 := fun h => hQ (by simp [hr_eq, h])
      rw [hr_eq, weight_mul _ _ _ irr.ne_zero hr0] at hwQ
      omega
    have hone : f.natDegree = 1 := by
      by_contra hne1
      have hcap := cubic_nonlinear_population hp dom hn ht₀ fam f irr (by omega) hdeg htri hw
        (pop f) (filter_subset ..) (fun z hz => (mem_filter.mp hz).2)
      omega
    exact cubic_linear_secant fam hn ht₀ f irr hone htri (pop f) (filter_subset ..) (by omega)
      (fun z hz => (mem_filter.mp hz).2)
  obtain ⟨H, hH3, hGcov, hline⟩ := trio_zero_exceptions fam.G V pop (pointsOn fam)
    (fun h => h ∈ lineParameters fam) he_hi hG
    (U_fac.toFinset_card_le.trans (hnum.trans hvP)) hcover
    (fun h hh => TwoLargeCoreCount.line_occupancy_le fam (hn.trans hsum.symm) ht hh) hextract
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hH3
  let D (h : LineParameter F) := jointCore dom (u 0) (u 1) h.1 h.2
  have ha := hline a (by simp)
  have hb := hline b (by simp)
  have hc := hline c (by simp)
  have near2 (h : LineParameter F) (hh : h ∈ lineParameters fam)
      (hh' : 154110037 ≤ (pointsOn fam h).card) : t - 2 ≤ (D h).card := by
    have size := pointsOn_card_mul_max_add_core_le fam hh
    change (pointsOn fam h).card * max 1 (⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ - (D h).card) +
      (D h).card ≤ Fintype.card I at size
    rw [ht, hn] at size
    have low := Nat.mul_le_mul hh' (Nat.le_max_right 1 (t - (D h).card))
    have hDle : (D h).card ≤ 1073741824 := (card_le_univ (D h)).trans_eq hn
    omega
  have hA2 := near2 a ha.1 ha.2
  have hB2 := near2 b hb.1 hb.2
  have hC2 := near2 c hc.1 hc.2
  have oab : (D a ∩ D b).card ≤ 268435455 :=
    jointCore_inter_card_le_degree_pred fam (by decide) ha.1 hb.1 hab
  have oac : (D a ∩ D c).card ≤ 268435455 :=
    jointCore_inter_card_le_degree_pred fam (by decide) ha.1 hc.1 hac
  have obc : (D b ∩ D c).card ≤ 268435455 :=
    jointCore_inter_card_le_degree_pred fam (by decide) hb.1 hc.1 hbc
  have raw_det := threeLineDeterminant_eq_zero_of_jointCore_card_sum_sub_domain_gt
    dom (u 0) (u 1) a b c
    (lineParameter_degree_lt fam ha.1).1 (lineParameter_degree_lt fam ha.1).2
    (lineParameter_degree_lt fam hb.1).1 (lineParameter_degree_lt fam hb.1).2
    (lineParameter_degree_lt fam hc.1).1 (lineParameter_degree_lt fam hc.1).2 (by
      change 2 * 268435456 - 2 < (D a).card + (D b).card + (D c).card - Fintype.card I
      rw [hn]; omega)
  have det : lineDeterminant a b c = 0 := by
    simpa only [threeLineDeterminant, lineDeterminant, mul_comm] using raw_det
  have full_eq : fam.G = pointsOn fam a ∪ pointsOn fam b ∪ pointsOn fam c := by
    apply Subset.antisymm
    · simpa only [biUnion_insert, Finset.singleton_biUnion, union_assoc] using hGcov
    · exact union_subset (union_subset (pointsOn_subset_G fam a) (pointsOn_subset_G fam b))
        (pointsOn_subset_G fam c)
  let H_set : Finset (LineParameter F) := {a, b, c}
  let U_cores := D a ∪ D b ∪ D c
  have eq3 : H_set.card = 3 := by simp [H_set, hab, hac, hbc]
  have sites : H_set.biUnion D = U_cores := by simp [U_cores, H_set, union_assoc]
  have hval (g) (hg : g ∈ H_set) := (hline g hg).1
  have col (g) (hg : g ∈ H_set) : lineDeterminant a b g = 0 := by
    simp only [H_set, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · simp [lineDeterminant]
    · simp [lineDeterminant]
    · exact det
  have src' (z : F) (hz : z ∈ fam.G) := mem_biUnion.mp (hGcov hz)
  choose! src srcH srcZ using src'
  have inc := QuarterSuccessorOneHole.incidence_budget fam a b hab H_set hval col src srcH srcZ
    ht.ge
  let cost (z : F) := max 1 (t - (D (src z)).card)
  change ∑ z ∈ fam.G, cost z ≤ (H_set.biUnion D).card + H_set.card * (H_set.biUnion D)ᶜ.card at inc
  rw [sites, eq3] at inc
  have ex := P1RateQuarterCommonFactorOneStepNoGo.card_three_union_add_pair_inters_eq
    (D a) (D b) (D c)
  have full_U := card_compl_add_card U_cores
  rw [hn] at full_U
  have tight (h : LineParameter F) (hh : h ∈ H_set) : t - 1 ≤ (D h).card := by
    by_contra! short
    let others := (H_set.erase h).biUnion (pointsOn fam)
    let assigned := fam.G \ others
    have one_occ (g) (hg : g ∈ H_set.erase h) : (pointsOn fam g).card ≤ e + 1 :=
      TwoLargeCoreCount.line_occupancy_le fam (hn.trans hsum.symm) ht (hval g (mem_of_mem_erase hg))
    have cnt : others.card ≤ 2 * (e + 1) := by
      have hbi := (card_biUnion_le (s := H_set.erase h) (t := pointsOn fam)).trans
        (sum_le_sum one_occ)
      simpa only [sum_const, smul_eq_mul, card_erase_of_mem hh, eq3] using hbi
    have Zcard := card_le_card_sdiff_add_card (s := fam.G) (t := others)
    have expense (z : F) (hz : z ∈ fam.G) : 1 + (if z ∈ assigned then 1 else 0) ≤ cost z := by
      by_cases zz : z ∈ assigned
      · have matchHead : src z = h := by
          by_contra ne
          exact (mem_sdiff.mp zz).2 (mem_biUnion.mpr
            ⟨src z, mem_erase.mpr ⟨ne, srcH z hz⟩, srcZ z hz⟩)
        simp only [cost, matchHead, ite_eq_left zz]
        omega
      · simp only [cost, ite_eq_right zz, add_zero, le_max_iff, le_refl, true_or]
    have bound := (sum_le_sum expense).trans inc
    have sub : assigned ⊆ fam.G := sdiff_subset
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole] at bound
    rw [filter_mem_eq_inter, inter_eq_right.mpr sub] at bound
    change fam.G.card + assigned.card ≤ U_cores.card + 3 * U_coresᶜ.card at bound
    change U_cores.card + _ + _ + _ = _ at ex
    dsimp only [assigned] at Zcard bound
    omega
  have hA1 := tight a (by simp [H_set])
  have hB1 := tight b (by simp [H_set])
  have hC1 := tight c (by simp [H_set])
  have cap_img := QuarterSuccessorSiteBudget.cluster_image_budget fam a b hab H_set hval col hGcov
  let vals := U_cores.image (fun i => primitiveScalarAt a b (dom i))
  change fam.G.card ≤ ((H_set.biUnion D).image _).card + H_set.card * (H_set.biUnion D)ᶜ.card
    at cap_img
  rw [sites, eq3] at cap_img
  change fam.G.card ≤ vals.card + 3 * U_coresᶜ.card at cap_img
  have dir : (primitiveIntercept a b).natDegree ≠ 0 ∨ (primitiveSlope a b).natDegree ≠ 0 := by
    by_contra! both
    have hsingle : vals.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      have same (f : F[X]) (hf : f.natDegree = 0) : f.eval (dom i) = f.eval (dom j) := by
        have h₁ := congrArg (fun q : F[X] => q.eval (dom i)) (eq_C_of_natDegree_eq_zero hf)
        have h₂ := congrArg (fun q : F[X] => q.eval (dom j)) (eq_C_of_natDegree_eq_zero hf)
        exact h₁.trans ((eval_C.trans eval_C.symm).trans h₂.symm)
      change -(_ / _) = -(_ / _)
      rw [same _ both.1, same _ both.2]
    change U_cores.card + _ + _ + _ = _ at ex
    omega
  exact ⟨a, b, c, hab, hac, hbc, hline, det, dir, full_eq, hA1, hB1, hC1⟩

/-! ## Exact gcd-reduced three-head root-score master inequality -/

/-- Existence of coprime nonzero polynomials of degree at most `268,435,454` whose pair-root sum
achieves reduced score at least `S`. -/
def HasQuarterRootScore {F I : Type} [Field F] [Fintype I]
    (dom : I ↪ F) (S : ℕ) : Prop :=
  open Classical in
  ∃ P Q : F[X], P ≠ 0 ∧ Q ≠ 0 ∧ P ≠ Q ∧ IsCoprime P Q ∧
    P.natDegree ≤ 268435454 ∧ Q.natDegree ≤ 268435454 ∧
    3 * max P.natDegree Q.natDegree + S ≤
      2 * ((univ.filter fun i => P.eval (dom i) = 0).card +
        (univ.filter fun i => Q.eval (dom i) = 0).card +
        (univ.filter fun i => (P - Q).eval (dom i) = 0).card)

/-- Monotonicity of `HasQuarterRootScore` in the score threshold. -/
theorem HasQuarterRootScore.mono {F I : Type} [Field F] [Fintype I]
    {dom : I ↪ F} {S₁ S₂ : ℕ} (hle : S₁ ≤ S₂) (h : HasQuarterRootScore dom S₂) :
    HasQuarterRootScore dom S₁ := by
  obtain ⟨P, Q, hP, hQ, hPQ, hcop, hdP, hdQ, hsc⟩ := h
  exact ⟨P, Q, hP, hQ, hPQ, hcop, hdP, hdQ, by omega⟩

/-- At the top reduced score `805,306,361`, `HasQuarterRootScore` is equivalent to `splitPencil`. -/
theorem hasQuarterRootScore_top_iff_splitPencil {F I : Type} [Field F] [Fintype F] [Fintype I]
    (dom : I ↪ F) (hn : Fintype.card I = 1073741824) :
    HasQuarterRootScore dom 805306361 ↔ splitPencil dom := by
  classical
  constructor
  · rintro ⟨P, Q, hP, hQ, hPQ, hcop, hdP, hdQ, hsc⟩
    have rP := ArkLib.CS25.card_domain_roots_le dom P hP
    have rQ := ArkLib.CS25.card_domain_roots_le dom Q hQ
    have rPQ := ArkLib.CS25.card_domain_roots_le dom (P - Q) (sub_ne_zero.mpr hPQ)
    have hdPQ : (P - Q).natDegree ≤ max P.natDegree Q.natDegree := natDegree_sub_le P Q
    have hdisj : ∀ i, P.eval (dom i) = 0 → Q.eval (dom i) ≠ 0 := by
      rcases hcop with ⟨u_c, v_c, huv⟩
      intro i hp0 hq0
      have hev := congrArg (eval (dom i)) huv
      simp [hp0, hq0] at hev
    have heq_sub : (univ.filter fun i => (P - Q).eval (dom i) = 0) =
        (univ.filter fun i => P.eval (dom i) = Q.eval (dom i)) := by
      ext i; simp [eval_sub, sub_eq_zero]
    rw [heq_sub] at rPQ hsc
    exact ⟨P, Q, hdP, hdQ, by omega, by omega, by omega, hdisj⟩
  · rintro ⟨P, Q, hdP, hdQ, zP, zQ, zPQ, hdisj⟩
    have hP : P ≠ 0 := by
      rintro rfl
      have hall : (univ.filter fun i : I => (0 : F[X]).eval (dom i) = 0) = univ :=
        filter_true_of_mem fun _ _ => eval_zero
      rw [hall, card_univ, hn] at zP
      omega
    have hQ : Q ≠ 0 := by
      rintro rfl
      have hall : (univ.filter fun i : I => (0 : F[X]).eval (dom i) = 0) = univ :=
        filter_true_of_mem fun _ _ => eval_zero
      rw [hall, card_univ, hn] at zQ
      omega
    have hPQ : P ≠ Q := by
      rintro rfl
      have hall : (univ.filter fun i : I => P.eval (dom i) = P.eval (dom i)) = univ :=
        filter_true_of_mem fun _ _ => rfl
      rw [hall, card_univ, hn] at zPQ
      omega
    let G₀ := GCDMonoid.gcd P Q
    have hG₀ : G₀ ≠ 0 := fun h => hP ((gcd_eq_zero_iff P Q).mp h).1
    let P' := P / G₀
    let Q' := Q / G₀
    have hPG : P = G₀ * P' :=
      (EuclideanDomain.mul_div_cancel' hG₀ (GCDMonoid.gcd_dvd_left P Q)).symm
    have hQG : Q = G₀ * Q' :=
      (EuclideanDomain.mul_div_cancel' hG₀ (GCDMonoid.gcd_dvd_right P Q)).symm
    have hP' : P' ≠ 0 := fun h => hP (by simp [hPG, h])
    have hQ' : Q' ≠ 0 := fun h => hQ (by simp [hQG, h])
    have hPQ' : P' ≠ Q' := fun h => hPQ (by rw [hPG, hQG, h])
    have hcop : IsCoprime P' Q' := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hG₀
    have hG_nz (i : I) : G₀.eval (dom i) ≠ 0 := by
      intro hg0
      have hp0 : P.eval (dom i) = 0 := by rw [hPG, eval_mul, hg0, zero_mul]
      have hq0 : Q.eval (dom i) = 0 := by rw [hQG, eval_mul, hg0, zero_mul]
      exact hdisj i hp0 hq0
    have subP : (univ.filter fun i => P.eval (dom i) = 0) ⊆
        (univ.filter fun i => P'.eval (dom i) = 0) := by
      intro i hi
      have hp0 := (mem_filter.mp hi).2
      rw [hPG, eval_mul] at hp0
      exact mem_filter.mpr ⟨mem_univ _, (mul_eq_zero.mp hp0).resolve_left (hG_nz i)⟩
    have subQ : (univ.filter fun i => Q.eval (dom i) = 0) ⊆
        (univ.filter fun i => Q'.eval (dom i) = 0) := by
      intro i hi
      have hq0 := (mem_filter.mp hi).2
      rw [hQG, eval_mul] at hq0
      exact mem_filter.mpr ⟨mem_univ _, (mul_eq_zero.mp hq0).resolve_left (hG_nz i)⟩
    have subPQ : (univ.filter fun i => P.eval (dom i) = Q.eval (dom i)) ⊆
        (univ.filter fun i => (P' - Q').eval (dom i) = 0) := by
      intro i hi
      have hpq0 : (P - Q).eval (dom i) = 0 := by
        simpa [eval_sub, sub_eq_zero] using (mem_filter.mp hi).2
      have hdiff : P - Q = G₀ * (P' - Q') := by rw [hPG, hQG, mul_sub]
      rw [hdiff, eval_mul] at hpq0
      exact mem_filter.mpr ⟨mem_univ _, (mul_eq_zero.mp hpq0).resolve_left (hG_nz i)⟩
    have hdP' : P'.natDegree ≤ 268435454 := by
      rw [hPG, natDegree_mul hG₀ hP'] at hdP; omega
    have hdQ' : Q'.natDegree ≤ 268435454 := by
      rw [hQG, natDegree_mul hG₀ hQ'] at hdQ; omega
    have cP := zP.symm.trans_le (card_le_card subP)
    have cQ := zQ.symm.trans_le (card_le_card subQ)
    have cPQ := zPQ.symm.trans_le (card_le_card subPQ)
    exact ⟨P', Q', hP', hQ', hPQ', hcop, hdP', hdQ', by omega⟩

/-- Three collinear affine heads of core size `≥ t - 1` and nonconstant primitive direction yield
coprime nonzero factor polynomials satisfying the exact root-score master inequality. -/
theorem three_head_root_score_bound {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [Nonempty I] [DecidableEq I] {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 268435456 δ u) {t : ℕ}
    (hn : Fintype.card I = 1073741824)
    (a b c : LineParameter F) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ lineParameters fam) (hb : b ∈ lineParameters fam) (hc : c ∈ lineParameters fam)
    (hdet : lineDeterminant a b c = 0)
    (hdir : (primitiveIntercept a b).natDegree ≠ 0 ∨ (primitiveSlope a b).natDegree ≠ 0)
    (hcov : fam.G ⊆ pointsOn fam a ∪ pointsOn fam b ∪ pointsOn fam c)
    (hDa : t - 1 ≤ (jointCore dom (u 0) (u 1) a.1 a.2).card)
    (hDb : t - 1 ≤ (jointCore dom (u 0) (u 1) b.1 b.2).card)
    (hDc : t - 1 ≤ (jointCore dom (u 0) (u 1) c.1 c.2).card) :
    ∃ P' Q' : F[X], P' ≠ 0 ∧ Q' ≠ 0 ∧ P' ≠ Q' ∧ IsCoprime P' Q' ∧
      ∃ s_dir : ℕ, 1 ≤ s_dir ∧ s_dir + max P'.natDegree Q'.natDegree ≤ 268435455 ∧
        fam.G.card + 6 * (t - 1) + 3 * max P'.natDegree Q'.natDegree + 3 * s_dir ≤
          3 * 1073741824 + 3 * 268435455 +
            2 * ((univ.filter fun i => P'.eval (dom i) = 0).card +
              (univ.filter fun i => Q'.eval (dom i) = 0).card +
              (univ.filter fun i => (P' - Q').eval (dom i) = 0).card) := by
  classical
  let D (g : LineParameter F) := jointCore dom (u 0) (u 1) g.1 g.2
  let A₀ := primitiveIntercept a b
  let R₀ := primitiveSlope a b
  let s_dir := max A₀.natDegree R₀.natDegree
  have hs1 : 1 ≤ s_dir := by dsimp [s_dir, A₀, R₀]; rcases hdir with h | h <;> omega
  obtain ⟨P, p₁, p₂⟩ := exists_polynomial_factor_of_lineDeterminant_eq_zero a b b hab
    (by simp [lineDeterminant])
  obtain ⟨Q, q₁, q₂⟩ := exists_polynomial_factor_of_lineDeterminant_eq_zero a b c hab hdet
  have hP : P ≠ 0 := fun eq => hab.symm (Prod.ext (sub_eq_zero.mp (by simpa [eq] using p₁))
    (sub_eq_zero.mp (by simpa [eq] using p₂)))
  have hQ : Q ≠ 0 := fun eq => hac.symm (Prod.ext (sub_eq_zero.mp (by simpa [eq] using q₁))
    (sub_eq_zero.mp (by simpa [eq] using q₂)))
  have hPQ : P ≠ Q := by
    rintro rfl
    exact hbc (Prod.ext (sub_left_inj.mp (p₁.trans q₁.symm)) (sub_left_inj.mp (p₂.trans q₂.symm)))
  have deg_a := lineParameter_degree_lt fam ha
  have deg_b := lineParameter_degree_lt fam hb
  have deg_c := lineParameter_degree_lt fam hc
  have dim_fac (h : LineParameter F)
      (hdeg : h.1.natDegree < 268435456 ∧ h.2.natDegree < 268435456)
      {f : F[X]} (hf : f ≠ 0) (eq₁ : h.1 - a.1 = A₀ * f) (eq₂ : h.2 - a.2 = R₀ * f) :
      s_dir + f.natDegree ≤ 268435455 := by
    rcases le_total R₀.natDegree A₀.natDegree with hle | hle
    · have hsd : s_dir = A₀.natDegree := max_eq_left hle
      have hA0 : A₀ ≠ 0 := fun hz => by simp [hz] at hsd; omega
      have hbnd : (A₀ * f).natDegree ≤ 268435455 := by
        rw [← eq₁]
        exact (natDegree_sub_le ..).trans (max_le (by omega) (by omega))
      rw [natDegree_mul hA0 hf] at hbnd
      omega
    · have hsd : s_dir = R₀.natDegree := max_eq_right hle
      have hR0 : R₀ ≠ 0 := fun hz => by simp [hz] at hsd; omega
      have hbnd : (R₀ * f).natDegree ≤ 268435455 := by
        rw [← eq₂]
        exact (natDegree_sub_le ..).trans (max_le (by omega) (by omega))
      rw [natDegree_mul hR0 hf] at hbnd
      omega
  have hdP := dim_fac b deg_b hP p₁ p₂
  have hdQ := dim_fac c deg_c hQ q₁ q₂
  let G₀ := GCDMonoid.gcd P Q
  have hG₀ : G₀ ≠ 0 := fun h => hP ((gcd_eq_zero_iff P Q).mp h).1
  let P' := P / G₀
  let Q' := Q / G₀
  have hPG : P = G₀ * P' :=
    (EuclideanDomain.mul_div_cancel' hG₀ (GCDMonoid.gcd_dvd_left P Q)).symm
  have hQG : Q = G₀ * Q' :=
    (EuclideanDomain.mul_div_cancel' hG₀ (GCDMonoid.gcd_dvd_right P Q)).symm
  have hP' : P' ≠ 0 := fun h => hP (by simp [hPG, h])
  have hQ' : Q' ≠ 0 := fun h => hQ (by simp [hQG, h])
  have hPQ' : P' ≠ Q' := fun h => hPQ (by rw [hPG, hQG, h])
  have hcop : IsCoprime P' Q' := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hG₀
  have hdegP_split : P.natDegree = G₀.natDegree + P'.natDegree := by
    rw [hPG, natDegree_mul hG₀ hP']
  have hdegQ_split : Q.natDegree = G₀.natDegree + Q'.natDegree := by
    rw [hQG, natDegree_mul hG₀ hQ']
  let H_set : Finset (LineParameter F) := {a, b, c}
  set U_cores := D a ∪ D b ∪ D c
  set Z_G := univ.filter fun i : I => G₀.eval (dom i) = 0
  let Z_P' := univ.filter fun i : I => P'.eval (dom i) = 0
  let Z_Q' := univ.filter fun i : I => Q'.eval (dom i) = 0
  let Z_PQ' := univ.filter fun i : I => (P' - Q').eval (dom i) = 0
  have hZG_card : Z_G.card ≤ G₀.natDegree := ArkLib.CS25.card_domain_roots_le dom G₀ hG₀
  have head_eq_at_G {g : LineParameter F} (hg : g ∈ H_set) {i : I} (hi : i ∈ Z_G) :
      g.1.eval (dom i) = a.1.eval (dom i) ∧ g.2.eval (dom i) = a.2.eval (dom i) := by
    have hg0 : G₀.eval (dom i) = 0 := (mem_filter.mp hi).2
    have hp0 : P.eval (dom i) = 0 := by rw [hPG, eval_mul, hg0, zero_mul]
    have hq0 : Q.eval (dom i) = 0 := by rw [hQG, eval_mul, hg0, zero_mul]
    simp only [H_set, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · have e1 := congrArg (eval (dom i)) p₁
      have e2 := congrArg (eval (dom i)) p₂
      simp only [eval_sub, eval_mul, hp0, mul_zero, sub_eq_zero] at e1 e2
      exact ⟨e1, e2⟩
    · have e1 := congrArg (eval (dom i)) q₁
      have e2 := congrArg (eval (dom i)) q₂
      simp only [eval_sub, eval_mul, hq0, mul_zero, sub_eq_zero] at e1 e2
      exact ⟨e1, e2⟩
  have core_iff_at_G {g : LineParameter F} (hg : g ∈ H_set) {i : I} (hi : i ∈ Z_G) :
      i ∈ D g ↔ i ∈ D a := by
    obtain ⟨e1, e2⟩ := head_eq_at_G hg hi
    simp only [D, jointCore, mem_filter, mem_univ, true_and, e1, e2]
  have hcov_bi : fam.G ⊆ H_set.biUnion (pointsOn fam) := by
    simpa only [H_set, biUnion_insert, Finset.singleton_biUnion, union_assoc] using hcov
  have src' (z : F) (hz : z ∈ fam.G) := mem_biUnion.mp (hcov_bi hz)
  choose! src srcH srcZ using src'
  have hval (g) (hg : g ∈ H_set) : g ∈ lineParameters fam := by
    simp only [H_set, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> assumption
  have col (g) (hg : g ∈ H_set) : lineDeterminant a b g = 0 := by
    simp only [H_set, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · simp [lineDeterminant]
    · simp [lineDeterminant]
    · exact hdet
  let fresh (z : F) := fullAgreement dom (u 0) (u 1) z (fam.q z) \ D (src z)
  have hfresh_pos (z : F) (hz : z ∈ fam.G) : 1 ≤ (fresh z).card := by
    have deg := lineParameter_degree_lt fam (hval _ (srcH z hz))
    have hne := not_subset_jointCore_of_not_pairJointAgreesOn dom (u 0) (u 1) _ _ _
      deg.1 deg.2 (fam.noJoint z hz)
    obtain ⟨i, hA, hout⟩ := not_subset.mp hne
    exact card_pos.mpr ⟨i, mem_sdiff.mpr ⟨hA, hout⟩⟩
  have swap : ∑ z ∈ fam.G, (fresh z).card =
      ∑ i : I, (fam.G.filter (fun z => i ∈ fresh z)).card := by
    have h (z : F) : (fresh z).card = ∑ i : I, if i ∈ fresh z then 1 else 0 := by simp
    simp_rw [h, card_filter]
    rw [sum_comm]
  let common (i : I) := primitiveScalarAt a b (dom i)
  let key (g : LineParameter F) (i : I) :=
    (u 0 i - g.1.eval (dom i)) / (g.2.eval (dom i) - u 1 i)
  have eq3 : H_set.card = 3 := by simp [H_set, hab, hac, hbc]
  have sites : H_set.biUnion D = U_cores := by simp [U_cores, H_set, union_assoc]
  have site_fresh_bound (i : I) :
      (fam.G.filter (fun z => i ∈ fresh z)).card +
        (if i ∈ U_cores ∩ Z_G then 1 else 0) + 2 * (if i ∈ U_coresᶜ ∩ Z_G then 1 else 0) ≤
        if i ∈ U_cores then 1 else 3 := by
    by_cases hiU : i ∈ U_cores
    · by_cases hiG : i ∈ Z_G
      · have hempty : fam.G.filter (fun z => i ∈ fresh z) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro z hz hfr
          obtain ⟨_, hout⟩ := mem_sdiff.mp hfr
          have hiU' : i ∈ H_set.biUnion D := sites.symm ▸ hiU
          obtain ⟨g, hgH, hig⟩ := mem_biUnion.mp hiU'
          have hia : i ∈ D a := (core_iff_at_G hgH hiG).mp hig
          exact hout ((core_iff_at_G (srcH z hz) hiG).mpr hia)
        have hUG : i ∈ U_cores ∩ Z_G := mem_inter.mpr ⟨hiU, hiG⟩
        have hnUcG : i ∉ U_coresᶜ ∩ Z_G := fun h => (mem_compl.mp (mem_inter.mp h).1) hiU
        simp only [hempty, card_empty, hUG, hnUcG, hiU, ↓reduceIte]
        omega
      · have hsub_c : fam.G.filter (fun z => i ∈ fresh z) ⊆ {common i} := by
          intro z hz
          obtain ⟨hzG, hfr⟩ := mem_filter.mp hz
          obtain ⟨hit, hout⟩ := mem_sdiff.mp hfr
          rw [((mem_pointsOn_iff fam (src z) z).mp (srcZ z hzG)).2] at hit
          have hiU' : i ∈ H_set.biUnion D := sites.symm ▸ hiU
          obtain ⟨g, hgH, hig⟩ := mem_biUnion.mp hiU'
          have h := gamma_eq_primitiveScalarAt_of_pairEquation a b (src z) g hab
            (col _ (srcH z hzG)) (col g hgH)
            (transverse_of_mem_fullAgreement_mem_targetCore_not_mem_sourceCore
              dom (u 0) (u 1) (src z) g z hit hig hout)
            (pairEquation_of_mem_fullAgreement_of_mem_jointCore
              dom (u 0) (u 1) (src z) g z hit hig)
          exact mem_singleton.mpr h
        have hc1 := (card_le_card hsub_c).trans_eq (card_singleton _)
        have hnUG : i ∉ U_cores ∩ Z_G := fun h => hiG (mem_inter.mp h).2
        have hnUcG : i ∉ U_coresᶜ ∩ Z_G := fun h => hiG (mem_inter.mp h).2
        simp only [hnUG, hnUcG, hiU, ↓reduceIte]
        omega
    · by_cases hiG : i ∈ Z_G
      · have hsub_k : fam.G.filter (fun z => i ∈ fresh z) ⊆ {key a i} := by
          intro z hz
          obtain ⟨hzG, hfr⟩ := mem_filter.mp hz
          obtain ⟨hit, hout⟩ := mem_sdiff.mp hfr
          rw [((mem_pointsOn_iff fam (src z) z).mp (srcZ z hzG)).2] at hit
          have hh := (mem_filter.mp hit).2
          simp only [eval_add, eval_mul, eval_C] at hh
          have hd : (src z).2.eval (dom i) - u 1 i ≠ 0 := by
            intro he
            have he' := sub_eq_zero.mp he
            apply hout
            rw [he'] at hh
            exact mem_filter.mpr ⟨mem_univ _, add_right_cancel hh, he'⟩
          have eqk : key (src z) i = z := ((eq_div_iff hd).mpr (by linear_combination hh)).symm
          obtain ⟨e1, e2⟩ := head_eq_at_G (srcH z hzG) hiG
          have ksame : key (src z) i = key a i := by dsimp [key]; rw [e1, e2]
          exact mem_singleton.mpr (eqk.symm.trans ksame)
        have hc1 := (card_le_card hsub_k).trans_eq (card_singleton _)
        have hnUG : i ∉ U_cores ∩ Z_G := fun h => hiU (mem_inter.mp h).1
        have hUcG : i ∈ U_coresᶜ ∩ Z_G := mem_inter.mpr ⟨mem_compl.mpr hiU, hiG⟩
        simp only [hnUG, hUcG, hiU, ↓reduceIte]
        omega
      · have hsub_H : fam.G.filter (fun z => i ∈ fresh z) ⊆ H_set.image (fun h => key h i) := by
          intro z hz
          obtain ⟨hzG, hfr⟩ := mem_filter.mp hz
          obtain ⟨hit, hout⟩ := mem_sdiff.mp hfr
          rw [((mem_pointsOn_iff fam (src z) z).mp (srcZ z hzG)).2] at hit
          have hh := (mem_filter.mp hit).2
          simp only [eval_add, eval_mul, eval_C] at hh
          have hd : (src z).2.eval (dom i) - u 1 i ≠ 0 := by
            intro he
            have he' := sub_eq_zero.mp he
            apply hout
            rw [he'] at hh
            exact mem_filter.mpr ⟨mem_univ _, add_right_cancel hh, he'⟩
          have eqk : key (src z) i = z := ((eq_div_iff hd).mpr (by linear_combination hh)).symm
          exact mem_image.mpr ⟨src z, srcH z hzG, eqk⟩
        have hc3 := (card_le_card hsub_H).trans (card_image_le.trans_eq eq3)
        have hnUG : i ∉ U_cores ∩ Z_G := fun h => hiG (mem_inter.mp h).2
        have hnUcG : i ∉ U_coresᶜ ∩ Z_G := fun h => hiG (mem_inter.mp h).2
        simp only [hnUG, hnUcG, hiU, ↓reduceIte]
        omega
  have hind (S : Finset I) : (∑ i : I, if i ∈ S then 1 else 0) = S.card := by simp
  have sum_fresh : fam.G.card + (U_cores ∩ Z_G).card + 2 * (U_coresᶜ ∩ Z_G).card ≤
      U_cores.card + 3 * U_coresᶜ.card := by
    have hlow : fam.G.card ≤ ∑ z ∈ fam.G, (fresh z).card := by
      simpa using sum_le_sum (fun z hz => hfresh_pos z hz)
    have hsum := sum_le_sum (s := (univ : Finset I)) (fun i _ => site_fresh_bound i)
    simp only [sum_add_distrib, ← mul_sum, hind] at hsum
    have hrhs : (∑ i : I, if i ∈ U_cores then 1 else 3) = U_cores.card + 3 * U_coresᶜ.card := by
      rw [sum_ite]
      simp [Finset.filter_not, compl_eq_univ_sdiff, mul_comm]
    rw [← swap, hrhs] at hsum
    omega
  have sub_ab := core_intersection_subset_factor_sub_roots dom (u 0) (u 1) a b b a P 0 hab
    p₁ p₂ (by simp) (by simp)
  have sub_ac := core_intersection_subset_factor_sub_roots dom (u 0) (u 1) a b c a Q 0 hab
    q₁ q₂ (by simp) (by simp)
  have sub_bc := core_intersection_subset_factor_sub_roots dom (u 0) (u 1) a b b c P Q hab
    p₁ p₂ q₁ q₂
  have site_core_bound (i : I) :
      (if i ∈ D a ∩ D b then 1 else 0) + (if i ∈ D a ∩ D c then 1 else 0) +
        (if i ∈ D b ∩ D c then 1 else 0) ≤
      (if i ∈ D a ∩ D b ∩ D c then 1 else 0) + 2 * (if i ∈ U_cores ∩ Z_G then 1 else 0) +
        (if i ∈ Z_P' then 1 else 0) + (if i ∈ Z_Q' then 1 else 0) +
        (if i ∈ Z_PQ' then 1 else 0) := by
    by_cases hiG : i ∈ Z_G
    · by_cases hiU : i ∈ U_cores
      · have hia : i ∈ D a := by
          rcases mem_union.mp hiU with h12 | h3
          · rcases mem_union.mp h12 with h1 | h2
            · exact h1
            · exact (core_iff_at_G (by simp [H_set]) hiG).mp h2
          · exact (core_iff_at_G (by simp [H_set]) hiG).mp h3
        have hib : i ∈ D b := (core_iff_at_G (by simp [H_set]) hiG).mpr hia
        have hic : i ∈ D c := (core_iff_at_G (by simp [H_set]) hiG).mpr hia
        have h3 : i ∈ D a ∩ D b ∩ D c := mem_inter.mpr ⟨mem_inter.mpr ⟨hia, hib⟩, hic⟩
        have hUG : i ∈ U_cores ∩ Z_G := mem_inter.mpr ⟨hiU, hiG⟩
        simp only [h3, hUG, ↓reduceIte]
        have b1 : (if i ∈ D a ∩ D b then 1 else 0) ≤ 1 := by split_ifs <;> decide
        have b2 : (if i ∈ D a ∩ D c then 1 else 0) ≤ 1 := by split_ifs <;> decide
        have b3 : (if i ∈ D b ∩ D c then 1 else 0) ≤ 1 := by split_ifs <;> decide
        omega
      · have hnab : i ∉ D a ∩ D b := fun h =>
          hiU (mem_union_left _ (mem_union_left _ (mem_inter.mp h).1))
        have hnac : i ∉ D a ∩ D c := fun h =>
          hiU (mem_union_left _ (mem_union_left _ (mem_inter.mp h).1))
        have hnbc : i ∉ D b ∩ D c := fun h =>
          hiU (mem_union_left _ (mem_union_right _ (mem_inter.mp h).1))
        simp only [hnab, hnac, hnbc, ↓reduceIte, add_zero]
        exact Nat.zero_le _
    · have hG_nz : G₀.eval (dom i) ≠ 0 := fun h => hiG (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hab_imp : (if i ∈ D a ∩ D b then 1 else 0) ≤ (if i ∈ Z_P' then 1 else 0) := by
        by_cases h1 : i ∈ D a ∩ D b
        · have hp0 : P.eval (dom i) = 0 := by
            simpa [sub_zero] using (mem_filter.mp (sub_ab (inter_comm (D a) (D b) ▸ h1))).2
          rw [hPG, eval_mul] at hp0
          have h2 : i ∈ Z_P' :=
            mem_filter.mpr ⟨mem_univ _, (mul_eq_zero.mp hp0).resolve_left hG_nz⟩
          simp [h1, h2]
        · simp [h1]
      have hac_imp : (if i ∈ D a ∩ D c then 1 else 0) ≤ (if i ∈ Z_Q' then 1 else 0) := by
        by_cases h1 : i ∈ D a ∩ D c
        · have hq0 : Q.eval (dom i) = 0 := by
            simpa [sub_zero] using (mem_filter.mp (sub_ac (inter_comm (D a) (D c) ▸ h1))).2
          rw [hQG, eval_mul] at hq0
          have h2 : i ∈ Z_Q' :=
            mem_filter.mpr ⟨mem_univ _, (mul_eq_zero.mp hq0).resolve_left hG_nz⟩
          simp [h1, h2]
        · simp [h1]
      have hbc_imp : (if i ∈ D b ∩ D c then 1 else 0) ≤ (if i ∈ Z_PQ' then 1 else 0) := by
        by_cases h1 : i ∈ D b ∩ D c
        · have hpq0 : (P - Q).eval (dom i) = 0 := (mem_filter.mp (sub_bc h1)).2
          have hdiff : P - Q = G₀ * (P' - Q') := by rw [hPG, hQG, mul_sub]
          rw [hdiff, eval_mul] at hpq0
          have h2 : i ∈ Z_PQ' :=
            mem_filter.mpr ⟨mem_univ _, (mul_eq_zero.mp hpq0).resolve_left hG_nz⟩
          simp [h1, h2]
        · simp [h1]
      omega
  have sum_cores : (D a ∩ D b).card + (D a ∩ D c).card + (D b ∩ D c).card ≤
      (D a ∩ D b ∩ D c).card + 2 * (U_cores ∩ Z_G).card +
        Z_P'.card + Z_Q'.card + Z_PQ'.card := by
    have hsum := sum_le_sum (s := (univ : Finset I)) (fun i _ => site_core_bound i)
    simpa only [sum_add_distrib, ← mul_sum, hind] using hsum
  have ex := P1RateQuarterCommonFactorOneStepNoGo.card_three_union_add_pair_inters_eq
    (D a) (D b) (D c)
  change U_cores.card + (D a ∩ D b).card + (D a ∩ D c).card + (D b ∩ D c).card =
    (D a).card + (D b).card + (D c).card + (D a ∩ D b ∩ D c).card at ex
  have full_U := card_compl_add_card U_cores
  rw [hn] at full_U
  have part_ZG : (U_cores ∩ Z_G).card + (U_coresᶜ ∩ Z_G).card = Z_G.card := by
    rw [← hind, ← hind, ← hind, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hU : i ∈ U_cores <;> by_cases hZ : i ∈ Z_G <;> simp [hU, hZ]
  change t - 1 ≤ (D a).card at hDa
  change t - 1 ≤ (D b).card at hDb
  change t - 1 ≤ (D c).card at hDc
  refine ⟨P', Q', hP', hQ', hPQ', hcop, s_dir, hs1, ?_, ?_⟩
  · omega
  · dsimp only [Z_P', Z_Q', Z_PQ'] at sum_cores
    omega

/-! ## Converse padding construction and exact equivalences across `12,423,466` steps -/

private theorem rootBucket_zero_pair {F : Type} [Field F] [DecidableEq F] :
    ThreeHeadRootScore.rootBucket (0 : F) 0 = 3 := by
  simp [ThreeHeadRootScore.rootBucket]

private theorem rootBucket_mul {F : Type} [Field F] [DecidableEq F] {g p q : F} (hg : g ≠ 0) :
    ThreeHeadRootScore.rootBucket (g * p) (g * q) = ThreeHeadRootScore.rootBucket p q := by
  unfold ThreeHeadRootScore.rootBucket
  simp [mul_eq_zero, hg, mul_right_inj' hg]

private theorem rootBucket_coprime_iff {F : Type} [Field F] [DecidableEq F] {p q : F}
    (hno : ¬ (p = 0 ∧ q = 0)) :
    (ThreeHeadRootScore.rootBucket p q = 0 ↔ p - q = 0) ∧
    (ThreeHeadRootScore.rootBucket p q = 1 ↔ q = 0) ∧
    (ThreeHeadRootScore.rootBucket p q = 2 ↔ p = 0) ∧
    (ThreeHeadRootScore.rootBucket p q ≠ 3) ∧
    (ThreeHeadRootScore.rootBucket p q = 4 ↔ ¬ (p = 0 ∨ q = 0 ∨ p - q = 0)) := by
  unfold ThreeHeadRootScore.rootBucket
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> by_cases hpq : p = q <;>
    simp_all [sub_eq_zero]

/-- Any witness to `HasQuarterRootScore dom (805,306,361 - 6j)` produces an MCA bad-scalar mass
at least `1,073,741,825 / |F|` at `447,392,428 + j` errors. -/
theorem mass_ge_of_hasRootScore {F I : Type} [Field F] [Fintype F]
    [Fintype I] [Nonempty I] (dom : I ↪ F)
    (hn : Fintype.card I = 1073741824) {j : ℕ} (hj : j ≤ 12423465)
    (hq : (1073741826 + 6 * j) ^ 2 < Fintype.card F)
    (hscore : HasQuarterRootScore dom (805306361 - 6 * j)) :
    (1073741825 : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) (ReedSolomon.code dom 268435456 : Set (I → F))
        (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) := by
  classical
  obtain ⟨P', Q', hP', hQ', hPQ', hcop, hdP', hdQ', hsc⟩ := hscore
  let m' := max P'.natDegree Q'.natDegree
  let r := 268435454 - m'
  let Z_P' := univ.filter fun x : I => P'.eval (dom x) = 0
  let Z_Q' := univ.filter fun x : I => Q'.eval (dom x) = 0
  let Z_PQ' := univ.filter fun x : I => (P' - Q').eval (dom x) = 0
  let a := Z_PQ'.card
  let b := Z_Q'.card
  let c := Z_P'.card
  have hno_both (x : I) : ¬ (P'.eval (dom x) = 0 ∧ Q'.eval (dom x) = 0) := by
    rcases hcop with ⟨u_c, v_c, huv⟩
    rintro ⟨hp0, hq0⟩
    have hev := congrArg (eval (dom x)) huv
    simp [hp0, hq0] at hev
  have disj_PQ : Disjoint Z_P' Z_Q' := disjoint_left.mpr fun x hp hq =>
    hno_both x ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
  have disj_PPQ : Disjoint Z_P' Z_PQ' := disjoint_left.mpr fun x hp hpq => by
    have hp0 := (mem_filter.mp hp).2
    have hpq0 := (mem_filter.mp hpq).2
    rw [eval_sub, hp0, zero_sub, neg_eq_zero] at hpq0
    exact hno_both x ⟨hp0, hpq0⟩
  have disj_QPQ : Disjoint Z_Q' Z_PQ' := disjoint_left.mpr fun x hq hpq => by
    have hq0 := (mem_filter.mp hq).2
    have hpq0 := (mem_filter.mp hpq).2
    rw [eval_sub, hq0, sub_zero] at hpq0
    exact hno_both x ⟨hpq0, hq0⟩
  let all_roots := Z_P' ∪ Z_Q' ∪ Z_PQ'
  have hall_card : all_roots.card = c + b + a := by
    dsimp [all_roots, a, b, c]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disj_PPQ, disj_QPQ⟩),
      card_union_of_disjoint disj_PQ]
  have hc_le : c ≤ m' := (ArkLib.CS25.card_domain_roots_le dom P' hP').trans (le_max_left ..)
  have hb_le : b ≤ m' := (ArkLib.CS25.card_domain_roots_le dom Q' hQ').trans (le_max_right ..)
  have ha_le : a ≤ m' :=
    (ArkLib.CS25.card_domain_roots_le dom (P' - Q') (sub_ne_zero.mpr hPQ')).trans
      (natDegree_sub_le P' Q')
  let rest := univ \ all_roots
  have hrest_card : rest.card = 1073741824 - (c + b + a) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hn, hall_card]
  obtain ⟨T_r, hTr_sub, hTr_card⟩ := exists_subset_card_eq (s := rest) (n := r) (by omega)
  let G_pad : F[X] := ∏ y ∈ T_r, (Polynomial.X - C (dom y))
  let P := G_pad * P'
  let Q := G_pad * Q'
  have hG_deg : G_pad.natDegree ≤ r := by
    apply (natDegree_prod_le T_r (fun y => Polynomial.X - C (dom y))).trans
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, hTr_card, le_refl]
  have hdP_pad : 1 + P.natDegree < 268435456 := by
    have hmul := (natDegree_mul_le (p := G_pad) (q := P')).trans
      (Nat.add_le_add hG_deg (le_max_left P'.natDegree Q'.natDegree))
    dsimp only [P, r, m'] at hmul ⊢
    omega
  have hdQ_pad : 1 + Q.natDegree < 268435456 := by
    have hmul := (natDegree_mul_le (p := G_pad) (q := Q')).trans
      (Nat.add_le_add hG_deg (le_max_right P'.natDegree Q'.natDegree))
    dsimp only [Q, r, m'] at hmul ⊢
    omega
  have hG_zero_iff (x : I) : G_pad.eval (dom x) = 0 ↔ x ∈ T_r := by
    simp [G_pad, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, dom.injective.eq_iff]
  have hTr_disj (x : I) (hx : x ∈ T_r) : x ∉ all_roots := (mem_sdiff.mp (hTr_sub hx)).2
  obtain ⟨p₀, p₁, p₂, h_holes, hC0, hC1, hC2, htot_n, hgt_n, hform⟩ :=
    ThreeHeadRootScore.allocation_formula 1073741824 (626349395 - j) a b c r
      (by omega) (by omega) (by omega)
      (by dsimp only [a, b, c, Z_P', Z_Q', Z_PQ', r, m'] at hsc ⊢; omega)
  have hbucket_counts (idx : Fin 5) :
      (univ.filter fun x =>
        ThreeHeadRootScore.rootBucket (P.eval (dom x)) (Q.eval (dom x)) = idx).card =
      (![a, b, c, r, p₀ + p₁ + p₂ + h_holes] : Fin 5 → ℕ) idx := by
    fin_cases idx
    · have hfilt : (univ.filter fun x =>
          ThreeHeadRootScore.rootBucket (P.eval (dom x)) (Q.eval (dom x)) = 0) = Z_PQ' := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Z_PQ', P, Q, eval_mul, eval_sub]
        by_cases hxT : x ∈ T_r
        · have hg0 := (hG_zero_iff x).mpr hxT
          have hnot : x ∉ Z_PQ' := fun hm => hTr_disj x hxT (mem_union_right _ hm)
          simp only [Z_PQ', mem_filter, mem_univ, true_and, eval_sub] at hnot
          rw [hg0, zero_mul, zero_mul, rootBucket_zero_pair]
          exact ⟨fun h => by exfalso; revert h; decide, fun h => (hnot h).elim⟩
        · have hgnz : G_pad.eval (dom x) ≠ 0 := fun h => hxT ((hG_zero_iff x).mp h)
          rw [rootBucket_mul hgnz]
          exact (rootBucket_coprime_iff (hno_both x)).1
      simp [hfilt, a]
    · have hfilt : (univ.filter fun x =>
          ThreeHeadRootScore.rootBucket (P.eval (dom x)) (Q.eval (dom x)) = 1) = Z_Q' := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Z_Q', P, Q, eval_mul]
        by_cases hxT : x ∈ T_r
        · have hg0 := (hG_zero_iff x).mpr hxT
          have hnot : x ∉ Z_Q' := fun hm =>
            hTr_disj x hxT (mem_union_left _ (mem_union_right _ hm))
          simp only [Z_Q', mem_filter, mem_univ, true_and] at hnot
          rw [hg0, zero_mul, zero_mul, rootBucket_zero_pair]
          exact ⟨fun h => by exfalso; revert h; decide, fun h => (hnot h).elim⟩
        · have hgnz : G_pad.eval (dom x) ≠ 0 := fun h => hxT ((hG_zero_iff x).mp h)
          rw [rootBucket_mul hgnz]
          exact (rootBucket_coprime_iff (hno_both x)).2.1
      simp [hfilt, b]
    · have hfilt : (univ.filter fun x =>
          ThreeHeadRootScore.rootBucket (P.eval (dom x)) (Q.eval (dom x)) = 2) = Z_P' := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Z_P', P, Q, eval_mul]
        by_cases hxT : x ∈ T_r
        · have hg0 := (hG_zero_iff x).mpr hxT
          have hnot : x ∉ Z_P' := fun hm =>
            hTr_disj x hxT (mem_union_left _ (mem_union_left _ hm))
          simp only [Z_P', mem_filter, mem_univ, true_and] at hnot
          rw [hg0, zero_mul, zero_mul, rootBucket_zero_pair]
          exact ⟨fun h => by exfalso; revert h; decide, fun h => (hnot h).elim⟩
        · have hgnz : G_pad.eval (dom x) ≠ 0 := fun h => hxT ((hG_zero_iff x).mp h)
          rw [rootBucket_mul hgnz]
          exact (rootBucket_coprime_iff (hno_both x)).2.2.1
      simp [hfilt, c]
    · have hfilt : (univ.filter fun x =>
          ThreeHeadRootScore.rootBucket (P.eval (dom x)) (Q.eval (dom x)) = 3) = T_r := by
        ext x
        simp only [mem_filter, mem_univ, true_and, P, Q, eval_mul]
        by_cases hxT : x ∈ T_r
        · have hg0 := (hG_zero_iff x).mpr hxT
          rw [hg0, zero_mul, zero_mul, rootBucket_zero_pair]
          simp [hxT]
        · have hgnz : G_pad.eval (dom x) ≠ 0 := fun h => hxT ((hG_zero_iff x).mp h)
          rw [rootBucket_mul hgnz]
          exact ⟨fun h => ((rootBucket_coprime_iff (hno_both x)).2.2.2.1 h).elim,
            fun h => (hxT h).elim⟩
      simp [hfilt, hTr_card]
    · have hfilt : (univ.filter fun x =>
          ThreeHeadRootScore.rootBucket (P.eval (dom x)) (Q.eval (dom x)) = 4) = rest \ T_r := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, rest, all_roots, mem_union,
          Z_P', Z_Q', Z_PQ', P, Q, eval_mul, eval_sub]
        by_cases hxT : x ∈ T_r
        · have hg0 := (hG_zero_iff x).mpr hxT
          rw [hg0, zero_mul, zero_mul, rootBucket_zero_pair]
          exact ⟨fun h => by exfalso; revert h; decide, fun h => (h.2 hxT).elim⟩
        · have hgnz : G_pad.eval (dom x) ≠ 0 := fun h => hxT ((hG_zero_iff x).mp h)
          rw [rootBucket_mul hgnz, (rootBucket_coprime_iff (hno_both x)).2.2.2.2]
          simp [hxT, or_assoc]
      have hcard4 : (rest \ T_r).card = p₀ + p₁ + p₂ + h_holes := by
        rw [card_sdiff_of_subset hTr_sub, hrest_card, hTr_card]
        omega
      simp [hfilt, hcard4]
  have hM_le : a + b + c + p₀ + p₁ + p₂ + 3 * h_holes ≤ 1073741826 + 6 * j := by omega
  have hprof := ThreeHeadRootScore.mass_of_root_profile dom 268435456
    (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) P Q a b c r p₀ p₁ p₂ h_holes (626349395 - j)
    hbucket_counts (by omega) (by
      rw [hn]
      change (1 - ((447392428 + j : ℕ) : ℝ≥0) / 1073741824) * 1073741824 ≤
        ((626349395 - j + 1 : ℕ) : ℝ≥0)
      rw [tsub_mul, one_mul, div_mul_cancel₀ _ (by norm_num), tsub_le_iff_right]
      exact_mod_cast (show 1073741824 ≤ (626349395 - j) + 1 + (447392428 + j) by omega))
    hdP_pad hdQ_pad hC0 hC1 hC2
    (lt_trans (by nlinarith [Nat.zero_le j] : 4 < (1073741826 + 6 * j) ^ 2) hq)
    ((Nat.pow_le_pow_left hM_le 2).trans_lt hq)
  exact (ENNReal.div_le_div_right (by exact_mod_cast (show 1073741825 ≤
    a + b + c + p₀ + p₁ + p₂ + 3 * h_holes by omega)) _).trans hprof

private theorem ceiling_quarter_step {I : Type} [Fintype I] (hn : Fintype.card I = 1073741824)
    {j : ℕ} (hj : j ≤ 12423465) :
    ⌈(1 - (((447392428 + j : ℕ) : ℝ≥0) / 1073741824)) * (Fintype.card I : ℝ≥0)⌉₊ =
      626349396 - j := by
  rw [hn]
  change ⌈(1 - ((447392428 + j : ℕ) : ℝ≥0) / ((1073741824 : ℕ) : ℝ≥0)) *
    ((1073741824 : ℕ) : ℝ≥0)⌉₊ = 626349396 - j
  rw [tsub_mul, one_mul, div_mul_cancel₀ _ (by norm_num), ← Nat.cast_tsub, Nat.ceil_natCast]
  omega

/-- **Unconditional translated split-pencil criterion across `12,423,466` steps.**
For every `0 ≤ j ≤ 12,423,465`, exceeding `(2^30 + 6j) / |F|` at `447,392,428 + j` errors is
equivalent to `splitPencil dom`, and when `splitPencil dom` holds the exact worst-case MCA mass is
`(2^30 + 2 + 6j) / |F|`. -/
theorem translated_splitPencil_iff {F I : Type} [Field F] [Fintype F] [Fintype I] [Nonempty I]
    {p : ℕ} [CharP F p] (hp : 468 < p) (dom : I ↪ F)
    (hn : Fintype.card I = 1073741824) {j : ℕ} (hj : j ≤ 12423465)
    (hq : (1073741826 + 6 * j) ^ 2 < Fintype.card F) (width : ℕ) [NeZero width] :
    let mass := epsMCA (F := F) ((ReedSolomon.code dom 268435456 : Set (I → F)) ^⋈ (Fin width))
      (((447392428 + j : ℕ) : ℝ≥0) / 1073741824)
    (((1073741824 + 6 * j : ℕ) : ℝ≥0∞) / Fintype.card F < mass ↔ splitPencil dom) ∧
      (splitPencil dom → mass = ((1073741826 + 6 * j : ℕ) : ℝ≥0∞) / Fintype.card F) ∧
      mass ≤ ((1073741826 + 6 * j : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  dsimp only
  rw [epsMCA_interleaved_eq]
  have hbig (hs : splitPencil dom) :
      ((1073741826 + 6 * j : ℕ) : ℝ≥0∞) / Fintype.card F ≤
        epsMCA (F := F) (ReedSolomon.code dom 268435456 : Set (I → F))
          (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) := by
    obtain ⟨P, Q, dp, dq, zp, zq, ze, dis⟩ := hs
    exact QuarterSuccessorSplitPencil.mass_interval_of_split_polynomials dom hn j (by omega) hq
      P Q dp dq zp zq ze dis
  have hupper_no (no : ¬ splitPencil dom) :
      epsMCA (F := F) (ReedSolomon.code dom 268435456 : Set (I → F))
        (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) ≤
        ((1073741824 + 6 * j : ℕ) : ℝ≥0∞) / Fintype.card F := by
    apply epsMCA_le_of_badCount_le _ _ (1073741824 + 6 * j)
    intro u
    let fam := canonicalBadScalarRichPointFamily dom
      (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) u (by decide : 1 ≤ 268435456)
    change fam.G.card ≤ 1073741824 + 6 * j
    by_contra! hgt
    have ht := ceiling_quarter_step hn hj
    obtain ⟨a, b, c, hab, hac, hbc, valid, det, dir, cov, hDa, hDb, hDc⟩ :=
      three_collinear_cover_interval hp fam (e := 447392428 + j) (t := 626349396 - j)
        hn (by omega) (by omega) ht (by omega)
    obtain ⟨P', Q', hP', hQ', hPQ', hcop, s_dir, hs1, hsd_deg, hmaster⟩ :=
      three_head_root_score_bound fam hn a b c hab hac hbc
        (valid a (by simp)).1 (valid b (by simp)).1 (valid c (by simp)).1 det dir cov.le
        hDa hDb hDc
    apply no
    apply (hasQuarterRootScore_top_iff_splitPencil dom hn).mp
    exact ⟨P', Q', hP', hQ', hPQ', hcop,
      (le_max_left P'.natDegree Q'.natDegree).trans (by omega),
      (le_max_right P'.natDegree Q'.natDegree).trans (by omega), by omega⟩
  have hupper_all :
      epsMCA (F := F) (ReedSolomon.code dom 268435456 : Set (I → F))
        (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) ≤
        ((1073741826 + 6 * j : ℕ) : ℝ≥0∞) / Fintype.card F := by
    apply epsMCA_le_of_badCount_le _ _ (1073741826 + 6 * j)
    intro u
    let fam := canonicalBadScalarRichPointFamily dom
      (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) u (by decide : 1 ≤ 268435456)
    change fam.G.card ≤ 1073741826 + 6 * j
    by_contra! hgt
    have ht := ceiling_quarter_step hn hj
    obtain ⟨a, b, c, hab, hac, hbc, valid, det, dir, cov, hDa, hDb, hDc⟩ :=
      three_collinear_cover_interval hp fam (e := 447392428 + j) (t := 626349396 - j)
        hn (by omega) (by omega) ht (by omega)
    obtain ⟨P', Q', hP', hQ', hPQ', _, s_dir, hs1, hsd_deg, hmaster⟩ :=
      three_head_root_score_bound fam hn a b c hab hac hbc
        (valid a (by simp)).1 (valid b (by simp)).1 (valid c (by simp)).1 det dir cov.le
        hDa hDb hDc
    have rP := ArkLib.CS25.card_domain_roots_le dom P' hP'
    have rQ := ArkLib.CS25.card_domain_roots_le dom Q' hQ'
    have rPQ := (ArkLib.CS25.card_domain_roots_le dom (P' - Q') (sub_ne_zero.mpr hPQ')).trans
      (natDegree_sub_le P' Q')
    have hm1 := le_max_left P'.natDegree Q'.natDegree
    have hm2 := le_max_right P'.natDegree Q'.natDegree
    omega
  refine ⟨?_, fun hs => le_antisymm hupper_all (hbig hs), hupper_all⟩
  constructor
  · intro hm
    by_contra no
    exact hm.not_ge (hupper_no no)
  · intro hs
    apply lt_of_lt_of_le _ (hbig hs)
    apply (ENNReal.div_lt_div_iff_left _ _).2 (by exact_mod_cast (by omega : 1073741824 + 6 * j <
      1073741826 + 6 * j))
    · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F).ne'
    · exact ENNReal.natCast_ne_top _

/-- **Unconditional three-head root-score equivalence across `12,423,466` steps.**
For every `0 ≤ j ≤ 12,423,465`, exceeding the `2^30` bad-scalar budget at `447,392,428 + j`
errors is equivalent to `HasQuarterRootScore dom (805,306,361 - 6j)`. -/
theorem over_budget_iff_hasRootScore {F I : Type} [Field F] [Fintype F]
    [Fintype I] [Nonempty I] {p : ℕ} [CharP F p] (hp : 468 < p) (dom : I ↪ F)
    (hn : Fintype.card I = 1073741824) {j : ℕ} (hj : j ≤ 12423465)
    (hq : (1073741826 + 6 * j) ^ 2 < Fintype.card F) (width : ℕ) [NeZero width] :
    ((1073741824 : ℝ≥0∞) / Fintype.card F <
      epsMCA (F := F) ((ReedSolomon.code dom 268435456 : Set (I → F)) ^⋈ (Fin width))
        (((447392428 + j : ℕ) : ℝ≥0) / 1073741824)) ↔
      HasQuarterRootScore dom (805306361 - 6 * j) := by
  classical
  rw [epsMCA_interleaved_eq]
  constructor
  · intro hm
    by_contra no
    apply hm.not_ge
    apply epsMCA_le_of_badCount_le _ _ 1073741824
    intro u
    let fam := canonicalBadScalarRichPointFamily dom
      (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) u (by decide : 1 ≤ 268435456)
    change fam.G.card ≤ 1073741824
    by_contra! hgt
    have ht := ceiling_quarter_step hn hj
    obtain ⟨a, b, c, hab, hac, hbc, valid, det, dir, cov, hDa, hDb, hDc⟩ :=
      three_collinear_cover_interval hp fam (e := 447392428 + j) (t := 626349396 - j)
        hn (by omega) (by omega) ht hgt
    obtain ⟨P', Q', hP', hQ', hPQ', hcop, s_dir, hs1, hsd_deg, hmaster⟩ :=
      three_head_root_score_bound fam hn a b c hab hac hbc
        (valid a (by simp)).1 (valid b (by simp)).1 (valid c (by simp)).1 det dir cov.le
        hDa hDb hDc
    exact no ⟨P', Q', hP', hQ', hPQ', hcop,
      (le_max_left P'.natDegree Q'.natDegree).trans (by omega),
      (le_max_right P'.natDegree Q'.natDegree).trans (by omega), by omega⟩
  · intro hsc
    apply lt_of_lt_of_le _ (mass_ge_of_hasRootScore dom hn hj hq hsc)
    apply (ENNReal.div_lt_div_iff_left _ _).2 (by norm_num)
    · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F).ne'
    · exact ENNReal.natCast_ne_top _

/-! ## Direct specialization to the first designated prime (`P = 2^30 * (2^128 + 192) + 1`) -/

section FirstPrime

open ArkLib.ProximityGap.PrizeShapePrimeP30
open ArkLib.ProximityGap.KKH26 (evalCode)
open P1RateQuarterCanonicalCodeBridge P1RateQuarterScaleArithmetic
open PrizeShapeRateHalfBracket
  (predecessorRadius epsStar_coe_eq_natCast_inv
    latticeBoundary_le_mcaDeltaStar_of_predecessor_good natCast_div_le_inv_of_mul_le)

local instance : Fact P.Prime := ⟨prime_P⟩
local instance : NeZero N := ⟨by decide⟩

/-- On the literal first-prime rate-quarter code `evalCode g (2^30) (2^28 - 1)` at every positive
interleaving width and every `0 ≤ j ≤ 12,423,465`, operational safety at `(447,392,429 + j) / 2^30`
is equivalent to the absence of a degree-`≤ 268,435,454` coprime pair achieving root score
`805,306,361 - 6j`. -/
theorem firstPrime_mcaDeltaStar_ge_iff {j : ℕ} (hj : j ≤ 12423465) (width : ℕ) [NeZero width] :
    (((447392429 + j : ℕ) : ℝ≥0) / 1073741824 ≤
      mcaDeltaStar (F := ZMod P)
        ((evalCode g N (P1RateQuarterScaleArithmetic.k - 1)) ^⋈ (Fin width)) (epsStar : ℝ≥0∞)) ↔
      ¬ HasQuarterRootScore canonicalDomain (805306361 - 6 * j) := by
  have hc : evalCode g N (P1RateQuarterScaleArithmetic.k - 1) =
      (ReedSolomon.code canonicalDomain 268435456 : Set (Fin N → ZMod P)) :=
    evalCode_eq_canonicalCode
  have hfield : (1073741826 + 6 * j) ^ 2 < Fintype.card (ZMod P) := by
    rw [ZMod.card]
    have h1 : 1073741826 + 6 * j ≤ 1148282616 := by omega
    exact (Nat.pow_le_pow_left h1 2).trans_lt (by decide)
  rw [hc, mcaDeltaStar_interleaved_eq]
  constructor
  · intro hge hsc
    have hmass := mass_ge_of_hasRootScore canonicalDomain (Fintype.card_fin N) hj hfield hsc
    have hbad : (epsStar : ℝ≥0∞) <
        epsMCA (F := ZMod P) (ReedSolomon.code canonicalDomain 268435456 : Set (Fin N → ZMod P))
          (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) := by
      apply lt_of_lt_of_le _ hmass
      rw [ZMod.card, epsStar_coe_eq_natCast_inv]
      exact SeventeenThirtyTwoDeltaStarFloor.inv_natCast_lt_natCast_div
        (by decide) prime_P.pos (by decide : P < 2 ^ 128 * 1073741825)
    have hle := mcaDeltaStar_le_of_bad _ _ hbad
    have hlt : (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) <
        (((447392429 + j : ℕ) : ℝ≥0) / 1073741824) :=
      (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ≥0) < 1073741824)).mpr
        (by exact_mod_cast (by omega : 447392428 + j < 447392429 + j))
    exact (hle.trans_lt hlt).not_ge hge
  · intro hno
    have hiff := over_budget_iff_hasRootScore (p := P) (by decide : 468 < P)
      canonicalDomain (Fintype.card_fin N) hj hfield 1
    rw [epsMCA_interleaved_eq] at hiff
    have hle_n : epsMCA (F := ZMod P)
        (ReedSolomon.code canonicalDomain 268435456 : Set (Fin N → ZMod P))
        (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) ≤
        (1073741824 : ℝ≥0∞) / Fintype.card (ZMod P) :=
      not_lt.mp (mt hiff.mp hno)
    rw [ZMod.card] at hle_n
    have hprev : epsMCA (F := ZMod P)
        (ReedSolomon.code canonicalDomain 268435456 : Set (Fin N → ZMod P))
        (predecessorRadius N (447392429 + j)) ≤ (epsStar : ℝ≥0∞) := by
      have hpred : predecessorRadius N (447392429 + j) =
          (((447392428 + j : ℕ) : ℝ≥0) / 1073741824) := by
        unfold predecessorRadius
        rw [show 447392429 + j - 1 = 447392428 + j by omega]
        norm_num [N]
      rw [hpred, epsStar_coe_eq_natCast_inv]
      exact hle_n.trans (natCast_div_le_inv_of_mul_le (Q := 2 ^ 128) (by decide) prime_P.pos
        (by decide : 1073741824 * 2 ^ 128 ≤ P))
    have hlow := latticeBoundary_le_mcaDeltaStar_of_predecessor_good (n := N)
      (a := 447392429 + j) (by omega) (by dsimp [N]; omega)
      (ReedSolomon.code canonicalDomain 268435456 : Set (Fin N → ZMod P)) (epsStar : ℝ≥0∞) hprev
    have hN : (N : ℝ≥0) = 1073741824 := by norm_num [N]
    rwa [hN] at hlow

end FirstPrime

#print axioms cubic_budget_pos
#print axioms cubic_nonlinear_population
#print axioms cubic_linear_secant
#print axioms cubic_primitive_surface
#print axioms three_collinear_cover_interval
#print axioms hasQuarterRootScore_top_iff_splitPencil
#print axioms three_head_root_score_bound
#print axioms mass_ge_of_hasRootScore
#print axioms translated_splitPencil_iff
#print axioms over_budget_iff_hasRootScore
#print axioms firstPrime_mcaDeltaStar_ge_iff

end ArkLib.ProximityGap.Frontier.CarbonMCAP1QuarterCubicInterval
