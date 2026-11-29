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
import ArkLib.Research.ProximityGap.Frontier.TerminalCollinearHeadCount
import ArkLib.Research.ProximityGap.Frontier.HalfRatePopulationCover
import ArkLib.Research.ProximityGap.Frontier.HalfSuccessorPuncturedList

/-! # Piecewise-chord quartic capacity at half rate across 17,605,043 steps

`HalfRateUnrestrictedJetBudget` and `HalfRatePopulationCover` applied a single discrete tangent
chord `r ∈ {b - 1, b}` across `[b * d, 3 * t - 1]`, hitting the `(5 / 19) * n` ceiling at
`b = 4, w = 4 * d` and stopping at `282,513,456` errors. Meanwhile, `HalfSuccessorFourHeadCover`
and `HalfSuccessorPuncturedList` covered only the single step `268,435,457`.

This module splits the quartic weight interval `[4 * d, 3 * t₀ - 1]` at `w_mid = 2,195,998,218`
for a unified scalar-regular triple-jet quartic surface (`s_surf = 800`, `v_surf = 4`, `r_surf = 3`)
at `e₀ = 286,040,499` (`t₀ = 787,701,325`, `p > 6,404`). Choosing `μ = 288`, for which
`6 * 288 + 1 = 1729 = 7 * 13 * 19`, makes all three consecutive tangent chords (`r₀ = 1, 2, 3`)
exact over `ℤ` with denominator `1`.

Main results:
* `quartic_family_cap` and `second_prime_floor_upgrade`: every received pair at up to `286,040,499`
  half-rate errors (`p > 6,404`) has at most `1,144,162,000` bad scalars. On the second designated
  prime this gives `286,040,500 / 2^30 ≤ mcaDeltaStar` at every positive interleaving width,
  `+3,527,043` Hamming steps above `HalfRatePopulationCover.second_prime_floor`. It is not the best
  kernel-checked floor there: `SecondPrimeRatesAssembly.second_prime_three_rates` applied to
  `LogarithmicComponentCap.logarithmic_component_cap` gives `306,780,001 / 2^30` (that route needs
  characteristic above `386,548,759,260`; this one needs only `p > 6,404`).
* `four_collinear_cover_interval`: across all `17,605,043` error counts
  `268,435,457 ≤ e ≤ 286,040,499`, any received stack exceeding `2^30` bad scalars is covered with
  zero exceptions by four distinct collinear affine heads of core size `≥ t - 1` and nonconstant
  primitive direction, yielding a punctured four-word list of agreement `≥ t - 1`. This is a
  necessary condition for an over-budget stack; no converse is proved here.
* `four_head_coincidence_score_bound` and `four_head_min_reduced_degree`: gcd reduction of the
  four-head factor tuple yields four distinct polynomials `(0, P'_1, P'_2, P'_3)` with no common
  root satisfying the exact coincidence-multiplicity inequality
  `fam.G.card + 12*(t - 1) + 8*m' + 8*s_dir ≤ 4*n + 8*d + 3 * ∑ x, fiberExcess dom P' x`,
  forcing reduced degree `m' ≥ 193,622,312` throughout `[268,435,457, 286,040,499]`.
-/

set_option autoImplicit false

noncomputable section

namespace ArkLib.ProximityGap.Frontier.CarbonMCAP1HalfQuarticInterval

open Polynomial Finset Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open SecondPrimeQuarticInterpolation SecondPrimeCoordinateWeight
open HalfSuccessorJetInterpolation HalfRateUnrestrictedJetBudget
open IntrinsicCubicPopulation (originalOrder)
open HalfPredecessorBadEventRichPointBridge HalfPredecessorSecantLines
open HalfPredecessorLineCoreGeometry HalfPredecessorRateQuarterDeterminantCollapse
open HalfPredecessorRateQuarterDeterminantMultiplicity HalfPredecessorRateQuarterPrimitiveDirection
open HalfPredecessorRateQuarterCollapsedClusterInjection
open scoped NNReal ENNReal

/-! ## Taxicab-CRT (`μ = 288`) piecewise-chord unrestricted quartic budget -/

private abbrev n : ℕ := 1073741824
private abbrev d : ℕ := 536870911
private abbrev t₀ : ℕ := 787701325
private abbrev m : ℕ := 800
private abbrev μ : ℕ := 288
private abbrev s : ℕ := 245000000
private abbrev J : ℕ := 422
private abbrev U : ℕ := μ * t₀
private abbrev A : ℕ := μ * (μ + 1) / 2
private abbrev B : ℕ := s + 1 - m
private abbrev wMid : ℤ := 2195998218

/-- Six times the auxiliary jet dimension surplus along a denominator-1 site chord
`(slope, intercept)` at `μ = 288`. -/
def chordBudget (slope intercept b w : ℤ) : ℤ :=
  6 * cap (s : ℤ) (d : ℤ) (U : ℤ) (J + 1) -
    6 * cap ((s : ℤ) - b) (d : ℤ) ((U : ℤ) - w) (J + 1) -
    6 * ((n : ℤ) * (m * A) +
      (B : ℤ) * (slope * ((6 * b - 2) * w - 3 * b ^ 2 * (d : ℤ)) + intercept * (n : ℤ)))

private theorem chordBudget_pos_of_endpoints {slope intercept b lo hi w : ℤ}
    (hbs : b ≤ 4) (hlt : lo < hi) (hl : lo ≤ w) (hr : w ≤ hi)
    (hlo : 0 < chordBudget slope intercept b lo)
    (hhi : 0 < chordBudget slope intercept b hi) :
    0 < chordBudget slope intercept b w := by
  have hL : 0 ≤ w - lo := sub_nonneg.mpr hl
  have hR : 0 ≤ hi - w := sub_nonneg.mpr hr
  have ch := capacity_chord ((s : ℤ) - b) (d : ℤ) (U : ℤ) lo hi w (J + 1)
    (by dsimp [s, J]; omega) hl hr
  have hs : (hi - w) * chordBudget slope intercept b lo +
      (w - lo) * chordBudget slope intercept b hi ≤
      (hi - lo) * chordBudget slope intercept b w := by
    unfold chordBudget
    linear_combination 6 * ch
  have h1 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ chordBudget slope intercept b lo by omega) hR
  have h2 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ chordBudget slope intercept b hi by omega) hL
  have hpos : 0 < (hi - lo) * chordBudget slope intercept b w := by linarith only [h1, h2, hs, hlt]
  exact (mul_pos_iff_of_pos_left (sub_pos.mpr hlt)).mp hpos

private theorem positive_piecewise_endpoints :
    0 < chordBudget 41 247 2 (2 * (d : ℤ)) ∧
    0 < chordBudget 41 247 2 (3 * (t₀ : ℤ) - 1) ∧
    0 < chordBudget 22 399 3 (3 * (d : ℤ)) ∧
    0 < chordBudget 22 399 3 (3 * (t₀ : ℤ) - 1) ∧
    0 < chordBudget 22 399 4 (4 * (d : ℤ)) ∧
    0 < chordBudget 22 399 4 wMid ∧
    0 < chordBudget 15 546 4 wMid ∧
    0 < chordBudget 15 546 4 (3 * (t₀ : ℤ) - 1) := by
  have h423 := six_cap (s : ℤ) (d : ℤ) (U : ℤ) 423 423 (le_refl _) (by norm_num [d])
    (by norm_num [d, U, μ, t₀]) (by norm_num [d, U, μ, t₀])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold chordBudget <;> rw [h423]
  · rw [six_cap _ _ _ 421 423 (by decide) (by norm_num [d])
      (by norm_num [s, d, U, μ, t₀]) (by norm_num [s, d, U, μ, t₀])]
    norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B]
  · rw [six_cap _ _ _ 419 423 (by decide) (by norm_num [d])
      (by norm_num [s, d, U, μ, t₀]) (by norm_num [s, d, U, μ, t₀])]
    norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B]
  · rw [six_cap _ _ _ 420 423 (by decide) (by norm_num [d])
      (by norm_num [s, d, U, μ, t₀]) (by norm_num [s, d, U, μ, t₀])]
    norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B]
  · rw [six_cap _ _ _ 419 423 (by decide) (by norm_num [d])
      (by norm_num [s, d, U, μ, t₀]) (by norm_num [s, d, U, μ, t₀])]
    norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B]
  · rw [six_cap _ _ _ 419 423 (by decide) (by norm_num [d])
      (by norm_num [s, d, U, μ, t₀]) (by norm_num [s, d, U, μ, t₀])]
    norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B]
  · rw [six_cap _ _ _ 419 423 (by decide) (by norm_num [d])
      (by norm_num [s, d, U, μ, t₀, wMid]) (by norm_num [s, d, U, μ, t₀, wMid])]
    norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B, wMid]
  · rw [six_cap _ _ _ 419 423 (by decide) (by norm_num [d])
      (by norm_num [s, d, U, μ, t₀, wMid]) (by norm_num [s, d, U, μ, t₀, wMid])]
    norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B, wMid]
  · rw [six_cap _ _ _ 419 423 (by decide) (by norm_num [d])
      (by norm_num [s, d, U, μ, t₀]) (by norm_num [s, d, U, μ, t₀])]
    norm_num [closed, s, d, U, μ, t₀, J, m, n, A, B]

private def kernelCost (r : ℕ) : ℕ := ((μ - r) * (μ - r + 1) / 2) * B
private def charge (r : ℕ) : ℕ := r * (3 * r - 2)

private theorem quartic_strict_count {I : Type*} [Fintype I] (r : I → ℕ) (b W : ℕ)
    (hb : 2 ≤ b) (hb' : b ≤ 4) (hn : Fintype.card I = n)
    (hs : ∀ i, r i ≤ b) (hl : b * d ≤ W) (hu : W ≤ 3 * t₀ - 1)
    (hc : (∑ i, r i * (3 * r i - 2)) + 3 * b ^ 2 * d ≤ (6 * b - 2) * W) :
    n * (A * (s + 1)) + Fintype.card (Monomials (s - b) J d (U - W)) <
      Fintype.card (Monomials s J d U) + ∑ i, ((μ - r i) * (μ - r i + 1) / 2) * B := by
  classical
  have cap₁ := _root_.ProximityGap.HalfRateJetCapacity.cast_monomials s J d U (by decide)
  have cap₂ := _root_.ProximityGap.HalfRateJetCapacity.cast_monomials (s - b) J d (U - W)
    (by dsimp [s, J]; omega)
  have hWU : W ≤ U := by dsimp [U, μ, t₀] at *; omega
  rw [Nat.cast_sub hWU, Nat.cast_sub (by dsimp [s]; omega)] at cap₂
  have hlocal₁ (i : I) :
      A * (s + 1) ≤ kernelCost (r i) + m * A + B * (41 * charge (r i) + 247) := by
    have hi : r i ≤ 4 := (hs i).trans hb'
    interval_cases h : r i <;> norm_num [kernelCost, charge, A, B, μ, s, m]
  have hlocal₂ (i : I) :
      A * (s + 1) ≤ kernelCost (r i) + m * A + B * (22 * charge (r i) + 399) := by
    have hi : r i ≤ 4 := (hs i).trans hb'
    interval_cases h : r i <;> norm_num [kernelCost, charge, A, B, μ, s, m]
  have hlocal₃ (i : I) :
      A * (s + 1) ≤ kernelCost (r i) + m * A + B * (15 * charge (r i) + 546) := by
    have hi : r i ≤ 4 := (hs i).trans hb'
    interval_cases h : r i <;> norm_num [kernelCost, charge, A, B, μ, s, m]
  have hsums₁ := sum_le_sum (s := (univ : Finset I)) (fun i _ => hlocal₁ i)
  have hsums₂ := sum_le_sum (s := (univ : Finset I)) (fun i _ => hlocal₂ i)
  have hsums₃ := sum_le_sum (s := (univ : Finset I)) (fun i _ => hlocal₃ i)
  simp only [sum_add_distrib, sum_const, card_univ, hn, smul_eq_mul, ← mul_sum]
    at hsums₁ hsums₂ hsums₃
  have hch : (∑ i, charge (r i)) + 3 * b ^ 2 * d ≤ (6 * b - 2) * W := hc
  obtain ⟨e2lo, e2hi, e3lo, e3hi, e4lo, e4m1, e4m2, e4hi⟩ := positive_piecewise_endpoints
  change n * (A * (s + 1)) + _ < _ + ∑ i, kernelCost (r i)
  interval_cases b
  · have hbZ := chordBudget_pos_of_endpoints (by decide) (by dsimp [d, t₀]; omega)
      (show 2 * (d : ℤ) ≤ (W : ℤ) by exact_mod_cast hl)
      (show (W : ℤ) ≤ 3 * (t₀ : ℤ) - 1 by change (W : ℤ) ≤ 2363103974; exact_mod_cast hu)
      e2lo e2hi
    unfold chordBudget at hbZ
    rw [show ((s : ℤ) - (2 : ℕ)) = (s : ℤ) - 2 from rfl] at cap₂
    rw [← cap₁, ← cap₂] at hbZ
    generalize hp : Fintype.card (Monomials s J d U) = C_val at hbZ ⊢
    generalize hq : Fintype.card (Monomials (s - 2) J d (U - W)) = Q_val at hbZ ⊢
    generalize hx : (∑ i, charge (r i)) = chargeTotal at hch hsums₁
    generalize hy : (∑ i, kernelCost (r i)) = kernelTotal at hsums₁ ⊢
    norm_num [d, t₀, U, s, n, μ, A, B, m, J] at hbZ hsums₁ hch ⊢
    omega
  · have hbZ := chordBudget_pos_of_endpoints (by decide) (by dsimp [d, t₀]; omega)
      (show 3 * (d : ℤ) ≤ (W : ℤ) by exact_mod_cast hl)
      (show (W : ℤ) ≤ 3 * (t₀ : ℤ) - 1 by change (W : ℤ) ≤ 2363103974; exact_mod_cast hu)
      e3lo e3hi
    unfold chordBudget at hbZ
    rw [show ((s : ℤ) - (3 : ℕ)) = (s : ℤ) - 3 from rfl] at cap₂
    rw [← cap₁, ← cap₂] at hbZ
    generalize hp : Fintype.card (Monomials s J d U) = C_val at hbZ ⊢
    generalize hq : Fintype.card (Monomials (s - 3) J d (U - W)) = Q_val at hbZ ⊢
    generalize hx : (∑ i, charge (r i)) = chargeTotal at hch hsums₂
    generalize hy : (∑ i, kernelCost (r i)) = kernelTotal at hsums₂ ⊢
    norm_num [d, t₀, U, s, n, μ, A, B, m, J] at hbZ hsums₂ hch ⊢
    omega
  · rcases le_total (W : ℤ) wMid with hWmid | hWmid
    · have hbZ := chordBudget_pos_of_endpoints (by decide) (by dsimp [d, wMid]; omega)
        (show 4 * (d : ℤ) ≤ (W : ℤ) by exact_mod_cast hl) hWmid e4lo e4m1
      unfold chordBudget at hbZ
      rw [show ((s : ℤ) - (4 : ℕ)) = (s : ℤ) - 4 from rfl] at cap₂
      rw [← cap₁, ← cap₂] at hbZ
      generalize hp : Fintype.card (Monomials s J d U) = C_val at hbZ ⊢
      generalize hq : Fintype.card (Monomials (s - 4) J d (U - W)) = Q_val at hbZ ⊢
      generalize hx : (∑ i, charge (r i)) = chargeTotal at hch hsums₂
      generalize hy : (∑ i, kernelCost (r i)) = kernelTotal at hsums₂ ⊢
      norm_num [d, t₀, U, s, n, μ, A, B, m, J] at hbZ hsums₂ hch ⊢
      omega
    · have hbZ := chordBudget_pos_of_endpoints (by decide) (by dsimp [t₀, wMid]; omega)
        hWmid (show (W : ℤ) ≤ 3 * (t₀ : ℤ) - 1 by change (W : ℤ) ≤ 2363103974; exact_mod_cast hu)
        e4m2 e4hi
      unfold chordBudget at hbZ
      rw [show ((s : ℤ) - (4 : ℕ)) = (s : ℤ) - 4 from rfl] at cap₂
      rw [← cap₁, ← cap₂] at hbZ
      generalize hp : Fintype.card (Monomials s J d U) = C_val at hbZ ⊢
      generalize hq : Fintype.card (Monomials (s - 4) J d (U - W)) = Q_val at hbZ ⊢
      generalize hx : (∑ i, charge (r i)) = chargeTotal at hch hsums₃
      generalize hy : (∑ i, kernelCost (r i)) = kernelTotal at hsums₃ ⊢
      norm_num [d, t₀, U, s, n, μ, A, B, m, J] at hbZ hsums₃ hch ⊢
      omega

/-- Every nonlinear irreducible component (`2 ≤ deg_Y f ≤ 4`) of the triple-jet quartic surface at
`t₀ = 787,701,325` carries at most `deg_Y f * 245,168,378` rich sections (`p > 6,404`). -/
theorem quartic_nonlinear_population {F I : Type} [Field F] [DecidableEq F] [Fintype I]
    {p : ℕ} [CharP F p] (hp : 6404 < p) (dom : I ↪ F) {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (hn : Fintype.card I = 1073741824) (ht₀ : 787701325 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (fam : BadScalarRichPointFamily dom 536870912 δ u) (f : F[X][X][X]) (hi : Irreducible f)
    (hb₂ : 2 ≤ f.natDegree) (hb₄ : f.natDegree ≤ 4)
    (htot : WeightedSylvesterDegree.TotalDegreeLe f 800)
    (hw : weight 536870911 f ≤ 3 * 787701325 - 1)
    (G : Finset F) (hsub : G ⊆ fam.G)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C z)) (fam.q z) = 0) :
    G.card ≤ f.natDegree * 245168378 := by
  rcases UnrestrictedSectionPopulation.charge_or_singleton (m := 800) (d := d) hp (RingHom.id F)
      dom (u 0) (u 1) f hi hb₂ hb₄ htot G fam.q hroot with hcharge | hs
  · have hcap := UnrestrictedSectionPopulation.population_of_capacity
      (s := s) (J := J) (d := d) (t := t₀) (μ := μ) (m := m)
      (by decide) (by decide) (by decide) (by decide) (RingHom.id F) dom (u 0) (u 1) f hi
      (by omega) (by dsimp [μ]; omega) htot (by
        rw [hn]
        refine quartic_strict_count (fun i => originalOrder f (dom i) (u 0 i) (u 1 i))
          f.natDegree _ hb₂ hb₄ hn ?_ (UnrestrictedSectionPopulation.degree_floor d f hi.ne_zero)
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

/-! ## Value-linear secants and unified scalar-regular quartic surface -/

/-- Any `10,800` witnesses on an irreducible value-linear factor of total degree `≤ 800` lie on one
base-field affine secant throughout `t ≥ 787,701,325`. -/
theorem quartic_linear_secant {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [Nonempty I] [DecidableEq I] {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 536870912 δ u) (hn : Fintype.card I = 1073741824)
    (ht₀ : 787701325 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (f : F[X][X][X]) (hi : Irreducible f) (hl : f.natDegree = 1)
    (hm : WeightedSylvesterDegree.TotalDegreeLe f 800)
    (G : Finset F) (hG : G ⊆ fam.G) (hlarge : 10800 ≤ G.card)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C z)) (fam.q z) = 0) :
    ∃ l ∈ lineParameters fam, G ⊆ pointsOn fam l := by
  have deg_bound (i : ℕ) (hh : i ≤ 800) : (f.coeff i).natDegree + i ≤ 800 := by
    by_cases he : f.coeff i = 0
    · simpa [he] using hh
    · exact hm i he
  apply _root_.ProximityGap.TerminalLinearComponent.secant_of_agreement_selection
    (d := 536870911) (m := 799) (N := 10800) (RingHom.id F) fam f hi hl
    (by simpa using deg_bound 0 (by decide)) (by have := deg_bound 1 (by decide); omega)
    _ G hG hlarge (fun z hz => by simpa only [RingHom.id_apply, Polynomial.map_id] using hroot z hz)
  intro M S_set U_set hM hS off onI
  obtain ⟨hU, W, hWM, hW, htr⟩ :=
    _root_.ProximityGap.TerminalLinearComponent.triple_incidence_bounds
      M S_set U_set 10000 799 787701325 (by decide) hM (fun z hz => ht₀.trans (hS z hz)) off onI
  rw [hn] at hU
  refine ⟨W, hWM, hW, ?_⟩
  intro a ha b hb c hc
  have h := htr a ha b hb c hc
  omega

/-- Unified value-primitive triple-jet quartic surface capturing every `t₀`-rich section with zero
scalar exceptions (`t₀ = 787,701,325`). -/
theorem quartic_primitive_surface {F I : Type} [Field F] [Fintype I]
    (dom : I ↪ F) (u v : I → F) (hn : Fintype.card I = 1073741824) :
    ∃ Q P : F[X][X][X], Q ≠ 0 ∧ P ≠ 0 ∧ P.IsPrimitive ∧ P ∣ Q ∧ P.natDegree ≤ 4 ∧
      (∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 →
        j ≤ 4 ∧ i + j ≤ 800 ∧ a + j * 536870911 < 3 * 787701325) ∧
      ∀ z : F, ∀ q : F[X], q.natDegree ≤ 536870911 → ∀ S : Finset I, 787701325 ≤ S.card →
        (∀ x ∈ S, q.eval (dom x) = u x + z * v x) →
        P.eval₂ (evalRingHom (C z)) q = 0 := by
  classical
  have hc : Fintype.card I * Fintype.card (JetRows 800 3) <
      Fintype.card (Monomials 800 4 536870911 (3 * 787701325)) := by
    rw [hn]
    simp only [JetRows, Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    norm_num [Fin.sum_univ_succ]
  obtain ⟨c, hc0, hjets, _⟩ := exists_surface dom u v (by decide : 0 < 3)
    (by decide : 0 < 787701325) (by decide : 3 ≤ 800 + 1) hc
  let Q := surface c
  have hQ : Q ≠ 0 := surface_ne_zero hc0
  have hsupp : ∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 →
      j ≤ 4 ∧ i + j ≤ 800 ∧ a + j * 536870911 < 3 * 787701325 :=
    fun _ _ _ hh => surface_support c hh
  have hval : Q.natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i a
    simp only [coeff_zero]
    by_contra h
    exact hj.not_ge (hsupp j i a h).1
  refine ⟨Q, Q.primPart, hQ, primPart_ne_zero Q, isPrimitive_primPart Q, primPart_dvd Q,
    (natDegree_primPart Q).le.trans hval, hsupp, ?_⟩
  intro z q hq S hS ha
  exact ScalarRegularJetSurface.rich_on_primitive dom u v (by decide : 0 < 3)
    (by decide : 0 < 787701325) c hc0 hjets z q hq S hS ha

/-! ## Bad-scalar cap at `286,040,499` errors and second-prime floor `286,040,500 / 2^30` -/

private theorem multiset_cover_bound {A_t B_t : Type} [DecidableEq A_t] [DecidableEq B_t]
    (U_m : Multiset A_t) (pop : A_t → Finset B_t) (deg : A_t → ℕ) (c : ℕ)
    (h : ∀ f ∈ U_m, (pop f).card ≤ deg f * c) :
    (U_m.toFinset.biUnion pop).card ≤ (U_m.map deg).sum * c := by
  induction U_m using Multiset.induction_on with
  | empty => simp
  | @cons f U_m ih =>
    rw [Multiset.toFinset_cons, biUnion_insert, Multiset.map_cons, Multiset.sum_cons, Nat.add_mul]
    exact (card_union_le ..).trans (Nat.add_le_add (h f (Multiset.mem_cons_self ..))
      (ih (fun g hg => h g (Multiset.mem_cons_of_mem hg))))

/-- Every received pair on an injective length-`2^30` half-rate domain (`p > 6,404`) at agreement
`≥ 787,701,325` (`e ≤ 286,040,499`) has at most `1,144,162,000` bad scalars. -/
theorem quartic_family_cap {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [Nonempty I] [DecidableEq I] {p : ℕ} [CharP F p] (hp : 6404 < p)
    (dom : I ↪ F) (δ : ℝ≥0) (u : WordStack F (Fin 2) I) (hn : Fintype.card I = 1073741824)
    (ht₀ : 787701325 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (fam : BadScalarRichPointFamily dom 536870912 δ u) :
    fam.G.card ≤ 1144162000 := by
  classical
  obtain ⟨Q, P, hQ, hP, hprim, hPQ, hvP, hsupp, hsec⟩ :=
    quartic_primitive_surface dom (u 0) (u 1) hn
  obtain ⟨U_fac, hfactors, hsum, _, hhits⟩ :=
    SecondPrimePrimitiveSurface.factor_cover P hP hprim
  have hd_sum : (U_fac.map natDegree).sum ≤ 4 := hsum.trans_le hvP
  let pop (f : F[X][X][X]) := fam.G.filter fun z => f.eval₂ (evalRingHom (C z)) (fam.q z) = 0
  have hcover : fam.G ⊆ U_fac.toFinset.biUnion pop := by
    intro z hz
    have hPz : P.eval₂ (evalRingHom (C z)) (fam.q z) = 0 :=
      hsec z (fam.q z) (by have := fam.degree_lt z hz; omega)
        (fullAgreement dom (u 0) (u 1) z (fam.q z)) (ht₀.trans (fam.threshold_le z hz))
        (fun i hi => (mem_filter.mp hi).2)
    obtain ⟨f, hf, hfz⟩ := hhits z (fam.q z) hPz
    exact mem_biUnion.mpr ⟨f, Multiset.mem_toFinset.mpr hf, mem_filter.mpr ⟨hz, hfz⟩⟩
  have hwQ : weight 536870911 Q ≤ 3 * 787701325 - 1 :=
    weight_le_of_coeff 536870911 Q (fun _ _ _ hh => by have := (hsupp _ _ _ hh).2.2; omega)
  have hpop (f : F[X][X][X]) (hf : f ∈ U_fac) : (pop f).card ≤ f.natDegree * 286040500 := by
    obtain ⟨irr, hpos, hdivP⟩ := hfactors f hf
    have hdivQ : f ∣ Q := hdivP.trans hPQ
    have htri := SecondPrimeSectionResultant.factor_triangle hQ hdivQ
      (fun _ _ _ hh => (hsupp _ _ _ hh).2.1)
    have hdeg : f.natDegree ≤ 4 := (natDegree_le_of_dvd hdivP hP).trans hvP
    have hw : weight 536870911 f ≤ 3 * 787701325 - 1 := by
      obtain ⟨r_rem, hr_eq⟩ := hdivQ
      have hr0 : r_rem ≠ 0 := fun h => hQ (by simp [hr_eq, h])
      rw [hr_eq, weight_mul _ _ _ irr.ne_zero hr0] at hwQ
      omega
    by_cases hl : f.natDegree = 1
    · rw [hl, one_mul]
      by_cases hsmall : (pop f).card < 10800
      · omega
      · obtain ⟨l, hl_mem, hsub_l⟩ := quartic_linear_secant fam hn ht₀ f irr hl htri (pop f)
          (filter_subset ..) (by omega) (fun z hz => (mem_filter.mp hz).2)
        obtain ⟨z₀, hz₀⟩ := card_pos.mp (show 0 < (pop f).card by omega)
        set t_cur := ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊
        have ht_le : t_cur ≤ Fintype.card I :=
          (fam.threshold_le z₀ ((filter_subset ..) hz₀)).trans (card_le_univ _)
        have occ := TwoLargeCoreCount.line_occupancy_le fam (t := t_cur)
          (e := Fintype.card I - t_cur) (by omega) rfl hl_mem
        have hle_pts := (card_le_card hsub_l).trans occ
        change 787701325 ≤ t_cur at ht₀
        omega
    · have hnl := quartic_nonlinear_population hp dom hn ht₀ fam f irr (by omega) hdeg htri hw
        (pop f) (filter_subset ..) (fun z hz => (mem_filter.mp hz).2)
      exact hnl.trans (Nat.mul_le_mul_left _ (by decide))
  have htot := (card_le_card hcover).trans (multiset_cover_bound U_fac pop natDegree 286040500 hpop)
  omega

/-- Uniform line-MCA probability bound at `286,040,499` half-rate errors on any injective
length-`2^30` domain in characteristic greater than `6,404`. -/
theorem quartic_eps_bound {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [Nonempty I] [DecidableEq I] {p : ℕ} [CharP F p] (hp : 6404 < p)
    (dom : I ↪ F) (hn : Fintype.card I = n) :
    epsMCA (F := F) (ReedSolomon.code dom 536870912 : Set (I → F)) ((286040499 : ℝ≥0) / n) ≤
      (1144162000 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  apply epsMCA_le_of_badCount_le
  intro u
  let fam := canonicalBadScalarRichPointFamily dom (k := 536870912) ((286040499 : ℝ≥0) / n) u
    (by decide)
  apply quartic_family_cap hp dom _ u hn _ fam
  rw [hn]
  have ht := TwoCorePackingThreshold.agreement_ceiling 286040499 (by decide)
  rw [Fintype.card_fin] at ht
  exact ht.ge

section SecondPrimeFloor

open PrizeShapeRateHalfBracket

local instance : Fact (Nat.Prime PrizeShapePrimeP30Second.P) := ⟨PrizeShapePrimeP30Second.prime_P⟩

/-- **Second-prime half-rate MCA safety floor `286,040,500 / 2^30` (`+3,527,043` steps).**
Extends `HalfRatePopulationCover.second_prime_floor` from `282,513,457 / 2^30` to
`286,040,500 / 2^30` at every positive interleaving width. The logarithmic-cap assembly
(`SecondPrimeRatesAssembly.second_prime_three_rates` with
`LogarithmicComponentCap.logarithmic_component_cap`) gives the larger floor
`306,780,001 / 2^30` for the same code. -/
theorem second_prime_floor_upgrade (width : ℕ) [NeZero width] :
    (286040500 : ℝ≥0) / 1073741824 ≤ mcaDeltaStar (F := ZMod PrizeShapePrimeP30Second.P)
      ((RateHalfApolarThreshold.code PrizeShapePrimeP30Second.g) ^⋈ (Fin width))
      (epsStar : ℝ≥0∞) := by
  let g := PrizeShapePrimeP30Second.g
  have hg := PrizeShapePrimeP30Second.orderOf_g
  have hg0 := KKH26RegimeSplit.ne_zero_of_orderOf_eq hg
  let dom := KKH26RegimeSplit.powDomain g hg hg0
  have heq : RateHalfApolarThreshold.code g =
      (ReedSolomon.code dom 536870912 : Set (Fin n → ZMod PrizeShapePrimeP30Second.P)) :=
    KKH26RegimeSplit.evalCode_eq_reedSolomon g hg hg0 536870911
  rw [heq, mcaDeltaStar_interleaved_eq]
  apply latticeBoundary_le_mcaDeltaStar_of_predecessor_good (a := 286040500) (by decide)
    (by decide : 286040500 ≤ n)
  rw [epsStar_coe_eq_natCast_inv]
  apply (quartic_eps_bound (p := PrizeShapePrimeP30Second.P) (by decide) dom
    (Fintype.card_fin _)).trans
  rw [ZMod.card]
  apply natCast_div_le_inv_of_mul_le (Q := 2 ^ 128) (by decide) PrizeShapePrimeP30Second.prime_P.pos
  exact (Nat.mul_le_mul_right _ (show 1144162000 ≤ PrizeShapePrimeP30Second.P / 2 ^ 128 by
    rw [PrizeShapePrimeP30Second.P_div_two_pow_128]; decide)).trans (Nat.div_mul_le_self ..)

end SecondPrimeFloor

/-! ## First-prime half-rate 4-collinear-head cover across `17,605,043` steps -/

private theorem toFinset_sum_le {α : Type*} [DecidableEq α] (U_m : Multiset α) (deg : α → ℕ) :
    (∑ f ∈ U_m.toFinset, deg f) ≤ (U_m.map deg).sum := by
  induction U_m using Multiset.induction_on with
  | empty => simp
  | @cons f U_m ih =>
    rw [Multiset.toFinset_cons, Multiset.map_cons, Multiset.sum_cons]
    by_cases hf : f ∈ U_m.toFinset
    · rw [insert_eq_of_mem hf]; exact ih.trans (Nat.le_add_left _ _)
    · rw [sum_insert hf]; exact Nat.add_le_add_left ih _

private theorem finset_cover_deg_bound {A_t B_t : Type} [DecidableEq A_t] [DecidableEq B_t]
    (S_f : Finset A_t) (pop : A_t → Finset B_t) (deg : A_t → ℕ) (c : ℕ)
    (h : ∀ f ∈ S_f, (pop f).card ≤ deg f * c) :
    (S_f.biUnion pop).card ≤ (∑ f ∈ S_f, deg f) * c := by
  refine (card_biUnion_le.trans (sum_le_sum h)).trans_eq ?_
  rw [sum_mul]

/-- For `e ≤ 286,040,499`, any over-budget half-rate family (`|G| > 2^30`, `p > 6,404`) is covered
with zero exceptions by four distinct collinear affine heads of core size `≥ t - 1` and nonconstant
primitive direction, and admits a punctured four-word list of agreement `≥ t - 1`. -/
theorem four_collinear_cover_interval {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [Nonempty I] [DecidableEq I] {p : ℕ} [CharP F p] (hp : 6404 < p)
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 536870912 δ u) {e t : ℕ}
    (hn : Fintype.card I = 1073741824) (hsum : e + t = 1073741824)
    (he_hi : e ≤ 286040499)
    (ht : ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ = t) (hG : 1073741824 < fam.G.card) :
    ∃ H : Finset (LineParameter F), H ⊆ lineParameters fam ∧ H.card = 4 ∧
      fam.G = H.biUnion (pointsOn fam) ∧
      (∀ L ∈ H, 215620325 ≤ (pointsOn fam L).card ∧
        t - 1 ≤ (jointCore dom (u 0) (u 1) L.1 L.2).card) ∧
      (∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ (∀ L ∈ H, lineDeterminant a b L = 0) ∧
        ((primitiveIntercept a b).natDegree ≠ 0 ∨ (primitiveSlope a b).natDegree ≠ 0)) ∧
      ∃ (hole : I) (q : Fin 4 → F[X]) (w : I → F), Function.Injective q ∧
        (∀ i, (q i).natDegree ≤ 536870910) ∧
        ∀ i, t - 1 ≤ (univ.filter fun x => x ≠ hole ∧ (q i).eval (dom x) = w x).card := by
  classical
  have ht₀ : 787701325 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ := by omega
  obtain ⟨Q, P, hQ, hP, hprim, hPQ, hvP, hsupp, hsec⟩ :=
    quartic_primitive_surface dom (u 0) (u 1) hn
  obtain ⟨U_fac, hfactors, hsum_deg, _, hhits⟩ :=
    SecondPrimePrimitiveSurface.factor_cover P hP hprim
  let V := U_fac.toFinset
  have hv_sum : (∑ f ∈ V, f.natDegree) ≤ 4 := (toFinset_sum_le U_fac natDegree).trans
    (hsum_deg.trans_le hvP)
  let pop (f : F[X][X][X]) := fam.G.filter fun z => f.eval₂ (evalRingHom (C z)) (fam.q z) = 0
  let A_rich := V.filter fun f => f.natDegree = 1 ∧ 10800 ≤ (pop f).card
  let B_rem := V \ A_rich
  have hwQ : weight 536870911 Q ≤ 3 * 787701325 - 1 :=
    weight_le_of_coeff 536870911 Q (fun _ _ _ hh => by have := (hsupp _ _ _ hh).2.2; omega)
  have hB_deg_bound (f : F[X][X][X]) (hf : f ∈ B_rem) :
      (pop f).card ≤ f.natDegree * 245168378 ∧ (f.natDegree = 1 → (pop f).card ≤ 10799) := by
    obtain ⟨hfV, hnA⟩ := mem_sdiff.mp hf
    obtain ⟨irr, hpos, hdivP⟩ := hfactors f (Multiset.mem_toFinset.mp hfV)
    by_cases hl : f.natDegree = 1
    · have hlt : (pop f).card < 10800 := by
        by_contra! hge
        exact hnA (mem_filter.mpr ⟨hfV, hl, hge⟩)
      exact ⟨by rw [hl, one_mul]; omega, fun _ => by omega⟩
    · have hdivQ : f ∣ Q := hdivP.trans hPQ
      have htri := SecondPrimeSectionResultant.factor_triangle hQ hdivQ
        (fun _ _ _ hh => (hsupp _ _ _ hh).2.1)
      have hdeg : f.natDegree ≤ 4 := (natDegree_le_of_dvd hdivP hP).trans hvP
      have hw : weight 536870911 f ≤ 3 * 787701325 - 1 := by
        obtain ⟨r_rem, hr_eq⟩ := hdivQ
        have hr0 : r_rem ≠ 0 := fun h => hQ (by simp [hr_eq, h])
        rw [hr_eq, weight_mul _ _ _ irr.ne_zero hr0] at hwQ
        omega
      have hnl := quartic_nonlinear_population hp dom hn ht₀ fam f irr (by omega) hdeg htri hw
        (pop f) (filter_subset ..) (fun z hz => (mem_filter.mp hz).2)
      exact ⟨hnl, fun h1 => (hl h1).elim⟩
  have hsecant (f : A_rich) : ∃ L ∈ lineParameters fam, pop f.val ⊆ pointsOn fam L := by
    obtain ⟨hfV, hlin, hbig'⟩ := mem_filter.mp f.property
    obtain ⟨irr, _, hdivP⟩ := hfactors f.val (Multiset.mem_toFinset.mp hfV)
    have htri := SecondPrimeSectionResultant.factor_triangle hQ (hdivP.trans hPQ)
      (fun _ _ _ hh => (hsupp _ _ _ hh).2.1)
    exact quartic_linear_secant fam hn ht₀ f.val irr hlin htri (pop f.val) (filter_subset ..)
      hbig' (fun z hz => (mem_filter.mp hz).2)
  choose line hline hmem using hsecant
  let H := univ.image line
  have hH_sub : H ⊆ lineParameters fam := by
    intro L hL
    obtain ⟨f, _, rfl⟩ := mem_image.mp hL
    exact hline f
  have hcover_split : fam.G ⊆ H.biUnion (pointsOn fam) ∪ B_rem.biUnion pop := by
    intro z hz
    have hPz : P.eval₂ (evalRingHom (C z)) (fam.q z) = 0 :=
      hsec z (fam.q z) (by have := fam.degree_lt z hz; omega)
        (fullAgreement dom (u 0) (u 1) z (fam.q z)) (ht₀.trans (fam.threshold_le z hz))
        (fun i hi => (mem_filter.mp hi).2)
    obtain ⟨f, hf, hfz⟩ := hhits z (fam.q z) hPz
    have hzP : z ∈ pop f := mem_filter.mpr ⟨hz, hfz⟩
    by_cases hfA : f ∈ A_rich
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨line ⟨f, hfA⟩, mem_image_of_mem _ (mem_univ _), hmem ⟨f, hfA⟩ hzP⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨f, mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr hf, hfA⟩, hzP⟩)
  have occ (L : LineParameter F) (hL : L ∈ H) : (pointsOn fam L).card ≤ e + 1 :=
    TwoLargeCoreCount.line_occupancy_le fam (hn.trans hsum.symm) ht (hH_sub hL)
  have hH_pts : (H.biUnion (pointsOn fam)).card ≤ H.card * (e + 1) :=
    card_biUnion_le.trans ((sum_le_sum occ).trans_eq (by simp))
  have hHA : H.card ≤ A_rich.card := card_image_le.trans (by simp)
  have hA_deg : (∑ f ∈ A_rich, f.natDegree) = A_rich.card := by
    have heq : ∀ f ∈ A_rich, f.natDegree = 1 := fun f hf => (mem_filter.mp hf).2.1
    rw [sum_congr rfl heq, sum_const, smul_eq_mul, mul_one]
  have hAB_sum : A_rich.card + (∑ f ∈ B_rem, f.natDegree) ≤ 4 := by
    have hpart := sum_sdiff (s₁ := A_rich) (s₂ := V) (f := natDegree) (filter_subset ..)
    change (∑ f ∈ B_rem, f.natDegree) + (∑ f ∈ A_rich, f.natDegree) = ∑ f ∈ V, f.natDegree at hpart
    omega
  have hA4 : A_rich.card = 4 := by
    by_contra hne4
    have hle3 : A_rich.card ≤ 3 := by omega
    by_cases hA3 : A_rich.card = 3
    · have hB_sum1 : (∑ f ∈ B_rem, f.natDegree) ≤ 1 := by omega
      have hB_pos (f : F[X][X][X]) (hf : f ∈ B_rem) : 1 ≤ f.natDegree :=
        (hfactors f (Multiset.mem_toFinset.mp (mem_sdiff.mp hf).1)).2.1
      have hB_card1 : B_rem.card ≤ 1 := by
        have hc := sum_le_sum hB_pos
        simp only [sum_const, smul_eq_mul, mul_one] at hc
        omega
      have hB_each (f : F[X][X][X]) (hf : f ∈ B_rem) : (pop f).card ≤ 10799 := by
        have hle1 : f.natDegree ≤ 1 := (single_le_sum (fun g _ => Nat.zero_le _) hf).trans hB_sum1
        have hp1 := hB_pos f hf
        exact (hB_deg_bound f hf).2 (by omega)
      have hB_pts : (B_rem.biUnion pop).card ≤ B_rem.card * 10799 :=
        card_biUnion_le.trans ((sum_le_sum hB_each).trans_eq (by simp))
      have htot := (card_le_card hcover_split).trans (card_union_le ..)
      have hmulH := Nat.mul_le_mul_right (e + 1) (hHA.trans_eq hA3)
      have hmulB := Nat.mul_le_mul_right 10799 hB_card1
      omega
    · have hle2 : A_rich.card ≤ 2 := by omega
      have hB_pts := finset_cover_deg_bound B_rem pop natDegree 245168378
        (fun f hf => (hB_deg_bound f hf).1)
      have htot := (card_le_card hcover_split).trans (card_union_le ..)
      have hmulH := Nat.mul_le_mul_right (e + 1) hHA
      have hmulB := Nat.mul_le_mul_right 245168378 (show (∑ f ∈ B_rem, f.natDegree) ≤
        4 - A_rich.card by omega)
      interval_cases hAc : A_rich.card <;> omega
  have hB_empty : B_rem = ∅ := by
    apply eq_empty_of_forall_notMem
    intro f hf
    have hpos := (hfactors f (Multiset.mem_toFinset.mp (mem_sdiff.mp hf).1)).2.1
    have h1 := single_le_sum (fun g _ => Nat.zero_le g.natDegree) hf
    omega
  have hcov_H : fam.G ⊆ H.biUnion (pointsOn fam) := by simpa [hB_empty] using hcover_split
  have hH4 : H.card = 4 := by
    have htot := (card_le_card hcov_H).trans hH_pts
    have hle4 : H.card ≤ 4 := hHA.trans_eq hA4
    by_contra hne
    have hle3 : H.card ≤ 3 := by omega
    have hmul3 := Nat.mul_le_mul_right (e + 1) hle3
    omega
  have hG_eq : fam.G = H.biUnion (pointsOn fam) := Subset.antisymm hcov_H
    (biUnion_subset.mpr fun L _ => pointsOn_subset_G fam L)
  let D (L : LineParameter F) := jointCore dom (u 0) (u 1) L.1 L.2
  have hlarge_and_core (L : LineParameter F) (hL : L ∈ H) :
      215620325 ≤ (pointsOn fam L).card ∧ t - 1 ≤ (D L).card := by
    have hrest := sum_le_sum (s := H.erase L) (fun l hl => occ l (mem_of_mem_erase hl))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hL, hH4] at hrest
    have hsum_er := sum_erase_add H (fun l => (pointsOn fam l).card) hL
    have htot := (card_le_card hcov_H).trans card_biUnion_le
    have hpts : 215620325 ≤ (pointsOn fam L).card := by omega
    have hp := pointsOn_card_mul_max_add_core_le fam (hH_sub hL)
    change (pointsOn fam L).card * max 1 (⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ - (D L).card) +
      (D L).card ≤ Fintype.card I at hp
    rw [ht, hn] at hp
    have hmul := Nat.mul_le_mul hpts (Nat.le_max_right 1 (t - (D L).card))
    have hDle : (D L).card ≤ 1073741824 := (card_le_univ (D L)).trans_eq hn
    exact ⟨hpts, by omega⟩
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < H.card by omega)
  have hdeg (L : LineParameter F) (hL : L ∈ H) := lineParameter_degree_lt fam (hH_sub hL)
  have hdet (L : LineParameter F) (hL : L ∈ H) : lineDeterminant a b L = 0 := by
    by_contra hd_nz
    have hd' : threeLineDeterminant a b L ≠ 0 := by
      simpa only [threeLineDeterminant, lineDeterminant, mul_comm] using hd_nz
    have h := ThreeHeadDeterminantCover.core_sum_le_union_add_degree dom (u 0) (u 1) a b L hd'
    simp only [coreSet_eq_jointCore] at h
    change (D a).card + (D b).card + (D L).card ≤
      (D a ∪ D b ∪ D L).card + (threeLineDeterminant a b L).natDegree at h
    have hD_deg := natDegree_threeLineDeterminant_le_two_mul_sub_two (hdeg a ha).1 (hdeg a ha).2
      (hdeg b hb).1 (hdeg b hb).2 (hdeg L hL).1 (hdeg L hL).2
    have hU3 := (card_le_univ (D a ∪ D b ∪ D L)).trans_eq hn
    have h1 := (hlarge_and_core a ha).2
    have h2 := (hlarge_and_core b hb).2
    have h3 := (hlarge_and_core L hL).2
    omega
  set U_cores := H.biUnion D
  have hbound := _root_.ProximityGap.TerminalCollinearHeadCount.collinear_card_image
    fam H hH_sub a b hab hdet
  change (H.biUnion (pointsOn fam)).card ≤
    (U_cores.image (fun i => primitiveScalarAt a b (dom i))).card +
      (Fintype.card I - U_cores.card) * H.card at hbound
  rw [← hG_eq, hH4, hn] at hbound
  have hjoint : (D a ∩ D b).card ≤ 536870911 :=
    FSMBCoreAbsorptionLadder.jointCore_inter_jointCore_card_le dom (u 0) (u 1)
      (by decide : 1 ≤ 536870912) (hdeg a ha).1 (hdeg a ha).2 (hdeg b hb).1 (hdeg b hb).2
      (by by_contra! he; exact hab (Prod.ext he.1 he.2))
  have hu2 := card_le_card (union_subset (subset_biUnion_of_mem D ha) (subset_biUnion_of_mem D hb))
  change (D a ∪ D b).card ≤ U_cores.card at hu2
  have hc2 := card_union_add_card_inter (D a) (D b)
  have ha' := (hlarge_and_core a ha).2
  change t - 1 ≤ (D a).card at ha'
  have hb' := (hlarge_and_core b hb).2
  change t - 1 ≤ (D b).card at hb'
  have hU_le : U_cores.card ≤ 1073741824 := (card_le_univ U_cores).trans_eq hn
  have hdir : (primitiveIntercept a b).natDegree ≠ 0 ∨ (primitiveSlope a b).natDegree ≠ 0 := by
    by_contra! both
    have hsingle : (U_cores.image (fun i => primitiveScalarAt a b (dom i))).card ≤ 1 := by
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
    omega
  have him := card_image_le (s := U_cores) (f := fun i => primitiveScalarAt a b (dom i))
  have hUne : U_cores ≠ univ := by
    intro hu_eq
    have hcard : U_cores.card = 1073741824 := by rw [hu_eq, card_univ, hn]
    omega
  obtain ⟨hole, hhole⟩ := not_forall.mp
    (show ¬ ∀ x, x ∈ U_cores from fun he => hUne (eq_univ_iff_forall.mpr he))
  let eqv : Fin 4 ≃ H := Fintype.equivOfCardEq (by simpa using hH4.symm)
  have hrep (i : Fin 4) := exists_polynomial_factor_of_lineDeterminant_eq_zero a b (eqv i).val
    hab (hdet _ (eqv i).property)
  choose D_poly hA_eq hB_eq using hrep
  have hinj : Function.Injective D_poly := by
    intro i j hij
    apply eqv.injective
    apply Subtype.ext
    apply Prod.ext
    · exact sub_left_injective ((hA_eq i).trans ((congrArg (_ * ·) hij).trans (hA_eq j).symm))
    · exact sub_left_injective ((hB_eq i).trans ((congrArg (_ * ·) hij).trans (hB_eq j).symm))
  have hDegree (i : Fin 4) : (D_poly i).natDegree ≤ 536870910 := by
    by_cases hz : D_poly i = 0
    · simp [hz]
    rcases hdir with hs_nz | ht_nz
    · have hS0 : primitiveIntercept a b ≠ 0 := fun h => hs_nz (by simp [h])
      have hbnd := (natDegree_sub_le (eqv i).val.1 a.1).trans_lt
        (max_lt (hdeg _ (eqv i).property).1 (hdeg a ha).1)
      rw [hA_eq i, natDegree_mul hS0 hz] at hbnd
      omega
    · have hT0 : primitiveSlope a b ≠ 0 := fun h => ht_nz (by simp [h])
      have hbnd := (natDegree_sub_le (eqv i).val.2 a.2).trans_lt
        (max_lt (hdeg _ (eqv i).property).2 (hdeg a ha).2)
      rw [hB_eq i, natDegree_mul hT0 hz] at hbnd
      omega
  obtain ⟨BezA, BezB, hBez⟩ := primitiveDirection_isCoprime hab
  let w_word (x : I) := BezA.eval (dom x) * (u 0 x - a.1.eval (dom x)) +
    BezB.eval (dom x) * (u 1 x - a.2.eval (dom x))
  have hagree (i : Fin 4) (x : I) (hx : x ∈ D (eqv i).val) :
      (D_poly i).eval (dom x) = w_word x := by
    have hag := (mem_filter.mp hx).2
    have hax := congrArg (fun p : F[X] => p.eval (dom x)) (hA_eq i)
    have hbx := congrArg (fun p : F[X] => p.eval (dom x)) (hB_eq i)
    have hux := congrArg (fun p : F[X] => p.eval (dom x)) hBez
    simp only [eval_sub, eval_add, eval_mul, eval_one] at hax hbx hux
    dsimp [w_word]
    rw [← hag.1, ← hag.2, hax, hbx]
    linear_combination -(D_poly i).eval (dom x) * hux
  refine ⟨H, hH_sub, hH4, hG_eq, hlarge_and_core, ⟨a, ha, b, hb, hab, hdet, hdir⟩,
    hole, D_poly, w_word, hinj, hDegree, fun i => ?_⟩
  refine (hlarge_and_core _ (eqv i).property).2.trans (card_le_card ?_)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,
    fun he => hhole (he ▸ subset_biUnion_of_mem D (eqv i).property hx), hagree i x hx⟩

/-! ## Four-head coincidence-multiplicity score and minimum reduced degree -/

/-- Maximum fiber multiplicity minus `1` of a four-polynomial tuple at `dom x`. -/
def fiberExcess {F I : Type} [Field F] [DecidableEq F] (dom : I ↪ F)
    (P : Fin 4 → F[X]) (x : I) : ℕ :=
  max (max ((univ.filter fun j : Fin 4 => (P j).eval (dom x) = (P 0).eval (dom x)).card - 1)
           ((univ.filter fun j : Fin 4 => (P j).eval (dom x) = (P 1).eval (dom x)).card - 1))
      (max ((univ.filter fun j : Fin 4 => (P j).eval (dom x) = (P 2).eval (dom x)).card - 1)
           ((univ.filter fun j : Fin 4 => (P j).eval (dom x) = (P 3).eval (dom x)).card - 1))

/-- Maximum degree across a four-polynomial tuple. -/
def maxTupleDegree {F : Type} [Semiring F] (P : Fin 4 → F[X]) : ℕ :=
  max (max (P 0).natDegree (P 1).natDegree) (max (P 2).natDegree (P 3).natDegree)

private theorem natDegree_le_maxTupleDegree {F : Type} [Semiring F] (P : Fin 4 → F[X])
    (i : Fin 4) : (P i).natDegree ≤ maxTupleDegree P := by
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩
  · change (P 0).natDegree ≤ maxTupleDegree P; unfold maxTupleDegree; omega
  · change (P 1).natDegree ≤ maxTupleDegree P; unfold maxTupleDegree; omega
  · change (P 2).natDegree ≤ maxTupleDegree P; unfold maxTupleDegree; omega
  · change (P 3).natDegree ≤ maxTupleDegree P; unfold maxTupleDegree; omega
  · omega

private theorem fiber_card_le_succ_fiberExcess {F I : Type} [Field F] [DecidableEq F]
    (dom : I ↪ F) (P : Fin 4 → F[X]) (x : I) (i₀ : Fin 4) :
    (univ.filter fun j : Fin 4 => (P j).eval (dom x) = (P i₀).eval (dom x)).card ≤
      1 + fiberExcess dom P x := by
  rcases i₀ with ⟨_ | _ | _ | _ | _, hi₀⟩
  · change (univ.filter fun j : Fin 4 => (P j).eval (dom x) = (P 0).eval (dom x)).card ≤
      1 + fiberExcess dom P x
    have hpos : 1 ≤ (univ.filter fun j : Fin 4 =>
        (P j).eval (dom x) = (P 0).eval (dom x)).card :=
      card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    unfold fiberExcess; omega
  · change (univ.filter fun j : Fin 4 => (P j).eval (dom x) = (P 1).eval (dom x)).card ≤
      1 + fiberExcess dom P x
    have hpos : 1 ≤ (univ.filter fun j : Fin 4 =>
        (P j).eval (dom x) = (P 1).eval (dom x)).card :=
      card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    unfold fiberExcess; omega
  · change (univ.filter fun j : Fin 4 => (P j).eval (dom x) = (P 2).eval (dom x)).card ≤
      1 + fiberExcess dom P x
    have hpos : 1 ≤ (univ.filter fun j : Fin 4 =>
        (P j).eval (dom x) = (P 2).eval (dom x)).card :=
      card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    unfold fiberExcess; omega
  · change (univ.filter fun j : Fin 4 => (P j).eval (dom x) = (P 3).eval (dom x)).card ≤
      1 + fiberExcess dom P x
    have hpos : 1 ≤ (univ.filter fun j : Fin 4 =>
        (P j).eval (dom x) = (P 3).eval (dom x)).card :=
      card_pos.mpr ⟨3, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    unfold fiberExcess; omega
  · omega

private theorem pair_sum_ge_row {F : Type} [DecidableEq F] (y0 y1 y2 y3 v : F)
    (hv : v = y0 ∨ v = y1 ∨ v = y2 ∨ v = y3) :
    ((if y0 = v then 1 else 0) + (if y1 = v then 1 else 0) +
      (if y2 = v then 1 else 0) + (if y3 = v then 1 else 0)) - 1 ≤
      (if y0 = y1 then 1 else 0) + (if y0 = y2 then 1 else 0) +
      (if y0 = y3 then 1 else 0) + (if y1 = y2 then 1 else 0) +
      (if y1 = y3 then 1 else 0) + (if y2 = y3 then 1 else 0) := by
  have hself (u : F) : (if u = u then 1 else 0) = 1 := by simp
  have s10 : (if y1 = y0 then 1 else 0) = if y0 = y1 then 1 else 0 := if_congr eq_comm rfl rfl
  have s20 : (if y2 = y0 then 1 else 0) = if y0 = y2 then 1 else 0 := if_congr eq_comm rfl rfl
  have s30 : (if y3 = y0 then 1 else 0) = if y0 = y3 then 1 else 0 := if_congr eq_comm rfl rfl
  have s21 : (if y2 = y1 then 1 else 0) = if y1 = y2 then 1 else 0 := if_congr eq_comm rfl rfl
  have s31 : (if y3 = y1 then 1 else 0) = if y1 = y3 then 1 else 0 := if_congr eq_comm rfl rfl
  have s32 : (if y3 = y2 then 1 else 0) = if y2 = y3 then 1 else 0 := if_congr eq_comm rfl rfl
  rcases hv with h | h | h | h
  · rw [h, hself y0, s10, s20, s30]; omega
  · rw [h, hself y1, s21, s31]; omega
  · rw [h, hself y2, s32]; omega
  · rw [h, hself y3]; omega

private theorem fiberExcess_le_pair_sum {F I : Type} [Field F] [DecidableEq F]
    (dom : I ↪ F) (P : Fin 4 → F[X]) (x : I) :
    fiberExcess dom P x ≤
      (if (P 0).eval (dom x) = (P 1).eval (dom x) then 1 else 0) +
      (if (P 0).eval (dom x) = (P 2).eval (dom x) then 1 else 0) +
      (if (P 0).eval (dom x) = (P 3).eval (dom x) then 1 else 0) +
      (if (P 1).eval (dom x) = (P 2).eval (dom x) then 1 else 0) +
      (if (P 1).eval (dom x) = (P 3).eval (dom x) then 1 else 0) +
      (if (P 2).eval (dom x) = (P 3).eval (dom x) then 1 else 0) := by
  have bound_one (i₀ : Fin 4) :
      (univ.filter fun j : Fin 4 => (P j).eval (dom x) = (P i₀).eval (dom x)).card - 1 ≤
        (if (P 0).eval (dom x) = (P 1).eval (dom x) then 1 else 0) +
        (if (P 0).eval (dom x) = (P 2).eval (dom x) then 1 else 0) +
        (if (P 0).eval (dom x) = (P 3).eval (dom x) then 1 else 0) +
        (if (P 1).eval (dom x) = (P 2).eval (dom x) then 1 else 0) +
        (if (P 1).eval (dom x) = (P 3).eval (dom x) then 1 else 0) +
        (if (P 2).eval (dom x) = (P 3).eval (dom x) then 1 else 0) := by
    rw [card_filter, Fin.sum_univ_four]
    refine pair_sum_ge_row _ _ _ _ ((P i₀).eval (dom x)) ?_
    rcases i₀ with ⟨_ | _ | _ | _ | _, hi₀⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · omega
  have b0 := bound_one 0
  have b1 := bound_one 1
  have b2 := bound_one 2
  have b3 := bound_one 3
  unfold fiberExcess
  omega

/-- Sum of `fiberExcess` across the domain is at most `6 * maxTupleDegree P` for injective `P`. -/
theorem sum_fiberExcess_le_six_mul_deg {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] (dom : I ↪ F) (P : Fin 4 → F[X]) (hinj : Function.Injective P) :
    (∑ x : I, fiberExcess dom P x) ≤ 6 * maxTupleDegree P := by
  classical
  have hsum := sum_le_sum (s := (univ : Finset I)) (fun x _ => fiberExcess_le_pair_sum dom P x)
  simp only [sum_add_distrib, sum_boole, Nat.cast_id] at hsum
  have pair_le (i j : Fin 4) (hij : i ≠ j) :
      (univ.filter fun x : I => (P i).eval (dom x) = (P j).eval (dom x)).card ≤
        maxTupleDegree P := by
    have hsub_eq : (univ.filter fun x : I => (P i).eval (dom x) = (P j).eval (dom x)) =
        (univ.filter fun x : I => (P i - P j).eval (dom x) = 0) := by
      ext x; simp [eval_sub, sub_eq_zero]
    rw [hsub_eq]
    have hne : P i - P j ≠ 0 := sub_ne_zero.mpr (hinj.ne hij)
    exact (ArkLib.CS25.card_domain_roots_le dom (P i - P j) hne).trans
      ((natDegree_sub_le (P i) (P j)).trans
        (max_le (natDegree_le_maxTupleDegree P i) (natDegree_le_maxTupleDegree P j)))
  have p01 := pair_le 0 1 (by decide)
  have p02 := pair_le 0 2 (by decide)
  have p03 := pair_le 0 3 (by decide)
  have p12 := pair_le 1 2 (by decide)
  have p13 := pair_le 1 3 (by decide)
  have p23 := pair_le 2 3 (by decide)
  omega

/-- **Exact four-head coincidence-multiplicity score bound.**
Four distinct collinear affine heads covering `fam.G` with core sizes `≥ t - 1` and nonconstant
primitive direction yield an injective gcd-reduced tuple `P' : Fin 4 → F[X]` (`P' 0 = 0`, zero
common roots, `fiberExcess ≤ 2`) satisfying
`fam.G.card + 12*(t - 1) + 8*maxTupleDegree P' + 8*s_dir ≤ 4*n + 8*d + 3 * ∑ x, fiberExcess`. -/
theorem four_head_coincidence_score_bound {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [Nonempty I] [DecidableEq I] {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 536870912 δ u) {t : ℕ}
    (hn : Fintype.card I = 1073741824)
    (H : Finset (LineParameter F)) (hH : H ⊆ lineParameters fam) (hH4 : H.card = 4)
    (hcov : fam.G ⊆ H.biUnion (pointsOn fam))
    (hcores : ∀ L ∈ H, t - 1 ≤ (jointCore dom (u 0) (u 1) L.1 L.2).card)
    (a b : LineParameter F) (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (hdet : ∀ L ∈ H, lineDeterminant a b L = 0)
    (hdir : (primitiveIntercept a b).natDegree ≠ 0 ∨ (primitiveSlope a b).natDegree ≠ 0) :
    ∃ P' : Fin 4 → F[X], P' 0 = 0 ∧ Function.Injective P' ∧
      (∀ x : I, fiberExcess dom P' x ≤ 2) ∧
      ∃ s_dir : ℕ, 1 ≤ s_dir ∧ s_dir + maxTupleDegree P' ≤ 536870911 ∧
        fam.G.card + 12 * (t - 1) + 8 * maxTupleDegree P' + 8 * s_dir ≤
          4 * 1073741824 + 8 * 536870911 + 3 * ∑ x : I, fiberExcess dom P' x := by
  classical
  let D (L : LineParameter F) := jointCore dom (u 0) (u 1) L.1 L.2
  have hpair_sub : ({a, b} : Finset (LineParameter F)) ⊆ H := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxb
    · exact ha
    · exact mem_singleton.mp hxb ▸ hb
  have hrem_card : (H \ {a, b}).card = 2 := by
    rw [card_sdiff_of_subset hpair_sub, card_pair hab, hH4]
  obtain ⟨c, d_h, hcd, hrem_eq⟩ := card_eq_two.mp hrem_card
  have hc_sdiff : c ∈ H \ {a, b} := hrem_eq ▸ mem_insert_self c {d_h}
  have hd_sdiff : d_h ∈ H \ {a, b} := hrem_eq ▸ mem_insert_of_mem (mem_singleton_self d_h)
  have hcH : c ∈ H := (mem_sdiff.mp hc_sdiff).1
  have hdH : d_h ∈ H := (mem_sdiff.mp hd_sdiff).1
  have hca : c ≠ a := fun h => (mem_sdiff.mp hc_sdiff).2 (by simp [h])
  have hcb : c ≠ b := fun h => (mem_sdiff.mp hc_sdiff).2 (by simp [h])
  have hda : d_h ≠ a := fun h => (mem_sdiff.mp hd_sdiff).2 (by simp [h])
  have hdb : d_h ≠ b := fun h => (mem_sdiff.mp hd_sdiff).2 (by simp [h])
  have hH_list : H = {a, b, c, d_h} := by
    ext x
    constructor
    · intro hx
      by_cases h12 : x ∈ ({a, b} : Finset (LineParameter F))
      · rcases mem_insert.mp h12 with rfl | hxb
        · simp
        · simp [mem_singleton.mp hxb]
      · have hxcd : x ∈ ({c, d_h} : Finset (LineParameter F)) :=
          hrem_eq ▸ mem_sdiff.mpr ⟨hx, h12⟩
        rcases mem_insert.mp hxcd with rfl | hxd
        · simp
        · simp [mem_singleton.mp hxd]
    · intro hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  let h_head : Fin 4 → LineParameter F := ![a, b, c, d_h]
  have hh_mem (i : Fin 4) : h_head i ∈ H := by fin_cases i <;> simp [h_head, ha, hb, hcH, hdH]
  have hh_inj : Function.Injective h_head := by
    intro i j hij
    rcases i with ⟨_ | _ | _ | _ | _, hi⟩
    · rcases j with ⟨_ | _ | _ | _ | _, hj⟩
      · rfl
      · exact (hab hij).elim
      · exact (hca hij.symm).elim
      · exact (hda hij.symm).elim
      · omega
    · rcases j with ⟨_ | _ | _ | _ | _, hj⟩
      · exact (hab hij.symm).elim
      · rfl
      · exact (hcb hij.symm).elim
      · exact (hdb hij.symm).elim
      · omega
    · rcases j with ⟨_ | _ | _ | _ | _, hj⟩
      · exact (hca hij).elim
      · exact (hcb hij).elim
      · rfl
      · exact (hcd hij).elim
      · omega
    · rcases j with ⟨_ | _ | _ | _ | _, hj⟩
      · exact (hda hij).elim
      · exact (hdb hij).elim
      · exact (hcd hij.symm).elim
      · rfl
      · omega
    · omega
  let A₀ := primitiveIntercept a b
  let R₀ := primitiveSlope a b
  let s_dir := max A₀.natDegree R₀.natDegree
  have hs1 : 1 ≤ s_dir := by dsimp [s_dir, A₀, R₀]; rcases hdir with h | h <;> omega
  obtain ⟨P₁, p1A, p1R⟩ := exists_polynomial_factor_of_lineDeterminant_eq_zero a b b hab
    (hdet b hb)
  obtain ⟨P₂, p2A, p2R⟩ := exists_polynomial_factor_of_lineDeterminant_eq_zero a b c hab
    (hdet c hcH)
  obtain ⟨P₃, p3A, p3R⟩ := exists_polynomial_factor_of_lineDeterminant_eq_zero a b d_h hab
    (hdet d_h hdH)
  let P : Fin 4 → F[X] := ![0, P₁, P₂, P₃]
  have hP_fac (i : Fin 4) :
      (h_head i).1 - a.1 = A₀ * P i ∧ (h_head i).2 - a.2 = R₀ * P i := by
    fin_cases i
    · simp [h_head, P]
    · exact ⟨p1A, p1R⟩
    · exact ⟨p2A, p2R⟩
    · exact ⟨p3A, p3R⟩
  have hP_inj : Function.Injective P := by
    intro i j hij
    apply hh_inj
    apply Prod.ext
    · exact sub_left_injective
        ((hP_fac i).1.trans ((congrArg (A₀ * ·) hij).trans (hP_fac j).1.symm))
    · exact sub_left_injective
        ((hP_fac i).2.trans ((congrArg (R₀ * ·) hij).trans (hP_fac j).2.symm))
  have hP1_nz : P 1 ≠ 0 := fun h => (by decide : (1 : Fin 4) ≠ 0) (hP_inj h)
  have hdeg_P (i : Fin 4) : s_dir + (P i).natDegree ≤ 536870911 := by
    by_cases hz : P i = 0
    · have hs_le : s_dir ≤ 536870911 := by
        have da := lineParameter_degree_lt fam (hH ha)
        have db := lineParameter_degree_lt fam (hH hb)
        have hdA : A₀.natDegree ≤ 536870911 := by
          have heq := referenceIntercept_eq_content_mul_primitive hab
          have hc0 := referenceContent_ne_zero_of_ne hab
          by_cases hA0 : A₀ = 0
          · simp [hA0]
          · have hbnd := (natDegree_sub_le b.1 a.1).trans_lt (max_lt db.1 da.1)
            rw [heq, natDegree_mul hc0 hA0] at hbnd
            omega
        have hdR : R₀.natDegree ≤ 536870911 := by
          have heq := referenceSlope_eq_content_mul_primitive hab
          have hc0 := referenceContent_ne_zero_of_ne hab
          by_cases hR0 : R₀ = 0
          · simp [hR0]
          · have hbnd := (natDegree_sub_le b.2 a.2).trans_lt (max_lt db.2 da.2)
            rw [heq, natDegree_mul hc0 hR0] at hbnd
            omega
        dsimp [s_dir]; omega
      simp [hz, hs_le]
    · have di := lineParameter_degree_lt fam (hH (hh_mem i))
      have da := lineParameter_degree_lt fam (hH ha)
      rcases le_total R₀.natDegree A₀.natDegree with hle | hle
      · have hsd : s_dir = A₀.natDegree := max_eq_left hle
        have hA0 : A₀ ≠ 0 := fun h0 => by simp [h0] at hsd; omega
        have hbnd := (natDegree_sub_le (h_head i).1 a.1).trans_lt (max_lt di.1 da.1)
        rw [(hP_fac i).1, natDegree_mul hA0 hz] at hbnd
        omega
      · have hsd : s_dir = R₀.natDegree := max_eq_right hle
        have hR0 : R₀ ≠ 0 := fun h0 => by simp [h0] at hsd; omega
        have hbnd := (natDegree_sub_le (h_head i).2 a.2).trans_lt (max_lt di.2 da.2)
        rw [(hP_fac i).2, natDegree_mul hR0 hz] at hbnd
        omega
  let G₂₃ := GCDMonoid.gcd (P 2) (P 3)
  let G₀ := GCDMonoid.gcd (P 1) G₂₃
  have hG₀ : G₀ ≠ 0 := fun h => hP1_nz ((gcd_eq_zero_iff (P 1) G₂₃).mp h).1
  have hG_dvd (i : Fin 4) : G₀ ∣ P i := by
    fin_cases i
    · exact dvd_zero G₀
    · exact GCDMonoid.gcd_dvd_left (P 1) G₂₃
    · exact (GCDMonoid.gcd_dvd_right (P 1) G₂₃).trans (GCDMonoid.gcd_dvd_left (P 2) (P 3))
    · exact (GCDMonoid.gcd_dvd_right (P 1) G₂₃).trans (GCDMonoid.gcd_dvd_right (P 2) (P 3))
  let P' (i : Fin 4) : F[X] := P i / G₀
  have hPG (i : Fin 4) : P i = G₀ * P' i :=
    (EuclideanDomain.mul_div_cancel' hG₀ (hG_dvd i)).symm
  have hP'0 : P' 0 = 0 := by
    have h0 := hPG 0
    change (0 : F[X]) = G₀ * P' 0 at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hG₀
  have hP'_inj : Function.Injective P' := by
    intro i j hij
    exact hP_inj ((hPG i).trans ((congrArg (G₀ * ·) hij).trans (hPG j).symm))
  have hP'_deg_bound : s_dir + G₀.natDegree + maxTupleDegree P' ≤ 536870911 := by
    have hd_each (i : Fin 4) : s_dir + G₀.natDegree + (P' i).natDegree ≤ 536870911 := by
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : P 1 ≠ 0 := hP1_nz
        have h1' : P' 1 ≠ 0 := fun h => h1 (by rw [hPG 1, h, mul_zero])
        have hd1 := hdeg_P 1
        rw [hPG 1, natDegree_mul hG₀ h1'] at hd1
        rw [hP'0, natDegree_zero]
        omega
      · have hPi : P i ≠ 0 := fun h => hi0 (hP_inj (h.trans (show P 0 = 0 from rfl).symm))
        have hP'i : P' i ≠ 0 := fun h => hPi (by rw [hPG i, h, mul_zero])
        have hdi := hdeg_P i
        rw [hPG i, natDegree_mul hG₀ hP'i] at hdi
        omega
    have d0 := hd_each 0
    have d1 := hd_each 1
    have d2 := hd_each 2
    have d3 := hd_each 3
    unfold maxTupleDegree
    omega
  have hno_all4 (x : I) : fiberExcess dom P' x ≤ 2 := by
    by_contra! hge3
    have hall_zero (i : Fin 4) : (P' i).eval (dom x) = 0 := by
      have hex : ∃ i₀ : Fin 4,
          3 ≤ (univ.filter fun j : Fin 4 =>
            (P' j).eval (dom x) = (P' i₀).eval (dom x)).card - 1 := by
        unfold fiberExcess at hge3
        by_cases h0 : 3 ≤ (univ.filter fun j => (P' j).eval (dom x) = (P' 0).eval (dom x)).card - 1
        · exact ⟨0, h0⟩
        by_cases h1 : 3 ≤ (univ.filter fun j => (P' j).eval (dom x) = (P' 1).eval (dom x)).card - 1
        · exact ⟨1, h1⟩
        by_cases h2 : 3 ≤ (univ.filter fun j => (P' j).eval (dom x) = (P' 2).eval (dom x)).card - 1
        · exact ⟨2, h2⟩
        exact ⟨3, by omega⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hcard_le : (univ.filter fun j : Fin 4 =>
          (P' j).eval (dom x) = (P' i₀).eval (dom x)).card ≤ 4 :=
        (card_le_univ _).trans_eq (by simp)
      have hfull : (univ.filter fun j : Fin 4 =>
          (P' j).eval (dom x) = (P' i₀).eval (dom x)) = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; omega)
      have hi_mem : i ∈ univ.filter (fun j : Fin 4 =>
          (P' j).eval (dom x) = (P' i₀).eval (dom x)) := by
        rw [hfull]; exact mem_univ i
      have h0_mem : (0 : Fin 4) ∈ univ.filter (fun j : Fin 4 =>
          (P' j).eval (dom x) = (P' i₀).eval (dom x)) := by
        rw [hfull]; exact mem_univ 0
      have hi_eq : (P' i).eval (dom x) = (P' i₀).eval (dom x) := (mem_filter.mp hi_mem).2
      have h0_eq : (P' 0).eval (dom x) = (P' i₀).eval (dom x) := (mem_filter.mp h0_mem).2
      rw [hP'0, eval_zero] at h0_eq
      exact hi_eq.trans h0_eq.symm
    have hdvd_lin (i : Fin 4) : G₀ * (Polynomial.X - C (dom x)) ∣ P i := by
      rw [hPG i]
      exact mul_dvd_mul_left G₀ (dvd_iff_isRoot.mpr (hall_zero i))
    have hdvd_G23 : G₀ * (Polynomial.X - C (dom x)) ∣ G₂₃ :=
      GCDMonoid.dvd_gcd (hdvd_lin 2) (hdvd_lin 3)
    have hdvd_G0 : G₀ * (Polynomial.X - C (dom x)) ∣ G₀ :=
      GCDMonoid.dvd_gcd (hdvd_lin 1) hdvd_G23
    have hdeg_le := natDegree_le_of_dvd hdvd_G0 hG₀
    rw [natDegree_mul hG₀ (Polynomial.X_sub_C_ne_zero (dom x)), natDegree_X_sub_C] at hdeg_le
    omega
  -- Pointwise site inequality combining fresh agreements and core multiplicities.
  let U_cores := H.biUnion D
  let Z_G := univ.filter fun x : I => G₀.eval (dom x) = 0
  have hZG_card : Z_G.card ≤ G₀.natDegree := ArkLib.CS25.card_domain_roots_le dom G₀ hG₀
  have head_eq_at_G (i : Fin 4) {x : I} (hx : x ∈ Z_G) :
      (h_head i).1.eval (dom x) = a.1.eval (dom x) ∧
        (h_head i).2.eval (dom x) = a.2.eval (dom x) := by
    have hg0 : G₀.eval (dom x) = 0 := (mem_filter.mp hx).2
    have hpi0 : (P i).eval (dom x) = 0 := by rw [hPG i, eval_mul, hg0, zero_mul]
    have e1 := congrArg (eval (dom x)) (hP_fac i).1
    have e2 := congrArg (eval (dom x)) (hP_fac i).2
    simp only [eval_sub, eval_mul, hpi0, mul_zero, sub_eq_zero] at e1 e2
    exact ⟨e1, e2⟩
  have src' (z : F) (hz : z ∈ fam.G) := mem_biUnion.mp (hcov hz)
  choose! src srcH srcZ using src'
  have src_idx (z : F) (hz : z ∈ fam.G) : ∃ idx : Fin 4, src z = h_head idx := by
    have hm := srcH z hz
    rw [hH_list] at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  let fresh (z : F) := fullAgreement dom (u 0) (u 1) z (fam.q z) \ D (src z)
  have hfresh_pos (z : F) (hz : z ∈ fam.G) : 1 ≤ (fresh z).card := by
    have deg := lineParameter_degree_lt fam (hH (srcH z hz))
    have hne := not_subset_jointCore_of_not_pairJointAgreesOn dom (u 0) (u 1) _ _ _
      deg.1 deg.2 (fam.noJoint z hz)
    obtain ⟨x, hA, hout⟩ := not_subset.mp hne
    exact card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hA, hout⟩⟩
  have swap_fresh : ∑ z ∈ fam.G, (fresh z).card =
      ∑ x : I, (fam.G.filter (fun z => x ∈ fresh z)).card := by
    have h (z : F) : (fresh z).card = ∑ x : I, if x ∈ fresh z then 1 else 0 := by simp
    simp_rw [h, card_filter]
    rw [sum_comm]
  let common (x : I) := primitiveScalarAt a b (dom x)
  let key (L : LineParameter F) (x : I) :=
    (u 0 x - L.1.eval (dom x)) / (L.2.eval (dom x) - u 1 x)
  let M_cores (x : I) : ℕ := (univ.filter fun i : Fin 4 => x ∈ D (h_head i)).card
  have site_master (x : I) :
      (fam.G.filter (fun z => x ∈ fresh z)).card + 3 * M_cores x ≤
        4 + 8 * (if x ∈ Z_G then 1 else 0) + 3 * fiberExcess dom P' x := by
    by_cases hxG : x ∈ Z_G
    · by_cases hxU : x ∈ U_cores
      · obtain ⟨L, hLH, hxL⟩ := mem_biUnion.mp hxU
        have hia : x ∈ D a := by
          rw [hH_list] at hLH
          simp only [mem_insert, mem_singleton] at hLH
          rcases hLH with rfl | rfl | rfl | rfl
          · exact hxL
          · obtain ⟨e1, e2⟩ := head_eq_at_G 1 hxG
            change L.1.eval (dom x) = a.1.eval (dom x) at e1
            change L.2.eval (dom x) = a.2.eval (dom x) at e2
            simpa only [D, jointCore, mem_filter, mem_univ, true_and, e1, e2] using hxL
          · obtain ⟨e1, e2⟩ := head_eq_at_G 2 hxG
            change L.1.eval (dom x) = a.1.eval (dom x) at e1
            change L.2.eval (dom x) = a.2.eval (dom x) at e2
            simpa only [D, jointCore, mem_filter, mem_univ, true_and, e1, e2] using hxL
          · obtain ⟨e1, e2⟩ := head_eq_at_G 3 hxG
            change L.1.eval (dom x) = a.1.eval (dom x) at e1
            change L.2.eval (dom x) = a.2.eval (dom x) at e2
            simpa only [D, jointCore, mem_filter, mem_univ, true_and, e1, e2] using hxL
        have hall_D (i : Fin 4) : x ∈ D (h_head i) := by
          obtain ⟨e1, e2⟩ := head_eq_at_G i hxG
          simpa only [D, jointCore, mem_filter, mem_univ, true_and, e1, e2] using hia
        have hempty : fam.G.filter (fun z => x ∈ fresh z) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro z hz hfr
          obtain ⟨idx, hidx⟩ := src_idx z hz
          exact (mem_sdiff.mp hfr).2 (hidx ▸ hall_D idx)
        have hM4 : M_cores x ≤ 4 := (card_le_univ _).trans_eq (by simp)
        simp only [hempty, card_empty, hxG, ↓reduceIte]
        omega
      · have hM0 : M_cores x = 0 := by
          apply card_eq_zero.mpr
          apply filter_eq_empty_iff.mpr
          intro i _ hxi
          exact hxU (mem_biUnion.mpr ⟨h_head i, hh_mem i, hxi⟩)
        have hsub_k : fam.G.filter (fun z => x ∈ fresh z) ⊆ {key a x} := by
          intro z hz
          obtain ⟨hzG, hfr⟩ := mem_filter.mp hz
          obtain ⟨hit, hout⟩ := mem_sdiff.mp hfr
          rw [((mem_pointsOn_iff fam (src z) z).mp (srcZ z hzG)).2] at hit
          have hh := (mem_filter.mp hit).2
          simp only [eval_add, eval_mul, eval_C] at hh
          have hd_nz : (src z).2.eval (dom x) - u 1 x ≠ 0 := by
            intro he
            have he' := sub_eq_zero.mp he
            apply hout
            rw [he'] at hh
            exact mem_filter.mpr ⟨mem_univ _, add_right_cancel hh, he'⟩
          have eqk : key (src z) x = z := ((eq_div_iff hd_nz).mpr (by linear_combination hh)).symm
          obtain ⟨idx, hidx⟩ := src_idx z hzG
          obtain ⟨e1, e2⟩ := head_eq_at_G idx hxG
          have ksame : key (src z) x = key a x := by rw [hidx]; dsimp [key]; rw [e1, e2]
          exact mem_singleton.mpr (eqk.symm.trans ksame)
        have hc1 := (card_le_card hsub_k).trans_eq (card_singleton _)
        simp only [hM0, hxG, ↓reduceIte]
        omega
    · simp only [hxG, ↓reduceIte]
      have hG_nz : G₀.eval (dom x) ≠ 0 := fun h => hxG (mem_filter.mpr ⟨mem_univ _, h⟩)
      by_cases hxU : x ∈ U_cores
      · have hsub_c : fam.G.filter (fun z => x ∈ fresh z) ⊆ {common x} := by
          intro z hz
          obtain ⟨hzG, hfr⟩ := mem_filter.mp hz
          obtain ⟨hit, hout⟩ := mem_sdiff.mp hfr
          rw [((mem_pointsOn_iff fam (src z) z).mp (srcZ z hzG)).2] at hit
          obtain ⟨L, hLH, hxL⟩ := mem_biUnion.mp hxU
          have h := gamma_eq_primitiveScalarAt_of_pairEquation a b (src z) L hab
            (hdet _ (srcH z hzG)) (hdet L hLH)
            (transverse_of_mem_fullAgreement_mem_targetCore_not_mem_sourceCore
              dom (u 0) (u 1) (src z) L z hit hxL hout)
            (pairEquation_of_mem_fullAgreement_of_mem_jointCore
              dom (u 0) (u 1) (src z) L z hit hxL)
          exact mem_singleton.mpr h
        have hc1 := (card_le_card hsub_c).trans_eq (card_singleton _)
        by_cases hMpos : 0 < M_cores x
        · obtain ⟨i₀, hi₀⟩ := card_pos.mp hMpos
          have hxi₀ : x ∈ D (h_head i₀) := (mem_filter.mp hi₀).2
          have hsub_fib : (univ.filter fun j : Fin 4 => x ∈ D (h_head j)) ⊆
              (univ.filter fun j : Fin 4 => (P' j).eval (dom x) = (P' i₀).eval (dom x)) := by
            intro j hj
            have hxj : x ∈ D (h_head j) := (mem_filter.mp hj).2
            have hp_diff : (P j - P i₀).eval (dom x) = 0 := by
              have ej1 := congrArg (eval (dom x)) (hP_fac j).1
              have ej2 := congrArg (eval (dom x)) (hP_fac j).2
              have ei1 := congrArg (eval (dom x)) (hP_fac i₀).1
              have ei2 := congrArg (eval (dom x)) (hP_fac i₀).2
              simp only [eval_sub, eval_mul] at ej1 ej2 ei1 ei2
              have hj_eq := (mem_filter.mp hxj).2
              have hi_eq := (mem_filter.mp hxi₀).2
              have hAprod : A₀.eval (dom x) * (P j - P i₀).eval (dom x) = 0 := by
                rw [eval_sub, mul_sub, ← ej1, ← ei1, hj_eq.1, hi_eq.1, sub_self]
              have hRprod : R₀.eval (dom x) * (P j - P i₀).eval (dom x) = 0 := by
                rw [eval_sub, mul_sub, ← ej2, ← ei2, hj_eq.2, hi_eq.2, sub_self]
              by_contra hfg
              rcases primitiveDirection_eval_ne_zero hab (dom x) with hAne | hRne
              · exact hAne ((mul_eq_zero.mp hAprod).resolve_right hfg)
              · exact hRne ((mul_eq_zero.mp hRprod).resolve_right hfg)
            have hmul_diff : P j - P i₀ = G₀ * (P' j - P' i₀) := by
              rw [hPG j, hPG i₀, mul_sub]
            rw [hmul_diff, eval_mul] at hp_diff
            have hp'_diff := (mul_eq_zero.mp hp_diff).resolve_left hG_nz
            rw [eval_sub, sub_eq_zero] at hp'_diff
            exact mem_filter.mpr ⟨mem_univ _, hp'_diff⟩
          have hM_fib := (card_le_card hsub_fib).trans
            (fiber_card_le_succ_fiberExcess dom P' x i₀)
          change M_cores x ≤ 1 + fiberExcess dom P' x at hM_fib
          omega
        · omega
      · have hM0 : M_cores x = 0 := by
          apply card_eq_zero.mpr
          apply filter_eq_empty_iff.mpr
          intro i _ hxi
          exact hxU (mem_biUnion.mpr ⟨h_head i, hh_mem i, hxi⟩)
        have hsub_H : fam.G.filter (fun z => x ∈ fresh z) ⊆ H.image (fun L => key L x) := by
          intro z hz
          obtain ⟨hzG, hfr⟩ := mem_filter.mp hz
          obtain ⟨hit, hout⟩ := mem_sdiff.mp hfr
          rw [((mem_pointsOn_iff fam (src z) z).mp (srcZ z hzG)).2] at hit
          have hh := (mem_filter.mp hit).2
          simp only [eval_add, eval_mul, eval_C] at hh
          have hd_nz : (src z).2.eval (dom x) - u 1 x ≠ 0 := by
            intro he
            have he' := sub_eq_zero.mp he
            apply hout
            rw [he'] at hh
            exact mem_filter.mpr ⟨mem_univ _, add_right_cancel hh, he'⟩
          have eqk : key (src z) x = z := ((eq_div_iff hd_nz).mpr (by linear_combination hh)).symm
          exact mem_image.mpr ⟨src z, srcH z hzG, eqk⟩
        have hc4 := (card_le_card hsub_H).trans (card_image_le.trans_eq hH4)
        rw [hM0]
        omega
  have hind_ZG : (∑ x : I, if x ∈ Z_G then 1 else 0) = Z_G.card := by simp
  have sum_master := sum_le_sum (s := (univ : Finset I)) (fun x _ => site_master x)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, hn, smul_eq_mul, hind_ZG]
    at sum_master
  have swap_M : (∑ x : I, M_cores x) = ∑ i : Fin 4, (D (h_head i)).card := by
    simp only [M_cores, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp
  have hcores_sum : 4 * (t - 1) ≤ ∑ i : Fin 4, (D (h_head i)).card := by
    have hs4 := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hcores _ (hh_mem i))
    simpa using hs4
  have hlow_fresh : fam.G.card ≤ ∑ z ∈ fam.G, (fresh z).card := by
    simpa using sum_le_sum (fun z hz => hfresh_pos z hz)
  rw [← swap_fresh, swap_M] at sum_master
  refine ⟨P', hP'0, hP'_inj, hno_all4, s_dir, hs1, ?_, ?_⟩
  · omega
  · omega

/-- Across all `17,605,043` error counts `268,435,457 ≤ e ≤ 286,040,499` (`e = 268,435,457 + j`,
`0 ≤ j ≤ 17,605,042`), any over-budget half-rate family (`p > 6,404`) yields an injective
gcd-reduced four-tuple `P' : Fin 4 → F[X]` (`P' 0 = 0`, `fiberExcess ≤ 2`) with
`2,147,483,621 - 12 * j ≤ 10 * maxTupleDegree P'`, hence `193,622,312 ≤ maxTupleDegree P'`. -/
theorem four_head_min_reduced_degree {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [Nonempty I] [DecidableEq I] {p : ℕ} [CharP F p] (hp : 6404 < p)
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 536870912 δ u) {j : ℕ} (hj : j ≤ 17605042)
    (hn : Fintype.card I = 1073741824)
    (ht : ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊ = 805306367 - j)
    (hG : 1073741824 < fam.G.card) :
    ∃ P' : Fin 4 → F[X], P' 0 = 0 ∧ Function.Injective P' ∧
      (∀ x : I, fiberExcess dom P' x ≤ 2) ∧
      maxTupleDegree P' ≤ 536870910 ∧
      2147483621 - 12 * j ≤ 10 * maxTupleDegree P' ∧
      193622312 ≤ maxTupleDegree P' := by
  obtain ⟨H, hH, hH4, hG_eq, hcores, ⟨a, ha, b, hb, hab, hdet, hdir⟩, _⟩ :=
    four_collinear_cover_interval hp fam (e := 268435457 + j) (t := 805306367 - j)
      hn (by omega) (by omega) ht hG
  obtain ⟨P', hP'0, hinj, hfib2, s_dir, hs1, hsd_deg, hmaster⟩ :=
    four_head_coincidence_score_bound fam hn H hH hH4 hG_eq.le
      (fun L hL => (hcores L hL).2) a b ha hb hab hdet hdir
  have hfib_sum := sum_fiberExcess_le_six_mul_deg dom P' hinj
  refine ⟨P', hP'0, hinj, hfib2, by omega, by omega, by omega⟩

#print axioms quartic_nonlinear_population
#print axioms quartic_linear_secant
#print axioms quartic_primitive_surface
#print axioms quartic_family_cap
#print axioms quartic_eps_bound
#print axioms second_prime_floor_upgrade
#print axioms four_collinear_cover_interval
#print axioms sum_fiberExcess_le_six_mul_deg
#print axioms four_head_coincidence_score_bound
#print axioms four_head_min_reduced_degree

end ArkLib.ProximityGap.Frontier.CarbonMCAP1HalfQuarticInterval
