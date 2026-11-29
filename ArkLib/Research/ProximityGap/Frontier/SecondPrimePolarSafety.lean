/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PolarNonlinearComponentCap
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeRatesAssembly

/-! # Second-prime MCA safety at rates `1/2` and `1/4` from the polar component price

This module turns the polar nonlinear component cap of `PolarNonlinearComponentCap` into
kernel-checked MCA safety at length `n = 2^30` with bad-label budget `2^31` (the budget of the
second designated prime). It certifies the two production windows of
`docs/research/proximity-gap/tangent-polar-windows.md` and two slightly larger windows found by
re-optimizing the surface shapes in the same pipeline.

## What is proved

1. `guarded_polar_component_cap`: for every pair of polar parameters `(s, a)`, the price
   `guardedPolarPrice s a` satisfies `TwoSurfaceFactorAccounting.NonlinearComponentCap`. The price
   is `0` on the vacuous range `W < b d` or `m < b` (no factor of value degree `b`, total degree
   at most `m` and weight at most `W` exists), `polarLogDerivPrice s a` when the arithmetic
   hypotheses of `polar_logarithmic_component_cap_of_le_max` hold (`a ≤ s`, the Veronese
   determinant gap, `m (m - 1) ≤ max(A, b)`), and `logDerivPrice` otherwise.
2. `polar_badCount_le`: a generic two-surface assembly. From two interpolation counts, the head
   cutoff and core inequalities, and a finite allocation table for `guardedPolarPrice`, every
   bad-scalar family of a length-`2^30` received pair has at most the table's budget labels.
3. MCA safety on every injective length-`2^30` domain, at every positive interleaving width
   (`epsMCA ≤ 2^-128` at `e / 2^30` and `(e + 1) / 2^30 ≤ mcaDeltaStar`):
   * `half_polar_safety`: rate `1/2`, `e = 309,800,000`, shapes `(23, 32, 85457)` and
     `(46, 65, 1093)`, polar parameters `(8, 7)`, largest table count `2,101,561,132`;
   * `half_polar_safety_extended`: rate `1/2`, `e = 309,812,500`, shapes `(23, 32, 542798)` and
     `(37, 52, 1170)`, polar parameters `(9, 8)`, largest table count `2,144,399,201`;
   * `quarter_polar_safety`: rate `1/4`, `e = 529,350,000`, shapes `(18, 35, 27103)` and
     `(34, 68, 896)`, polar parameters `(7, 5)`, largest table count `2,136,814,778`;
   * `quarter_polar_safety_extended`: rate `1/4`, `e = 529,407,000`, shapes `(18, 35, 236515)`
     and `(30, 60, 935)`, polar parameters `(8, 6)`, largest table count `2,145,973,624`.

   The hypotheses are `2^31 * 2^128 ≤ |F|` and a characteristic above `(2 b₁ - 2)(r₁ t - 1)` for
   the primary shape `(r₁, b₁, s₁)` and agreement `t = 2^30 - e` (about `1.09 * 10^12` at rate
   `1/2` and `6.66 * 10^11` at rate `1/4`).
4. `second_prime_polar_rates`: the two extended windows for the literal `PrizeShapePrimeP30Second`
   subgroup codes.

The previous kernel-checked floors (`SecondPrimeUnconditionalSafety`) were `306,780,000` and
`525,150,000` errors.

## Proof

Each window uses two mixed-Hasse interpolation surfaces `(r, b, s)` (vanishing order, value
degree, total scalar/value degree), the factor accounting engine
`TwoSurfaceFactorAccounting.two_surface_accounting_simple` with the guarded price, the head cutoff
`L = b₁ s₂ + b₂ s₁ + 1` (`max` with `⌊e / 256⌋ + 1` for the first quarter-rate window), and the
kernel-checked head bounds of `SecondPrimeEighthAssembly`: at most `e + 1` labels per affine head,
and three or more large heads are collinear and bounded through the core union with core size
`c = t - ⌊e / L⌋`. The finite allocation over every head count and factor-degree partition is
checked by `decide +kernel` against the budget `2^31`.

## What this does not do

These are lower bounds on `mcaDeltaStar` only; no first failure is determined. The written
second-prime floors of `docs/research/proximity-gap/full-prize-review.md` (`313,250,001` and
`534,425,001`) use further arguments that are not assembled here. Within this two-surface
pipeline the primary shapes `(23, 32)` and `(18, 35)` need a total degree `s₁` that grows without
bound as `e` approaches about `309.81` and `529.41` million errors, which pushes the cutoff `L` and
the cost of linear factors past the budget; a scan of neighbouring shapes found no larger window
(see `docs/research/proximity-gap/second-prime-polar-safety.md`). The rate-`1/8` window of the
tangent-polar note (`671,088,639` errors) coincides with the existing kernel-checked rate-`1/8`
floor of `SecondPrimeUnconditionalSafety`, so it is not repeated.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.SecondPrimePolarSafety

open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open ArkLib.ProximityGap.Frontier.TwoSurfaceFactorAccounting
open ArkLib.ProximityGap.Frontier.GeneralLinearFactorExtraction
open ArkLib.ProximityGap.Frontier.WeightedSylvesterDegree
open ArkLib.ProximityGap.Frontier.SecondPrimeEighthAssembly
open ArkLib.ProximityGap.Frontier.HalfPredecessorBadEventRichPointBridge
open ArkLib.ProximityGap.Frontier.HalfPredecessorLineCoreGeometry
open ArkLib.ProximityGap.Frontier.HalfPredecessorSecantLines
open ArkLib.ProximityGap.Frontier.SecondPrimeQuarticInterpolation
open ArkLib.ProximityGap.Frontier.HalfSuccessorJetInterpolation
open scoped NNReal ENNReal

/-! ## The guarded polar component price -/

/-- Per-component price for fixed polar parameters `(s, a)`: `0` on the vacuous range,
`polarLogDerivPrice s a` under the arithmetic hypotheses of
`PolarNonlinearComponentCap.polar_logarithmic_component_cap_of_le_max`, and `logDerivPrice`
otherwise. -/
def guardedPolarPrice (s a : ℕ) (n d t W m b : ℕ) : ℕ :=
  if W < b * d ∨ m < b then 0
  else if a ≤ s ∧
      (0 < s → (a + 2).choose 3 * n + (s * (s + 1) * (s + 2) / 3) * d <
        a * (s + 2).choose 2 * t) ∧
      m * (m - 1) ≤ max ((2 * b - 2) * W - b * (b - 1) * d) b then
    PolarNonlinearComponentCap.polarLogDerivPrice s a n d t W m b
  else LogarithmicComponentCap.logDerivPrice n d t W m b

/-- The guarded polar price is a valid nonlinear component cap for every `(s, a)`. -/
theorem guarded_polar_component_cap (s a : ℕ) :
    NonlinearComponentCap (guardedPolarPrice s a) := by
  intro K I _ _ _ _ _ dom u₀ u₁ d t W m F hFirr hb hTot hWt hJ hchar S q hq hF0 hAgree
  have hlc := leadingCoeff_ne_zero.mpr hFirr.ne_zero
  have hlc2 := leadingCoeff_ne_zero.mpr hlc
  have hlc3 := leadingCoeff_ne_zero.mpr hlc2
  have hm := hTot F.natDegree _ _ hlc3
  have hw := hWt F.natDegree _ _ hlc3
  have hnv : ¬ (W < F.natDegree * d ∨ m < F.natDegree) := by
    rintro (h | h)
    · exact absurd (le_trans (Nat.le_add_left _ _) hw) (Nat.not_le.mpr h)
    · exact absurd (le_trans (Nat.le_add_left _ _) hm) (Nat.not_le.mpr h)
  unfold guardedPolarPrice
  rw [ite_eq_right hnv]
  split_ifs with hg
  · exact PolarNonlinearComponentCap.polar_logarithmic_component_cap_of_le_max dom u₀ u₁ F hFirr
      hb hTot hWt hJ hg.1 hg.2.1 hg.2.2 hchar S q hq hF0 hAgree
  · exact LogarithmicComponentCap.logarithmic_component_cap dom u₀ u₁ F hFirr hb hTot hWt hJ
      hchar S q hq hF0 hAgree

/-! ## Interpolation surfaces -/

/-- `HalfSuccessorJetInterpolation.exists_surface` as a trivariate surface with its support. -/
theorem surface_of_count {K : Type} [Field K] {ι : Type*} [Fintype ι]
    (dom : ι ↪ K) (u v : ι → K) {r b s d t : ℕ} (hr : 0 < r) (ht : 0 < t) (hs : r ≤ s + 1)
    (hcount : Fintype.card ι * Fintype.card (JetRows s r) <
      Fintype.card (Monomials s b d (r * t))) :
    ∃ Q : Polynomial (Polynomial K[X]), Q ≠ 0 ∧
      (∀ j h x, ((Q.coeff j).coeff h).coeff x ≠ 0 → j ≤ b ∧ h + j ≤ s ∧ x + j * d < r * t) ∧
      ∀ z : K, ∀ q : K[X], q.natDegree ≤ d → ∀ B : Finset ι, t ≤ B.card →
        (∀ x ∈ B, q.eval (dom x) = u x + z * v x) → Q.eval₂ (evalRingHom (C z)) q = 0 := by
  obtain ⟨c, hc, _, hf⟩ := exists_surface dom u v hr ht hs hcount
  refine ⟨surface c, surface_ne_zero hc, fun _ _ _ h => surface_support c h, ?_⟩
  intro z q hq B hB hg
  rw [surface_eval]
  exact hf z q hq B hB hg

/-! ## Generic two-surface polar assembly at length `2^30` -/

/-- Labels on `j` large affine heads: `j (e + 1)` for `j < 3`, otherwise also the collinear
core-union bound for cores of size at least `c` with pairwise overlap at most `d`. -/
def polarHead (e d c j : ℕ) : ℕ :=
  if j < 3 then j * (e + 1)
  else
    let denom := c + (j - 1) * d
    let U := (j * c ^ 2 + denom - 1) / denom
    min (j * (e + 1)) (j * 1073741824 - (j - 1) * U)

/-- Label price of a primary factor of value degree `b`, when the primary factors of positive value
degree have total value degree `l` and `j` of them are large heads (primary vanishing order `r₁`,
companion total degree `s₂`, head cutoff `L`, polar parameters `(ps, pa)`). -/
def polarCost (d t L r₁ s₂ ps pa l j b : ℕ) : ℕ :=
  if b ≤ 1 then L
  else max L (guardedPolarPrice ps pa 1073741824 d t (r₁ * t - 1 - (l - b) * d) (s₂ - j) b)

/-- A finite allocation table bounds every partition of the non-head value degree. -/
theorem polar_allocation {ι : Type*} (S : Finset ι) (deg labels : ι → ℕ)
    {e d c t L r₁ b₁ s₁ s₂ ps pa B l j : ℕ}
    (htable : ∀ l : Fin (b₁ + 1), ∀ j : Fin (l.val + 1), ∀ b : Fin (l.val - j.val + 1),
      s₁ + polarHead e d c j.val ≤ B ∧
      (0 < b.val → (l.val - j.val) * polarCost d t L r₁ s₂ ps pa l.val j.val b.val ≤
        b.val * (B - (s₁ + polarHead e d c j.val))))
    (hl : l ≤ b₁) (hj : j ≤ l) (hpos : ∀ a ∈ S, 0 < deg a)
    (hdeg : ∑ a ∈ S, deg a = l - j)
    (hcost : ∀ a ∈ S, labels a ≤ polarCost d t L r₁ s₂ ps pa l j (deg a)) :
    s₁ + polarHead e d c j + ∑ a ∈ S, labels a ≤ B := by
  have hbase : s₁ + polarHead e d c j ≤ B :=
    (htable ⟨l, show l < b₁ + 1 by omega⟩ ⟨j, show j < l + 1 by omega⟩
      ⟨0, show 0 < l - j + 1 by omega⟩).1
  by_cases hz : l - j = 0
  · have hemp : S = ∅ := by
      by_contra hne
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 := Finset.single_le_sum (f := deg) (fun _ _ => Nat.zero_le _) ha
      rw [hdeg, hz] at h1
      exact (hpos a ha).not_ge h1
    simpa [hemp] using hbase
  · apply TangentHeadWindows.sum_prices S deg labels (Nat.pos_of_ne_zero hz) hbase hdeg
    intro a ha
    have h1 := Finset.single_le_sum (f := deg) (fun _ _ => Nat.zero_le _) ha
    rw [hdeg] at h1
    have hrow : (l - j) * polarCost d t L r₁ s₂ ps pa l j (deg a) ≤
        deg a * (B - (s₁ + polarHead e d c j)) :=
      (htable ⟨l, show l < b₁ + 1 by omega⟩ ⟨j, show j < l + 1 by omega⟩
        ⟨deg a, show deg a < l - j + 1 by omega⟩).2 (hpos a ha)
    exact (Nat.mul_le_mul_left _ (hcost a ha)).trans hrow

section Assembly

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Generic two-surface assembly with the guarded polar price at length `2^30`: primary and
companion shapes `(r₁, b₁, s₁)`, `(r₂, b₂, s₂)` with positive interpolation counts, witness degree
at most `d`, agreement `t = 2^30 - e`, head cutoff `L`, core size `c`, polar parameters `(ps, pa)`
and a finite allocation table with budget `B`. -/
theorem polar_badCount_le (d t e L c r₁ b₁ s₁ r₂ b₂ s₂ ps pa B : ℕ)
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom (d + 1) δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : max ((2 * b₁ - 2) * (r₁ * t - 1)) b₁ < ringChar F)
    (hte : t + e = 1073741824) (ht0 : 0 < t)
    (hr₁ : 0 < r₁) (hs₁ : r₁ ≤ s₁ + 1) (hr₂ : 0 < r₂) (hs₂r : r₂ ≤ s₂ + 1)
    (hcnt₁ : 1073741824 * Fintype.card (JetRows s₁ r₁) <
      Fintype.card (Monomials s₁ b₁ d (r₁ * t)))
    (hcnt₂ : 1073741824 * Fintype.card (JetRows s₂ r₂) <
      Fintype.card (Monomials s₂ b₂ d (r₂ * t)))
    (hL : b₁ * s₂ + b₂ * s₁ ≤ L) (hL0 : 0 < L)
    (hdt : d < t) (hJ : 1073741824 * d < t ^ 2) (hs₂ : 1 ≤ s₂) (hs₂L : s₂ < L + 1)
    (hLinGap : (s₂ * (L + 1 - s₂) + 3 * (L + 1) * (s₂ - 1)) * 1073741824 <
      (L + 1) * (L + 1 - s₂) * (t - d))
    (hc : c ≤ t - e / L) (hover : 1073741824 + 2 * d < 3 * c)
    (htable : ∀ l : Fin (b₁ + 1), ∀ j : Fin (l.val + 1), ∀ b : Fin (l.val - j.val + 1),
      s₁ + polarHead e d c j.val ≤ B ∧
      (0 < b.val → (l.val - j.val) * polarCost d t L r₁ s₂ ps pa l.val j.val b.val ≤
        b.val * (B - (s₁ + polarHead e d c j.val)))) :
    fam.G.card ≤ B := by
  classical
  have : Infinite (RatFunc F) := ratFunc_infinite F
  let φ := ratFuncHom F
  let domK : I ↪ RatFunc F := dom.trans ⟨φ, φ.injective⟩
  have hcnt₁' : Fintype.card I * Fintype.card (JetRows s₁ r₁) <
      Fintype.card (Monomials s₁ b₁ d (r₁ * t)) := by
    rw [hn]; exact hcnt₁
  have hcnt₂' : Fintype.card I * Fintype.card (JetRows s₂ r₂) <
      Fintype.card (Monomials s₂ b₂ d (r₂ * t)) := by
    rw [hn]; exact hcnt₂
  obtain ⟨Q₁, hQ₁ne, hQ₁supp, hQ₁root⟩ := surface_of_count domK
    (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) hr₁ ht0 hs₁ hcnt₁'
  obtain ⟨Q₂, hQ₂ne, hQ₂supp, hQ₂root⟩ := surface_of_count domK
    (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) hr₂ ht0 hs₂r hcnt₂'
  obtain ⟨hQ₁Deg, hQ₁Tot, hQ₁Wt⟩ := surface_bounds_of_support hQ₁supp
  obtain ⟨hQ₂Deg, hQ₂Tot, _⟩ := surface_bounds_of_support hQ₂supp
  have hrootGen (Q : (RatFunc F)[X][X][X])
      (hQr : ∀ z : RatFunc F, ∀ q : (RatFunc F)[X], q.natDegree ≤ d →
        ∀ B : Finset I, t ≤ B.card →
        (∀ x ∈ B, q.eval (domK x) = φ (u 0 x) + z * φ (u 1 x)) →
        Q.eval₂ (evalRingHom (C z)) q = 0) :
      ∀ z ∈ fam.G, Q.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0 := by
    intro z hz
    refine hQr (φ z) ((fam.q z).map φ)
      (natDegree_map_le.trans (by have := fam.degree_lt z hz; omega))
      (fullAgreement dom (u 0) (u 1) z (fam.q z)) (ht.trans (fam.threshold_le z hz)) ?_
    intro x hx
    have hag := (Finset.mem_filter.mp hx).2
    simpa only [domK, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      eval_map_apply, map_add, map_mul] using congrArg φ hag
  have hComp := companion_dvd_of_resultant φ fam Q₁ Q₂ hQ₁ne hQ₁Deg hQ₁Tot hQ₂Deg hQ₂Tot
    (hrootGen Q₂ hQ₂root) hL
  obtain ⟨l, H, S, labels, hl, hHsub, hHle, hHrich, hSpos, hSdeg, hTot, hEach⟩ :=
    two_surface_accounting_simple φ fam hn ht hdt hJ hs₂ hs₂L
      Q₁ Q₂ hQ₁ne hQ₂ne hQ₁Deg hQ₁Tot hQ₁Wt hQ₂Tot
      (hrootGen Q₁ hQ₁root) hComp hLinGap (guarded_polar_component_cap ps pa)
      (char_ok_of_ringChar_gt hchar)
  have hHbd : (H.biUnion (pointsOn fam)).card ≤ polarHead e d c H.card := by
    by_cases hlt3 : H.card < 3
    · unfold polarHead
      simp only [hlt3, ↓reduceIte]
      exact Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun h hh =>
          line_occupancy_le_e_add_one fam hn ht hte (hHsub hh)).trans_eq (by simp))
    · have hcoreAll : ∀ h ∈ H, c ≤ (jointCore dom (u 0) (u 1) h.1 h.2).card := fun h hh =>
        hc.trans (rich_head_core_ge fam hn ht hte hL0 (hHsub hh) (hHrich h hh))
      obtain ⟨a, b, hab, hcoll⟩ :=
        collinear_of_three_core_overflow fam hn H hHsub (by omega) hcoreAll (by omega)
      have hcol := collinear_union_cap fam (by omega) hn ht hte H hHsub a b hab hcoll hcoreAll
      have hd1 : d + 1 - 1 = d := by omega
      simp only [hd1] at hcol
      unfold polarHead
      simp only [hlt3, ↓reduceIte]
      exact hcol
  have hAlloc := polar_allocation S natDegree labels htable hl hHle hSpos hSdeg
    (fun f hf => hEach f hf)
  omega

end Assembly

/-! ## Rate `1/2` at `309,800,000` errors (the tangent-polar window) -/

section HalfWindow

/-- Interpolation count for the rate-`1/2` primary shape `(23, 32, 85457)`. -/
theorem half_count₁ :
    1073741824 * Fintype.card (JetRows 85457 23) <
      Fintype.card (Monomials 85457 32 536870911 (23 * 763941824)) := by
  simp only [JetRows, Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  decide +kernel

/-- Interpolation count for the rate-`1/2` companion shape `(46, 65, 1093)`. -/
theorem half_count₂ :
    1073741824 * Fintype.card (JetRows 1093 46) <
      Fintype.card (Monomials 1093 65 536870911 (46 * 763941824)) := by
  simp only [JetRows, Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  decide +kernel

set_option maxRecDepth 100000 in
/-- Allocation table at rate `1/2`, `309,800,000` errors (`L = 5,589,682`, `c = 763,941,769`). -/
theorem half_table : ∀ l : Fin (32 + 1), ∀ j : Fin (l.val + 1), ∀ b : Fin (l.val - j.val + 1),
    85457 + polarHead 309800000 536870911 763941769 j.val ≤ 2147483648 ∧
    (0 < b.val → (l.val - j.val) *
        polarCost 536870911 763941824 5589682 23 1093 8 7 l.val j.val b.val ≤
      b.val * (2147483648 - (85457 + polarHead 309800000 536870911 763941769 j.val))) := by
  decide +kernel

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Rate-`1/2` (`e = 309,800,000`) bad-scalar family cap `≤ 2^31`. -/
theorem half_polar_badCount_le
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 536870912 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 763941824 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : (2 * 32 - 2) * (23 * 763941824 - 1) < ringChar F) :
    fam.G.card ≤ 2147483648 :=
  polar_badCount_le 536870911 763941824 309800000 5589682 763941769 23 32 85457 46 65 1093 8 7
    2147483648 fam hn ht (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) half_count₁ half_count₂ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) half_table

/-- Rate-`1/2` safety through `309,800,000` errors and `mcaDeltaStar ≥ 309,800,001 / 2^30` on every
injective length-`2^30` domain and every positive interleaving width. -/
theorem half_polar_safety
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : (2 * 32 - 2) * (23 * 763941824 - 1) < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 29) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((309800000 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((309800001 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  refine safety_of_badCount_le (k := 2 ^ 29) (e := 309800000) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 763941824 ≤
      ⌈(1 - ((309800000 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact half_polar_badCount_le _ hn ht hchar

end HalfWindow

/-! ## Rate `1/2` at `309,812,500` errors (re-optimized shapes) -/

section HalfExtended

/-- Interpolation count for the primary shape `(23, 32, 542798)` at `t = 763,929,324`. -/
theorem half_ext_count₁ :
    1073741824 * Fintype.card (JetRows 542798 23) <
      Fintype.card (Monomials 542798 32 536870911 (23 * 763929324)) := by
  simp only [JetRows, Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  decide +kernel

/-- Interpolation count for the companion shape `(37, 52, 1170)` at `t = 763,929,324`. -/
theorem half_ext_count₂ :
    1073741824 * Fintype.card (JetRows 1170 37) <
      Fintype.card (Monomials 1170 52 536870911 (37 * 763929324)) := by
  simp only [JetRows, Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  decide +kernel

set_option maxRecDepth 100000 in
/-- Allocation table at rate `1/2`, `309,812,500` errors (`L = 28,262,937`, `c = 763,929,314`). -/
theorem half_ext_table :
    ∀ l : Fin (32 + 1), ∀ j : Fin (l.val + 1), ∀ b : Fin (l.val - j.val + 1),
    542798 + polarHead 309812500 536870911 763929314 j.val ≤ 2147483648 ∧
    (0 < b.val → (l.val - j.val) *
        polarCost 536870911 763929324 28262937 23 1170 9 8 l.val j.val b.val ≤
      b.val * (2147483648 - (542798 + polarHead 309812500 536870911 763929314 j.val))) := by
  decide +kernel

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Rate-`1/2` (`e = 309,812,500`) bad-scalar family cap `≤ 2^31`. -/
theorem half_ext_polar_badCount_le
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 536870912 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 763929324 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : (2 * 32 - 2) * (23 * 763929324 - 1) < ringChar F) :
    fam.G.card ≤ 2147483648 :=
  polar_badCount_le 536870911 763929324 309812500 28262937 763929314 23 32 542798 37 52 1170 9 8
    2147483648 fam hn ht (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) half_ext_count₁ half_ext_count₂ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) half_ext_table

/-- Rate-`1/2` safety through `309,812,500` errors and `mcaDeltaStar ≥ 309,812,501 / 2^30` on every
injective length-`2^30` domain and every positive interleaving width. -/
theorem half_polar_safety_extended
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : (2 * 32 - 2) * (23 * 763929324 - 1) < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 29) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((309812500 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((309812501 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  refine safety_of_badCount_le (k := 2 ^ 29) (e := 309812500) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 763929324 ≤
      ⌈(1 - ((309812500 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact half_ext_polar_badCount_le _ hn ht hchar

end HalfExtended

/-! ## Rate `1/4` at `529,350,000` errors (the tangent-polar window) -/

section QuarterWindow

/-- Interpolation count for the rate-`1/4` primary shape `(18, 35, 27103)`. -/
theorem quarter_count₁ :
    1073741824 * Fintype.card (JetRows 27103 18) <
      Fintype.card (Monomials 27103 35 268435455 (18 * 544391824)) := by
  simp only [JetRows, Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  decide +kernel

/-- Interpolation count for the rate-`1/4` companion shape `(34, 68, 896)`. -/
theorem quarter_count₂ :
    1073741824 * Fintype.card (JetRows 896 34) <
      Fintype.card (Monomials 896 68 268435455 (34 * 544391824)) := by
  simp only [JetRows, Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  decide +kernel

set_option maxRecDepth 100000 in
/-- Allocation table at rate `1/4`, `529,350,000` errors (`L = 2,067,774`, `c = 544,391,569`). -/
theorem quarter_table :
    ∀ l : Fin (35 + 1), ∀ j : Fin (l.val + 1), ∀ b : Fin (l.val - j.val + 1),
    27103 + polarHead 529350000 268435455 544391569 j.val ≤ 2147483648 ∧
    (0 < b.val → (l.val - j.val) *
        polarCost 268435455 544391824 2067774 18 896 7 5 l.val j.val b.val ≤
      b.val * (2147483648 - (27103 + polarHead 529350000 268435455 544391569 j.val))) := by
  decide +kernel

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Rate-`1/4` (`e = 529,350,000`) bad-scalar family cap `≤ 2^31`. -/
theorem quarter_polar_badCount_le
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 268435456 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 544391824 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : (2 * 35 - 2) * (18 * 544391824 - 1) < ringChar F) :
    fam.G.card ≤ 2147483648 :=
  polar_badCount_le 268435455 544391824 529350000 2067774 544391569 18 35 27103 34 68 896 7 5
    2147483648 fam hn ht (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) quarter_count₁ quarter_count₂ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) quarter_table

/-- Rate-`1/4` safety through `529,350,000` errors and `mcaDeltaStar ≥ 529,350,001 / 2^30` on every
injective length-`2^30` domain and every positive interleaving width. -/
theorem quarter_polar_safety
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : (2 * 35 - 2) * (18 * 544391824 - 1) < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 28) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((529350000 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((529350001 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  refine safety_of_badCount_le (k := 2 ^ 28) (e := 529350000) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 544391824 ≤
      ⌈(1 - ((529350000 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact quarter_polar_badCount_le _ hn ht hchar

end QuarterWindow

/-! ## Rate `1/4` at `529,407,000` errors (re-optimized shapes) -/

section QuarterExtended

/-- Interpolation count for the primary shape `(18, 35, 236515)` at `t = 544,334,824`. -/
theorem quarter_ext_count₁ :
    1073741824 * Fintype.card (JetRows 236515 18) <
      Fintype.card (Monomials 236515 35 268435455 (18 * 544334824)) := by
  simp only [JetRows, Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  decide +kernel

/-- Interpolation count for the companion shape `(30, 60, 935)` at `t = 544,334,824`. -/
theorem quarter_ext_count₂ :
    1073741824 * Fintype.card (JetRows 935 30) <
      Fintype.card (Monomials 935 60 268435455 (30 * 544334824)) := by
  simp only [JetRows, Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  decide +kernel

set_option maxRecDepth 100000 in
/-- Allocation table at rate `1/4`, `529,407,000` errors (`L = 14,223,626`, `c = 544,334,787`). -/
theorem quarter_ext_table :
    ∀ l : Fin (35 + 1), ∀ j : Fin (l.val + 1), ∀ b : Fin (l.val - j.val + 1),
    236515 + polarHead 529407000 268435455 544334787 j.val ≤ 2147483648 ∧
    (0 < b.val → (l.val - j.val) *
        polarCost 268435455 544334824 14223626 18 935 8 6 l.val j.val b.val ≤
      b.val * (2147483648 - (236515 + polarHead 529407000 268435455 544334787 j.val))) := by
  decide +kernel

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Rate-`1/4` (`e = 529,407,000`) bad-scalar family cap `≤ 2^31`. -/
theorem quarter_ext_polar_badCount_le
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 268435456 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 544334824 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : (2 * 35 - 2) * (18 * 544334824 - 1) < ringChar F) :
    fam.G.card ≤ 2147483648 :=
  polar_badCount_le 268435455 544334824 529407000 14223626 544334787 18 35 236515 30 60 935 8 6
    2147483648 fam hn ht (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) quarter_ext_count₁ quarter_ext_count₂ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) quarter_ext_table

/-- Rate-`1/4` safety through `529,407,000` errors and `mcaDeltaStar ≥ 529,407,001 / 2^30` on every
injective length-`2^30` domain and every positive interleaving width. -/
theorem quarter_polar_safety_extended
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : (2 * 35 - 2) * (18 * 544334824 - 1) < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 28) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((529407000 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((529407001 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  refine safety_of_badCount_le (k := 2 ^ 28) (e := 529407000) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 544334824 ≤
      ⌈(1 - ((529407000 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact quarter_ext_polar_badCount_le _ hn ht hchar

end QuarterExtended

/-! ## Literal specialization to `PrizeShapePrimeP30Second` -/

section SecondPrimeLiteral

open ArkLib.ProximityGap.KKH26 ArkLib.ProximityGap.PrizeShapePrimeP30Second

local instance : Fact P.Prime := ⟨prime_P⟩

private theorem second_prime_card_ge : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card (ZMod P) := by
  rw [ZMod.card]; decide

private theorem second_prime_ringChar : ringChar (ZMod P) = P := ZMod.ringChar_zmod_n P

/-- Literal `PrizeShapePrimeP30Second` MCA safety at rate `1/4` through `529,407,000` errors and
at rate `1/2` through `309,812,500` errors, at every positive interleaving width. -/
theorem second_prime_polar_rates (width : ℕ) [NeZero width] :
    let C4 := (evalCode g (2 ^ 30) (2 ^ 28 - 1)) ^⋈ (Fin width)
    let C2 := (evalCode g (2 ^ 30) (2 ^ 29 - 1)) ^⋈ (Fin width)
    (epsMCA (F := ZMod P) C4 ((529407000 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((529407001 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤
        mcaDeltaStar (F := ZMod P) C4 (1 / (2 : ℝ≥0∞) ^ 128)) ∧
    (epsMCA (F := ZMod P) C2 ((309812500 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((309812501 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤
        mcaDeltaStar (F := ZMod P) C2 (1 / (2 : ℝ≥0∞) ^ 128)) := by
  have hg := KKH26RegimeSplit.ne_zero_of_orderOf_eq orderOf_g
  let dom := KKH26RegimeSplit.powDomain g orderOf_g hg
  dsimp only
  rw [KKH26RegimeSplit.evalCode_eq_reedSolomon g orderOf_g hg (2 ^ 28 - 1),
    KKH26RegimeSplit.evalCode_eq_reedSolomon g orderOf_g hg (2 ^ 29 - 1)]
  exact ⟨quarter_polar_safety_extended dom (Fintype.card_fin _) second_prime_card_ge
      (by rw [second_prime_ringChar]; decide) width,
    half_polar_safety_extended dom (Fintype.card_fin _) second_prime_card_ge
      (by rw [second_prime_ringChar]; decide) width⟩

end SecondPrimeLiteral

#print axioms guarded_polar_component_cap
#print axioms polar_badCount_le
#print axioms half_table
#print axioms half_ext_table
#print axioms quarter_table
#print axioms quarter_ext_table
#print axioms half_polar_safety
#print axioms half_polar_safety_extended
#print axioms quarter_polar_safety
#print axioms quarter_polar_safety_extended
#print axioms second_prime_polar_rates

end ArkLib.ProximityGap.Frontier.SecondPrimePolarSafety
