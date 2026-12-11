/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeConditionedPipeline
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeAnchoredPolar

/-! # The conditioned pipeline with anchored triangle determinants

`SecondPrimeConditionedPipeline.pipeline_badCount_le` prices every residual nonlinear factor by the
unanchored stacked polar price. Once `p ≥ 1` heads have been removed, up to two of them can serve
as fixed polynomial rows of the triangle (`s = a = 1`) tangent determinant
(`SecondPrimeAnchoredPolar.anchored_component_cap_of_totalDegree_gt`): their rows have denominator
one and lose at most `t - c` agreements each. This module proves the same generic bound as
`pipeline_badCount_le` with the residual price

`resPrice levels pa Λ = min (chainPrice levels) (anchoredExtraPrice 1 1 pa Λ)` (when the triangle gap
`n + 2d + Λ < 3t` and the characteristic guard hold), `pa = min(p, 2)`, `Λ = pa (t - c)`.

## What is proved

1. `residual_accounting_local`: `SecondPrimeResidualAccounting.residual_accounting` with the
   nonlinear price supplied as a hypothesis about the factors of the actual primary and subsets of
   the remaining labels (so that a price depending on the chosen anchors can be used).
2. `resPrice_local`: the local cap for `resPrice`, from `SecondPrimeLevelPrice.chainPrice_cap` and
   the anchored cap with the chosen removed heads as anchors.
3. `anchored_pipeline_badCount_le`: the generic bad-count bound.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.SecondPrimeAnchoredPipeline

open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open ArkLib.ProximityGap.Frontier.TwoSurfaceFactorAccounting
open ArkLib.ProximityGap.Frontier.GeneralLinearFactorExtraction
open ArkLib.ProximityGap.Frontier.SecondPrimePrimitiveSurface
open ArkLib.ProximityGap.Frontier.SecondPrimeCoordinateWeight
open ArkLib.ProximityGap.Frontier.WeightedSylvesterDegree
open ArkLib.ProximityGap.Frontier.SecondPrimeEighthAssembly
open ArkLib.ProximityGap.Frontier.HalfPredecessorBadEventRichPointBridge
open ArkLib.ProximityGap.Frontier.HalfPredecessorLineCoreGeometry
open ArkLib.ProximityGap.Frontier.HalfPredecessorSecantLines
open ArkLib.ProximityGap.Frontier.SecondPrimeLevelPrice
open ArkLib.ProximityGap.Frontier.SecondPrimeResidualAccounting
open ArkLib.ProximityGap.Frontier.SecondPrimeConditionedPipeline
open ArkLib.ProximityGap.Frontier.SecondPrimeAnchoredPolar
open scoped NNReal ENNReal

/-- The residual price with `pa` anchors of total loss at most `Λ`. -/
def resPrice (levels : List (ℕ × ℕ)) (pa Λ n d t W m b : ℕ) : ℕ :=
  if W < b * d ∨ m < b then 0
  else if 0 < pa ∧ (1 + 2).choose 3 * n + (1 * (1 + 1) * (1 + 2) / 3) * d + 1 * Λ <
      1 * (1 + 2).choose 2 * t ∧
      m * (m - 1) ≤ max ((2 * b - 2) * W - b * (b - 1) * d) b then
    min (chainPrice levels n d t W m b) (anchoredExtraPrice 1 1 pa Λ n d t W m b)
  else chainPrice levels n d t W m b

/-- Residual label price of a primary factor of value degree `b` (anchored version). -/
def costA (n d t c L : ℕ) (prim comp : Shape) (p : ℕ) (levels : List (ℕ × ℕ)) (l b : ℕ) : ℕ :=
  if b ≤ 1 then L
  else max L (resPrice levels (min p 2) (min p 2 * (t - c)) n d t
    (prim.weight t d p - 1 - (l - b) * d) comp.s b)

section Residual

variable {I F K : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F] [Field K] [Infinite K]

/-- `residual_accounting` with a local nonlinear price hypothesis. -/
theorem residual_accounting_local {dom : I ↪ F} {d n t : ℕ} {δ : ℝ≥0}
    {u : WordStack F (Fin 2) I} (φ : F →+* K)
    (fam : BadScalarRichPointFamily dom (d + 1) δ u) (G0 : Finset F) (hG0 : G0 ⊆ fam.G)
    (hn : Fintype.card I = n) (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hdt : d < t)
    {b₁ s₁ W₁ s₂ L : ℕ} (hs₂ : 1 ≤ s₂) (hs₂L : s₂ < L + 1)
    (Q₁ Q₂ : K[X][X][X]) (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (hQ₁Deg : Q₁.natDegree ≤ b₁) (hQ₁Tot : TotalDegreeLe Q₁ s₁) (hQ₁Wt : weight d Q₁ ≤ W₁)
    (hQ₂Tot : TotalDegreeLe Q₂ s₂)
    (hQ₁Root : ∀ z ∈ G0, Q₁.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0)
    (hComp : ∀ (f : K[X][X][X]) (G : Finset F), Irreducible f → 0 < f.natDegree → f ∣ Q₁ →
      G ⊆ G0 → L < G.card →
      (∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) → f ∣ Q₂)
    (hLinGap : (s₂ * (L + 1 - s₂) + 3 * (L + 1) * (s₂ - 1)) * n <
      (L + 1) * (L + 1 - s₂) * (t - d))
    (hNoHead : ∀ h ∈ lineParameters fam, ∀ G ⊆ G0, G ⊆ pointsOn fam h → G.card ≤ L)
    {price : ℕ → ℕ → ℕ}
    (hcap : ∀ (W : ℕ) (f : K[X][X][X]) (G : Finset F), Irreducible f → 2 ≤ f.natDegree →
      TotalDegreeLe f s₂ → weight d f ≤ W → W ≤ W₁ → f.natDegree ≤ b₁ → G ⊆ G0 →
      (∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) →
      G.card ≤ price W f.natDegree) :
    ∃ (l : ℕ) (S : Finset K[X][X][X]) (labels : K[X][X][X] → ℕ),
      l ≤ b₁ ∧ (∀ f ∈ S, 0 < f.natDegree) ∧ (∑ f ∈ S, f.natDegree = l) ∧
      G0.card ≤ s₁ + ∑ f ∈ S, labels f ∧
      (∀ f ∈ S, labels f ≤
        if f.natDegree ≤ 1 then L
        else max L (price (W₁ - (l - f.natDegree) * d) f.natDegree)) := by
  classical
  have hQ₁CoeffDeg : ∀ j, (Q₁.coeff j).natDegree ≤ s₁ := by
    intro j
    by_cases hj : Q₁.coeff j = 0
    · simp [hj]
    · have := hQ₁Tot j hj; omega
  obtain ⟨P₁, E₀, hP₁ne, hP₁prim, hP₁dvd, hP₁deg, hE₀sub, hE₀card, hP₁root⟩ :=
    primitive_surface φ hQ₁ G0 (fun z => (fam.q z).map φ) s₁ hQ₁CoeffDeg hQ₁Root
  obtain ⟨Fset, hFmem, hFnon, hFprodDvd, hFsumDeg, hFcov⟩ :=
    nonassociated_factor_cover P₁ hP₁ne hP₁prim
  have hFne : ∀ f ∈ Fset, f ≠ 0 := fun f hf => (hFmem f hf).1.ne_zero
  have hFdvdQ₁ : ∀ f ∈ Fset, f ∣ Q₁ := fun f hf => (hFmem f hf).2.2.trans hP₁dvd
  have hFprodDvdQ₁ : (∏ f ∈ Fset, f) ∣ Q₁ := hFprodDvd.trans hP₁dvd
  let l := ∑ f ∈ Fset, f.natDegree
  have hl : l ≤ b₁ := hFsumDeg.trans (hP₁deg.le.trans hQ₁Deg)
  let G₁ := G0 \ E₀
  have hG₁cov : ∀ z ∈ G₁, ∃ f ∈ Fset, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0 := by
    intro z hz
    obtain ⟨hzG, hzE⟩ := Finset.mem_sdiff.mp hz
    exact hFcov (φ z) ((fam.q z).map φ) (hP₁root z hzG hzE)
  obtain ⟨assign, hAsub, hAroot, _, hAcard⟩ :=
    exists_disjoint_assignment G₁ Fset
      (fun z f => f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) hG₁cov
  have hAsubG0 : ∀ f ∈ Fset, assign f ⊆ G0 := fun f hf =>
    (hAsub f hf).trans Finset.sdiff_subset
  have hAsubG : ∀ f ∈ Fset, assign f ⊆ fam.G := fun f hf => (hAsubG0 f hf).trans hG0
  refine ⟨l, Fset, fun f => (assign f).card, hl, fun f hf => (hFmem f hf).2.1, rfl, ?_, ?_⟩
  · have hE : G0.card = E₀.card + G₁.card := by
      have h := Finset.card_sdiff_add_card_eq_card hE₀sub
      dsimp only [G₁]; omega
    rw [hE, hAcard]
    exact Nat.add_le_add_right hE₀card _
  intro f hf
  have hdegpos := (hFmem f hf).2.1
  have hfTot_of_dvd (hfQ₂ : f ∣ Q₂) : TotalDegreeLe f s₂ := by
    have hQ₂t := totalDegree_le_of_totalDegreeLe hQ₂Tot
    obtain ⟨R, hR⟩ := hfQ₂
    have hRne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ₂)
    have hft : Bivariate.totalDegree f ≤ s₂ := by
      rw [hR, Bivariate.totalDegree_mul (hFne f hf) hRne] at hQ₂t
      omega
    exact fun j hj => (totalDegreeLe_self f j hj).trans hft
  by_cases hfDeg1 : f.natDegree ≤ 1
  · simp only [hfDeg1, ↓reduceIte]
    by_contra hbig
    push Not at hbig
    have hfQ₂ : f ∣ Q₂ := hComp f (assign f) (hFmem f hf).1 hdegpos (hFdvdQ₁ f hf)
      (hAsubG0 f hf) hbig (hAroot f hf)
    obtain ⟨h, hhMem, hsub⟩ := linear_factor_is_head_of_gap φ fam hs₂ hs₂L hdt hn ht hLinGap
      f (hFmem f hf).1 (by omega) (hfTot_of_dvd hfQ₂) (assign f) (hAsubG f hf) hbig (hAroot f hf)
    have := hNoHead h hhMem (assign f) (hAsubG0 f hf) hsub
    omega
  · simp only [hfDeg1, ↓reduceIte]
    have hb2 : 2 ≤ f.natDegree := by omega
    by_cases hsmall : (assign f).card ≤ L
    · exact hsmall.trans (le_max_left _ _)
    · push Not at hsmall
      apply le_trans _ (le_max_right _ _)
      have hfQ₂ : f ∣ Q₂ := hComp f (assign f) (hFmem f hf).1 hdegpos (hFdvdQ₁ f hf)
        (hAsubG0 f hf) hsmall (hAroot f hf)
      have hfWt : weight d f ≤ W₁ - (l - f.natDegree) * d :=
        (factor_weight_le_residual hQ₁ Fset hFne hFprodDvdQ₁ d hf).trans
          (Nat.sub_le_sub_right hQ₁Wt _)
      have hfDegLe : f.natDegree ≤ b₁ :=
        (Finset.single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) hf).trans hl
      exact hcap _ f (assign f) (hFmem f hf).1 hb2 (hfTot_of_dvd hfQ₂) hfWt (Nat.sub_le _ _)
        hfDegLe (hAsubG0 f hf) (hAroot f hf)

/-- The anchored cap of `SecondPrimeAnchoredPolar` for the labels of a family on an irreducible
surface, with anchors given over the base field. -/
theorem anchored_population_le {dom : I ↪ F} {d : ℕ} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (φ : F →+* K) (fam : BadScalarRichPointFamily dom (d + 1) δ u)
    {t W m pa Λ : ℕ} (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (f : K[X][X][X]) (hIrr : Irreducible f) (hb : 2 ≤ f.natDegree)
    (hTot : TotalDegreeLe f m) (hWt : weight d f ≤ W)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max (max ((2 * f.natDegree - 2) * W - f.natDegree * (f.natDegree - 1) * d)
        f.natDegree) (m * (m - 1)) → (r : K) ≠ 0)
    (hpa : pa ≤ 1 + 1) (hpa' : pa < (1 + 2).choose 2)
    (anc : Fin pa → F[X] × F[X]) (hanc : Function.Injective anc)
    (hanc_deg : ∀ i, (anc i).1.natDegree ≤ d ∧ (anc i).2.natDegree ≤ d)
    (Sanc : Fin pa → Finset I) (lanc : Fin pa → ℕ)
    (hanc_ag : ∀ i, ∀ x ∈ Sanc i, (anc i).1.eval (dom x) = u 0 x ∧ (anc i).2.eval (dom x) = u 1 x)
    (hanc_en : ∀ i, t ≤ (Sanc i).card + lanc i) (hΛ : ∑ i, lanc i ≤ Λ)
    (hgap : (1 + 2).choose 3 * Fintype.card I + (1 * (1 + 1) * (1 + 2) / 3) * d + 1 * Λ <
      1 * (1 + 2).choose 2 * t)
    (G : Finset F) (hG : G ⊆ fam.G)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) :
    G.card ≤ anchoredExtraPrice 1 1 pa Λ (Fintype.card I) d t W m f.natDegree := by
  classical
  let φEmb : F ↪ K := ⟨φ, φ.injective⟩
  let domK : I ↪ K := dom.trans φEmb
  let u₀K : I → K := fun x => φ (u 0 x)
  let u₁K : I → K := fun x => φ (u 1 x)
  let S : Finset K := G.map φEmb
  let qK : K → K[X] := Function.extend φ (fun z => (fam.q z).map φ) (fun _ => 0)
  have hqK (z : F) : qK (φ z) = (fam.q z).map φ := φ.injective.extend_apply _ _ z
  have hcard : S.card = G.card := Finset.card_map φEmb
  rw [← hcard]
  let ancK : Fin pa → K[X] × K[X] := fun i => ((anc i).1.map φ, (anc i).2.map φ)
  have hancK : Function.Injective ancK := by
    intro i j hij
    apply hanc
    simp only [ancK, Prod.mk.injEq] at hij
    exact Prod.ext (Polynomial.map_injective φ φ.injective hij.1)
      (Polynomial.map_injective φ φ.injective hij.2)
  have hm_gt : ∃ j i, (f.coeff j).coeff i ≠ 0 ∧ 1 * (1 - 1) < i + j := by
    refine ⟨f.natDegree, (f.coeff f.natDegree).natDegree, ?_, by omega⟩
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hIrr.ne_zero)
  refine anchored_component_cap_of_totalDegree_gt domK u₀K u₁K f hIrr hb
    (coeff_totalDegree_of_totalDegreeLe hTot) (coeff_weight_of_weight_le hWt) le_rfl hpa hpa'
    ancK hancK (fun i => ⟨natDegree_map_le.trans (hanc_deg i).1,
      natDegree_map_le.trans (hanc_deg i).2⟩) Sanc lanc ?ag hanc_en hΛ hgap hchar hm_gt S qK
    ?hq ?hF0 ?hAgree
  case hq =>
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    change (qK (φ z)).natDegree ≤ d
    rw [hqK z]
    have hdeg := fam.degree_lt z (hG hz)
    exact natDegree_map_le.trans (by omega)
  case hF0 =>
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    change f.eval₂ (evalRingHom (C (φ z))) (qK (φ z)) = 0
    rw [hqK z]
    exact hroot z hz
  case hAgree =>
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    change t ≤ (Finset.univ.filter fun x =>
      (qK (φ z)).eval (φ (dom x)) = φ (u 0 x) + φ z * φ (u 1 x)).card
    rw [hqK z]
    have hsub : fullAgreement dom (u 0) (u 1) z (fam.q z) ⊆
        Finset.univ.filter fun x => ((fam.q z).map φ).eval (φ (dom x)) =
          φ (u 0 x) + φ z * φ (u 1 x) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rw [eval_map_apply]
      have hag := (Finset.mem_filter.mp hx).2
      simpa only [map_add, map_mul] using congrArg φ hag
    exact (ht.trans (fam.threshold_le z (hG hz))).trans (Finset.card_le_card hsub)
  case ag =>
    intro i x hx
    obtain ⟨hA, hB⟩ := hanc_ag i x hx
    refine ⟨?_, ?_⟩
    · change ((anc i).1.map φ).eval (φ (dom x)) = φ (u 0 x)
      rw [eval_map_apply, hA]
    · change ((anc i).2.map φ).eval (φ (dom x)) = φ (u 1 x)
      rw [eval_map_apply, hB]

end Residual

section Pipeline

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- **Generic conditioned two-surface bound with anchored triangle determinants.** Same hypotheses
as `SecondPrimeConditionedPipeline.pipeline_badCount_le`, with the residual table priced by
`costA` (anchors: `min(p, 2)` of the chosen removed heads, total loss at most `min(p, 2) (t - c)`). -/
theorem anchored_pipeline_badCount_le (n d t e H c J pmax B : ℕ) (prim comp : ℕ → Shape)
    (L : ℕ → ℕ) (levels : ℕ → List (ℕ × ℕ)) (headCap : ℕ → ℕ)
    {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom (d + 1) δ u)
    (hn : Fintype.card I = n) (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hte : t + e = n) (hdt : d < t) (hJt : n * d < t ^ 2)
    (hH : 0 < H) (hc : c ≤ t - e / H) (hover : n + 2 * d < 3 * c)
    (hJ : n < (J * c ^ 2 + (c + (J - 1) * d) - 1) / (c + (J - 1) * d))
    (hheads : ∀ j < J, headMass n e d c j ≤ headCap (min j pmax))
    (hshape : ∀ p < pmax + 1, (prim p).ok n d t c p ∧ (comp p).ok n d t c p)
    (hcut : ∀ p < pmax + 1, H ≤ L p ∧
      (prim p).b * (comp p).s + (comp p).b * (prim p).s ≤ L p ∧
      1 ≤ (comp p).s ∧ (comp p).s < L p + 1 ∧
      ((comp p).s * (L p + 1 - (comp p).s) + 3 * (L p + 1) * ((comp p).s - 1)) * n <
        (L p + 1) * (L p + 1 - (comp p).s) * (t - d))
    (hchar : ∀ p < pmax + 1,
      max ((2 * (prim p).b - 2) * ((prim p).weight t d p - 1)) (prim p).b < ringChar F)
    (htable : ∀ p < pmax + 1, ∀ l < (prim p).b + 1, ∀ b < l + 1,
      headCap p + (prim p).s ≤ B ∧
      (0 < b → l * costA n d t c (L p) (prim p) (comp p) p (levels p) l b ≤
        b * (B - (headCap p + (prim p).s)))) :
    fam.G.card ≤ B := by
  classical
  have : Infinite (RatFunc F) := ratFunc_infinite F
  let φ := ratFuncHom F
  let domK : I ↪ RatFunc F := dom.trans ⟨φ, φ.injective⟩
  -- Step 1: the removed heads.
  let R := (lineParameters fam).filter fun h => H < (pointsOn fam h).card
  let G0 := fam.G \ R.biUnion (pointsOn fam)
  obtain ⟨hRcore', hNoHead⟩ := removed_heads fam hn ht hte hH
  have hRsub : R ⊆ lineParameters fam := Finset.filter_subset _ _
  have hRcore : ∀ h ∈ R, c ≤ (jointCore dom (u 0) (u 1) h.1 h.2).card :=
    fun h hh => hc.trans (hRcore' h hh)
  have hRJ : R.card < J := card_lt_of_union_overflow fam hn R hRsub hRcore hJ
  have hRmass := head_mass_le fam hn ht hte R hRsub hRcore hover
  have hcapR := hheads R.card hRJ
  -- Step 2: choose `p` removed heads and their cores.
  set p := min R.card pmax with hpdef
  have hp : p < pmax + 1 := by omega
  obtain ⟨heads, hinj, hmem⟩ := enumerate_finset R (m := p) (min_le_left _ _)
  let Cr : Fin p → Finset I := fun i => jointCore dom (u 0) (u 1) (heads i).1 (heads i).2
  have hCc : ∀ i, c ≤ (Cr i).card := fun i => hRcore _ (hmem i)
  have hCd : ∀ i j, i ≠ j → (Cr i ∩ Cr j).card ≤ d := fun i j hij => by
    simpa using pairwise_core_inter_le fam (by omega) (hRsub (hmem i)) (hRsub (hmem j))
      (fun h => hij (hinj h))
  obtain ⟨own, hown, hsum, hsq, hmeet⟩ := ownership Cr hCc hCd
  have hmeetG0 : ∀ z ∈ G0,
      ∑ x ∈ fullAgreement dom (u 0) (u 1) z (fam.q z), own x ≤ p * d := by
    intro z hz
    obtain ⟨hzG, hzR⟩ := Finset.mem_sdiff.mp hz
    refine (hmeet _).trans ?_
    calc ∑ i, (fullAgreement dom (u 0) (u 1) z (fam.q z) ∩ Cr i).card
        ≤ ∑ _i : Fin p, d := by
          apply Finset.sum_le_sum
          intro i _
          have hdeg := lineParameter_degree_lt fam (hRsub (hmem i))
          have hqz := fam.degree_lt z hzG
          apply agreement_core_inter_le dom (u 0) (u 1) (fam.q z) (heads i).1 (heads i).2 z
            (by omega) (by omega) (by omega)
          intro heq
          exact hzR (Finset.mem_biUnion.mpr
            ⟨heads i, hmem i, (mem_pointsOn_iff fam _ z).mpr ⟨hzG, heq⟩⟩)
      _ = p * d := by simp
  have hrootGen (Q : (RatFunc F)[X][X][X])
      (hQr : ∀ z : RatFunc F, ∀ q : (RatFunc F)[X], q.natDegree ≤ d →
        ∀ S : Finset I, t ≤ S.card → ∑ x ∈ S, own x ≤ p * d →
        (∀ x ∈ S, q.eval (domK x) = φ (u 0 x) + z * φ (u 1 x)) →
        Q.eval₂ (evalRingHom (C z)) q = 0) :
      ∀ z ∈ G0, Q.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0 := by
    intro z hz
    have hzG := (Finset.mem_sdiff.mp hz).1
    refine hQr (φ z) ((fam.q z).map φ)
      (natDegree_map_le.trans (by have := fam.degree_lt z hzG; omega))
      (fullAgreement dom (u 0) (u 1) z (fam.q z)) (ht.trans (fam.threshold_le z hzG))
      (hmeetG0 z hz) ?_
    intro x hx
    have hag := (Finset.mem_filter.mp hx).2
    simpa only [domK, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      eval_map_apply, map_add, map_mul] using congrArg φ hag
  -- Step 3: the conditioned surfaces.
  obtain ⟨⟨hw1, hd1, hr1, hl1, hc1⟩, ⟨hw2, hd2, hr2, hl2, hc2⟩⟩ := hshape p hp
  obtain ⟨Q₁, hQ₁ne, hQ₁supp, hQ₁root⟩ := conditioned_surface (t := t) domK
    (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) own hown hsum hsq hw1 hd1 hr1 le_rfl
    (fun m hm => hl1 m (by omega)) (by rw [hn]; exact hc1)
  obtain ⟨Q₂, hQ₂ne, hQ₂supp, hQ₂root⟩ := conditioned_surface (t := t) domK
    (fun x => φ (u 0 x)) (fun x => φ (u 1 x)) own hown hsum hsq hw2 hd2 hr2 le_rfl
    (fun m hm => hl2 m (by omega)) (by rw [hn]; exact hc2)
  obtain ⟨hQ₁Deg, hQ₁Tot, hQ₁Wt⟩ := surface_bounds_of_support hQ₁supp
  obtain ⟨hQ₂Deg, hQ₂Tot, _⟩ := surface_bounds_of_support hQ₂supp
  obtain ⟨hLH, hLres, hs2, hs2L, hgap⟩ := hcut p hp
  have hComp := companion_dvd_on φ fam G0 Q₁ Q₂ hQ₁ne hQ₁Deg hQ₁Tot hQ₂Deg hQ₂Tot
    (hrootGen Q₂ hQ₂root) hLres
  have hNoHead' : ∀ h ∈ lineParameters fam, ∀ G ⊆ G0, G ⊆ pointsOn fam h → G.card ≤ L p :=
    fun h hh G hG hGh => (hNoHead h hh G hG hGh).trans hLH
  -- Step 4: the anchors and the local residual cap.
  set pa := min p 2 with hpadef
  have hpa_le : pa ≤ p := min_le_left _ _
  let anc : Fin pa → F[X] × F[X] := fun i => heads ⟨i.val, by omega⟩
  have hanc : Function.Injective anc := by
    intro i j hij
    have := hinj hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  let Sanc : Fin pa → Finset I := fun i => jointCore dom (u 0) (u 1) (anc i).1 (anc i).2
  let lanc : Fin pa → ℕ := fun i => t - (Sanc i).card
  have hanc_deg : ∀ i, (anc i).1.natDegree ≤ d ∧ (anc i).2.natDegree ≤ d := fun i => by
    obtain ⟨h1, h2⟩ := lineParameter_degree_lt fam (hRsub (hmem ⟨i.val, by omega⟩))
    exact ⟨Nat.le_of_lt_succ h1, Nat.le_of_lt_succ h2⟩
  have hanc_ag : ∀ i, ∀ x ∈ Sanc i,
      (anc i).1.eval (dom x) = u 0 x ∧ (anc i).2.eval (dom x) = u 1 x := fun i x hx => by
    have := (Finset.mem_filter.mp hx).2
    exact this
  have hanc_en : ∀ i, t ≤ (Sanc i).card + lanc i := fun i => by
    dsimp only [lanc]; omega
  have hΛ : ∑ i, lanc i ≤ pa * (t - c) := by
    calc ∑ i, lanc i ≤ ∑ _i : Fin pa, (t - c) := Finset.sum_le_sum fun i _ => by
          have := hRcore _ (hmem ⟨i.val, by omega⟩)
          dsimp only [lanc, Sanc, anc]; omega
      _ = pa * (t - c) := by simp
  have hcharK := char_ok_of_ringChar_gt (hchar p hp)
  have hcapLocal : ∀ (W : ℕ) (f : (RatFunc F)[X][X][X]) (G : Finset F), Irreducible f →
      2 ≤ f.natDegree → TotalDegreeLe f (comp p).s → weight d f ≤ W →
      W ≤ (prim p).weight t d p - 1 → f.natDegree ≤ (prim p).b → G ⊆ G0 →
      (∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) →
      G.card ≤ resPrice (levels p) pa (pa * (t - c)) n d t W (comp p).s f.natDegree := by
    intro W f G hIrr hb2 hTot hWt hWle hble hG hroot
    have hcharF : ∀ r : ℕ, 0 < r →
        r ≤ max ((2 * f.natDegree - 2) * W - f.natDegree * (f.natDegree - 1) * d) f.natDegree →
        (r : RatFunc F) ≠ 0 := by
      intro r hrpos hrle
      apply hcharK r hrpos
      have h1 : (2 * f.natDegree - 2) * W - f.natDegree * (f.natDegree - 1) * d ≤
          (2 * (prim p).b - 2) * ((prim p).weight t d p - 1) := by
        apply (Nat.sub_le _ _).trans
        exact Nat.mul_le_mul (by omega) hWle
      exact hrle.trans (max_le_max h1 hble)
    have hchain := nonlinear_population_le_of_cap (chainPrice_cap (levels p)) φ fam ht
      (hn ▸ hJt) f hIrr hb2 hTot hWt hcharF G (hG.trans Finset.sdiff_subset) hroot
    rw [hn] at hchain
    have hnv : ¬ (W < f.natDegree * d ∨ (comp p).s < f.natDegree) := by
      have hw := natDegree_mul_le_weight hIrr.ne_zero d
      have hlc := leadingCoeff_ne_zero.mpr hIrr.ne_zero
      have hts := hTot f.natDegree hlc
      omega
    unfold resPrice
    rw [if_neg hnv]
    split_ifs with hg
    · obtain ⟨hpa0, hgap3, hmm⟩ := hg
      refine le_min hchain ?_
      have hcharA : ∀ r : ℕ, 0 < r →
          r ≤ max (max ((2 * f.natDegree - 2) * W - f.natDegree * (f.natDegree - 1) * d)
            f.natDegree) ((comp p).s * ((comp p).s - 1)) → (r : RatFunc F) ≠ 0 :=
        fun r hr hle => hcharF r hr (hle.trans (max_le le_rfl hmm))
      have hanch := anchored_population_le φ fam ht f hIrr hb2 hTot hWt hcharA (by omega)
        (by simp only [Nat.choose_two_right]; omega) anc hanc hanc_deg Sanc lanc hanc_ag hanc_en
        hΛ (by rw [hn]; exact hgap3) G (hG.trans Finset.sdiff_subset) hroot
      rwa [hn] at hanch
    · exact hchain
  -- Step 5: residual factor accounting.
  obtain ⟨l, S, labels, hl, hSpos, hSdeg, hTot, hEach⟩ :=
    residual_accounting_local φ fam G0 Finset.sdiff_subset hn ht hdt hs2 hs2L Q₁ Q₂ hQ₁ne
      hQ₂ne hQ₁Deg hQ₁Tot hQ₁Wt hQ₂Tot (hrootGen Q₁ hQ₁root) hComp hgap hNoHead' hcapLocal
  -- Step 6: the finite allocation.
  have hbase := (htable p hp 0 (by omega) 0 (by omega)).1
  have hAlloc : headCap p + (prim p).s + ∑ f ∈ S, labels f ≤ B := by
    by_cases hz : l = 0
    · have hemp : S = ∅ := by
        by_contra hne
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h1 := Finset.single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) ha
        rw [hSdeg, hz] at h1
        exact (hSpos a ha).not_ge h1
      simpa [hemp] using hbase
    · apply TangentHeadWindows.sum_prices S natDegree labels (Nat.pos_of_ne_zero hz) hbase hSdeg
      intro f hf
      have h1 := Finset.single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) hf
      rw [hSdeg] at h1
      have hrow := (htable p hp l (by omega) f.natDegree (by omega)).2 (hSpos f hf)
      have hcf : labels f ≤ costA n d t c (L p) (prim p) (comp p) p (levels p) l f.natDegree :=
        hEach f hf
      exact (Nat.mul_le_mul_left _ hcf).trans hrow
  -- Step 7: combine.
  have hsplit : fam.G.card ≤ (R.biUnion (pointsOn fam)).card + G0.card := by
    have h1 : G0.card + (fam.G ∩ R.biUnion (pointsOn fam)).card = fam.G.card :=
      Finset.card_sdiff_add_card_inter fam.G (R.biUnion (pointsOn fam))
    have h2 : (fam.G ∩ R.biUnion (pointsOn fam)).card ≤ (R.biUnion (pointsOn fam)).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  omega

end Pipeline

#print axioms residual_accounting_local
#print axioms anchored_pipeline_badCount_le
#print axioms anchored_population_le

end ArkLib.ProximityGap.Frontier.SecondPrimeAnchoredPipeline
