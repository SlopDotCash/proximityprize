/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineResidualAccounting
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineLossPrice

/-! # One plane-degree and positive-loss budget for actual factor assignments

The same distinct factor set receives both resources. Small assignments retain
their cost; repeated factors and scalar content remain in the parent. The
positive loss budget is proved from actual avoiding polynomial sections.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLineLossAccounting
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

open ReceivedLineResidualAccounting ReceivedLineSharedPrice
section Residual
variable {I F K : Type} [Fintype I] [Nonempty I]
variable [Field F] [Finite F] [DecidableEq F] [Field K] [DecidableEq K]

theorem residual_shared_loss {dom : I ↪ F} {d n t : ℕ} {δ : ℝ≥0}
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
    (domK : I ↪ K) (uK vK : I → K) (e R scale α β γ : ℕ)
    (hβ : scale * L ≤ β)
    (hcontact : R ≤ ∑ x, ReceivedLineHeightDiscount.receivedOrder Q₁ (domK x) (uK x) (vK x))
    (hresultant : b₁ * s₂ + s₁ * Q₂.natDegree ≤ L)
    (hq : ∀ z ∈ G0, ((fam.q z).map φ).natDegree ≤ d)
    (herr : ∀ z ∈ G0, (Finset.univ.filter fun x =>
      ((fam.q z).map φ).eval (domK x) ≠ uK x + φ z * vK x).card ≤ e)
    (hcap : ∀ (W : ℕ) (f : K[X][X][X]) (G : Finset F), Irreducible f →
      2 ≤ f.natDegree → f ∣ Q₁ → f ∣ Q₂ → TotalDegreeLe f s₂ → weight d f ≤ W →
      W ≤ W₁ → W = W₁ - (Q₁.natDegree - f.natDegree) * d → f.natDegree ≤ b₁ → G ⊆ G0 → L < G.card →
      (∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) →
      scale * G.card ≤ α * Bivariate.totalDegree f + β * f.natDegree +
        γ * (weight d f + e * f.natDegree - ∑ x,
          ReceivedLineHeightDiscount.receivedOrder f (domK x) (uK x) (vK x))) :
    scale * G0.card ≤ scale * s₁ + α * s₂ + β * Q₁.natDegree +
      γ * (W₁ + e * Q₁.natDegree - R) := by
  classical
  let _ := Fintype.ofFinite F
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
  let l := Q₁.natDegree
  have hsum : ∑ f ∈ Fset, f.natDegree ≤ l := hFsumDeg.trans hP₁deg.le
  have hl : l ≤ b₁ := hQ₁Deg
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
  let big := Fset.filter fun f => L < (assign f).card
  let mass := fun f => if L < (assign f).card then Bivariate.totalDegree f else 0
  have hbigDiv : ∀ f ∈ big, f ∣ Q₂ := by
    intro f hf
    obtain ⟨hf, hlarge⟩ := Finset.mem_filter.mp hf
    exact hComp f (assign f) (hFmem f hf).1 (hFmem f hf).2.1
      (hFdvdQ₁ f hf) (hAsubG0 f hf) hlarge (hAroot f hf)
  have hprodDiv : (∏ f ∈ big, f) ∣ Q₂ :=
    prod_nonassociated_dvd big
      (fun f hf => (hFmem f (Finset.mem_filter.mp hf).1).1) hbigDiv
      (fun f hf g hg hne => hFnon f (Finset.mem_filter.mp hf).1 g
        (Finset.mem_filter.mp hg).1 hne)
  have hmass : ∑ f ∈ Fset, mass f ≤ s₂ := by
    have heq : ∑ f ∈ Fset, mass f = ∑ f ∈ big, Bivariate.totalDegree f := by
      simp only [mass, big, Finset.sum_filter]
    rw [heq]
    obtain ⟨hP, _, hm, _⟩ := prod_degrees_and_weight big
      (fun f hf => hFne f (Finset.mem_filter.mp hf).1) d
    obtain ⟨R, hR⟩ := hprodDiv
    have ht := totalDegree_le_of_totalDegreeLe hQ₂Tot
    rw [hR, Bivariate.totalDegree_mul hP (right_ne_zero_of_mul (hR ▸ hQ₂)), hm] at ht
    omega
  let debt := fun f : K[X][X][X] => weight d f + e * f.natDegree-
    ∑ x, ReceivedLineHeightDiscount.receivedOrder f (domK x) (uK x) (vK x)
  let paid := fun f => if L < (assign f).card then debt f else 0
  have hbigTot : ∀ f ∈ big, TotalDegreeLe f s₂ := by
    intro f hf
    exact ReceivedLineCofactorSelection.totalDegreeLe_of_dvd Q₂ f hQ₂ (hbigDiv f hf) hQ₂Tot
  have hlargeCut : ∀ f ∈ big, f.natDegree * s₁ + Q₁.natDegree * s₂ < (assign f).card := by
    intro f hf
    obtain ⟨hfF,hlarge⟩ := Finset.mem_filter.mp hf
    have hfd := natDegree_le_of_dvd (hbigDiv f hf) hQ₂
    have h1 := Nat.mul_le_mul_right s₁ hfd
    have h2 := Nat.mul_le_mul_right s₂ hQ₁Deg
    nlinarith only [h1,h2,hresultant,hlarge]
  have hdebt : ∑ f ∈ Fset, paid f ≤ W₁ + e * Q₁.natDegree - R := by
    have hh := ReceivedLineSharedLoss.shared_positive_loss φ Q₁ hQ₁ big
      (fun f hf => (hFmem f (Finset.mem_filter.mp hf).1).1)
      (fun f hf => (hFmem f (Finset.mem_filter.mp hf).1).2.1)
      (fun f hf => hFdvdQ₁ f (Finset.mem_filter.mp hf).1)
      (fun f hf g hg hne => hFnon f (Finset.mem_filter.mp hf).1 g (Finset.mem_filter.mp hg).1 hne)
      s₂ s₁ hbigTot hQ₁Tot assign (fun z => (fam.q z).map φ)
      (fun f hf => hAroot f (Finset.mem_filter.mp hf).1) hlargeCut domK uK vK d e
      (fun f hf z hz => hq z (hAsubG0 f (Finset.mem_filter.mp hf).1 hz))
      (fun f hf z hz => herr z (hAsubG0 f (Finset.mem_filter.mp hf).1 hz))
    have heq : ∑ f ∈ Fset, paid f = ∑ f ∈ big, debt f := by
      simp only [paid, big, Finset.sum_filter]
    rw [heq]
    have hn : ((∑ f ∈ big, debt f : ℕ) : ℤ) ≤ (debt Q₁ : ℤ) := by
      simp only [Nat.cast_sum, debt, ReceivedLineSharedHeight.natural_loss]
      exact hh
    have hhN : ∑ f ∈ big, debt f ≤ debt Q₁ := by exact_mod_cast hn
    exact hhN.trans (by dsimp only [debt]; omega)
  have hEach : ∀ f ∈ Fset, scale * (assign f).card ≤ α * mass f + β * f.natDegree + γ * paid f := by
    intro f hf
    have hdegpos := (hFmem f hf).2.1
    by_cases hsmall : (assign f).card ≤ L
    · have hh : β ≤ β * f.natDegree := by
        simpa using Nat.mul_le_mul_left β hdegpos
      exact ((Nat.mul_le_mul_left scale hsmall).trans (hβ.trans hh)).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    have hlarge : L < (assign f).card := by omega
    have hfQ₂ : f ∣ Q₂ := hbigDiv f (Finset.mem_filter.mpr ⟨hf, hlarge⟩)
    have hfTot : TotalDegreeLe f s₂ := by
      have hQ₂t := totalDegree_le_of_totalDegreeLe hQ₂Tot
      obtain ⟨R, hR⟩ := hfQ₂
      have hRne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ₂)
      have hft : Bivariate.totalDegree f ≤ s₂ := by
        rw [hR, Bivariate.totalDegree_mul (hFne f hf) hRne] at hQ₂t
        omega
      exact fun j hj => (totalDegreeLe_self f j hj).trans hft
    have hb2 : 2 ≤ f.natDegree := by
      by_contra hle
      obtain ⟨h, hhMem, hsub⟩ := linear_factor_is_head_of_gap φ fam hs₂ hs₂L hdt hn ht
        hLinGap f (hFmem f hf).1 (by omega) hfTot (assign f) (hAsubG f hf) hlarge (hAroot f hf)
      have := hNoHead h hhMem (assign f) (hAsubG0 f hf) hsub
      omega
    have hfWt := divisor_weight_cap Q₁ f hQ₁ (hFdvdQ₁ f hf) d W₁ hQ₁Wt
    have hfDegLe : f.natDegree ≤ b₁ :=
      (Finset.single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) hf).trans (hsum.trans hl)
    simpa only [mass, paid, debt, ite_eq_left hlarge] using hcap _ f (assign f) (hFmem f hf).1 hb2
      (hFdvdQ₁ f hf) hfQ₂ hfTot hfWt (Nat.sub_le _ _) rfl hfDegLe
      (hAsubG0 f hf) hlarge (hAroot f hf)
  have hsumPrice := ReceivedLineLossPrice.allocate Fset (fun f => (assign f).card)
    mass natDegree paid scale α β γ s₂ l (W₁ + e * Q₁.natDegree - R) hmass hsum hdebt hEach
  have hE : G0.card = E₀.card + G₁.card := by
    have h := Finset.card_sdiff_add_card_eq_card hE₀sub
    dsimp only [G₁]; omega
  rw [hE, hAcard, Nat.mul_add]
  dsimp only [l] at hsumPrice
  nlinarith only [hsumPrice, Nat.mul_le_mul_left scale hE₀card]

end Residual
#print axioms residual_shared_loss
end ArkLib.ProximityGap.Frontier.ReceivedLineLossAccounting
