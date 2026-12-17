/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineResidualAccounting
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSharedPrice

/-! # One companion-degree budget for all large assigned factors

Small assignments pay only their value degree. Large assignments divide the
same companion, so their actual plane degrees have a single shared budget.
Repeated primary factors and scalar content are retained by the factor cover.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLineSharedAccounting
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
variable [Field F] [Finite F] [DecidableEq F] [Field K]

theorem residual_shared_degree {dom : I ↪ F} {d n t : ℕ} {δ : ℝ≥0}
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
    (α β : ℕ) (hβ : L ≤ β)
    (hcap : ∀ (W : ℕ) (f : K[X][X][X]) (G : Finset F), Irreducible f →
      2 ≤ f.natDegree → f ∣ Q₁ → f ∣ Q₂ → TotalDegreeLe f s₂ → weight d f ≤ W →
      W ≤ W₁ → W = W₁ - (Q₁.natDegree - f.natDegree) * d → f.natDegree ≤ b₁ → G ⊆ G0 → L < G.card →
      (∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) →
      G.card ≤ α * Bivariate.totalDegree f + β * f.natDegree) :
    G0.card ≤ s₁ + α * s₂ + β * Q₁.natDegree := by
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
  have hEach : ∀ f ∈ Fset, (assign f).card ≤ α * mass f + β * f.natDegree := by
    intro f hf
    have hdegpos := (hFmem f hf).2.1
    by_cases hsmall : (assign f).card ≤ L
    · have hh : β ≤ β * f.natDegree := by
        simpa using Nat.mul_le_mul_left β hdegpos
      exact (hsmall.trans (hβ.trans hh)).trans (Nat.le_add_left _ _)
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
    simpa only [mass, ite_eq_left hlarge] using hcap _ f (assign f) (hFmem f hf).1 hb2
      (hFdvdQ₁ f hf) hfQ₂ hfTot hfWt (Nat.sub_le _ _) rfl hfDegLe (hAsubG0 f hf) hlarge
          (hAroot f hf)
  have hsumPrice := shared_allocation Fset natDegree mass (fun f => (assign f).card)
    α β l s₂ hsum hmass hEach
  have hE : G0.card = E₀.card + G₁.card := by
    have h := Finset.card_sdiff_add_card_eq_card hE₀sub
    dsimp only [G₁]; omega
  rw [hE, hAcard]
  dsimp only [l] at hsumPrice
  omega

end Residual
#print axioms residual_shared_degree
end ArkLib.ProximityGap.Frontier.ReceivedLineSharedAccounting
