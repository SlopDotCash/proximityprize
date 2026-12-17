/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeAnchoredPipeline
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineFactorHeight

/-! # Received-line accounting for arbitrary primary multiplicities

This exposes the original primary divisor to every nonlinear price. It is a
consumer theorem, not a new numerical MCA cutoff. The proof follows the existing
factor cover and disjoint assignment; it never assumes a square-free primary.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLineResidualAccounting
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

/-- Removing one occurrence leaves every other occurrence in the quotient.
This is the residual weight bound with the actual parent degree. -/
theorem divisor_weight_cap {K : Type} [Field K] (Q f : K[X][X][X])
    (hQ : Q ≠ 0) (hf : f ∣ Q) (d W : ℕ) (hW : weight d Q ≤ W) :
    weight d f ≤ W - (Q.natDegree - f.natDegree) * d := by
  obtain ⟨R, rfl⟩ := hf
  have hfn : f ≠ 0 := left_ne_zero_of_mul hQ
  have hRn : R ≠ 0 := right_ne_zero_of_mul hQ
  have hlead := coeff_weight_le d R
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hRn)))
  rw [weight_mul d f R hfn hRn] at hW
  rw [natDegree_mul hfn hRn, Nat.add_sub_cancel_left]
  omega

/-- Proportional prices need only a degree upper bound. Repeated factors in
the primary do not create extra labels and do not have to be square-free. -/
theorem sum_prices_le {ι : Type*} (S : Finset ι) (value cost : ι → ℕ) {R B A : ℕ}
    (hR : 0 < R) (hA : A ≤ B) (he : ∑ i ∈ S, value i ≤ R)
    (h : ∀ i ∈ S, R * cost i ≤ value i * (B - A)) : A + ∑ i ∈ S, cost i ≤ B := by
  have hh := sum_le_sum h
  rw [← mul_sum, ← sum_mul] at hh
  have hx := hh.trans (Nat.mul_le_mul_right (B - A) he)
  have hh' := Nat.le_of_mul_le_mul_left hx hR
  omega

section Residual

variable {I F K : Type} [Fintype I] [Nonempty I]
variable [Field F] [Finite F] [DecidableEq F] [Field K]

/-- Every residual nonlinear price receives divisibility in the actual primary.
The primary can have arbitrary repeated factors and coordinate content. Distinct
factor ownership, scalar-content exceptions, linear factors and the companion
cut are all retained from `SecondPrimeAnchoredPipeline.residual_accounting_local`. -/
theorem residual_accounting_with_primary {dom : I ↪ F} {d n t : ℕ} {δ : ℝ≥0}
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
    (hcap : ∀ (W : ℕ) (f : K[X][X][X]) (G : Finset F), Irreducible f → 2 ≤ f.natDegree → f ∣ Q₁ →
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
      exact hcap _ f (assign f) (hFmem f hf).1 hb2 (hFdvdQ₁ f hf)
        (hfTot_of_dvd hfQ₂) hfWt (Nat.sub_le _ _)
        hfDegLe (hAsubG0 f hf) (hAroot f hf)

/-- Every residual nonlinear price receives divisibility in the actual primary.
The primary can have arbitrary repeated factors and coordinate content. Distinct
factor ownership, scalar-content exceptions, linear factors and the companion
cut are all retained from `SecondPrimeAnchoredPipeline.residual_accounting_local`. -/
theorem residual_accounting_actual_degree {dom : I ↪ F} {d n t : ℕ} {δ : ℝ≥0}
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
    (hcap : ∀ (W : ℕ) (f : K[X][X][X]) (G : Finset F), Irreducible f → 2 ≤ f.natDegree → f ∣ Q₁ →
      TotalDegreeLe f s₂ → weight d f ≤ W → W ≤ W₁ → f.natDegree ≤ b₁ → G ⊆ G0 →
      (∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) →
      G.card ≤ price W f.natDegree) :
    ∃ (l : ℕ) (S : Finset K[X][X][X]) (labels : K[X][X][X] → ℕ),
      l = Q₁.natDegree ∧ l ≤ b₁ ∧ (∀ f ∈ S, 0 < f.natDegree) ∧ (∑ f ∈ S, f.natDegree ≤ l) ∧
      G0.card ≤ s₁ + ∑ f ∈ S, labels f ∧
      (∀ f ∈ S, labels f ≤
        if f.natDegree ≤ 1 then L
        else max L (price (W₁ - (l - f.natDegree) * d) f.natDegree)) := by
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
  refine ⟨l, Fset, fun f => (assign f).card, rfl, hl, fun f hf => (hFmem f hf).2.1, hsum, ?_, ?_⟩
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
        divisor_weight_cap Q₁ f hQ₁ (hFdvdQ₁ f hf) d W₁ hQ₁Wt
      have hfDegLe : f.natDegree ≤ b₁ :=
        (Finset.single_le_sum (f := natDegree) (fun _ _ => Nat.zero_le _) hf).trans (hsum.trans hl)
      exact hcap _ f (assign f) (hFmem f hf).1 hb2 (hFdvdQ₁ f hf)
        (hfTot_of_dvd hfQ₂) hfWt (Nat.sub_le _ _)
        hfDegLe (hAsubG0 f hf) (hAroot f hf)

end Residual
#print axioms divisor_weight_cap
#print axioms sum_prices_le
#print axioms residual_accounting_actual_degree
#print axioms residual_accounting_with_primary
end ArkLib.ProximityGap.Frontier.ReceivedLineResidualAccounting
