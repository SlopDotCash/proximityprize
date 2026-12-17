/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaCount
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionCut

/-! # The pinned count of second-order regular bad MCA challenges in the region embedding

`fixed_center_region` is lane 27's `S16L27PinnedMca.fixed_center` for second-order stages with
the bidegree box replaced by the index-capped region `region α β (2g)`,
`α = max 1 (2h)`, `β = unitCost v`, `g = max 1 (W - 1)`, where `W` bounds the index
`b₁ + 2 b₂` of the stage equation. The initial hypersurface has affine degree at most
`regionDegree α β g h v ((W+1)/2)` there (`affineDegree_comap_region_le`), and the agreement cut
with `l` remaining Taylor coefficients is the image of a polynomial of degree `l`
(`jointCut_mem_region`, `exists_lift`). The count of the family is at most
`regionStage n k A v h W = regionDegree … * (k n / A)^3`.

This is step 1b of `sponsor-mca-interpolation-progress.md` in the form the pinned count uses. No
threshold is claimed.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30Region

open MvPolynomial PolynomialDifferential Finset
open ProximityGap.S16L27PinnedMca

noncomputable section

/-- The region degree of a second-order stage with height `h`, jet degree `v`, index `W`. -/
def stageDegree (v h W : ℕ) : ℕ :=
  regionDegree (max 1 (2 * h)) (PinnedJetCuts.unitCost v) (max 1 (W - 1)) h v ((W + 1) / 2)

/-- The pinned bound of one second-order regular stage in the region embedding. -/
def regionStage (n k A v h W : ℕ) : ℚ := (stageDegree v h W : ℚ) * price n A k ^ 3

theorem regionStage_nonneg (n k A v h W : ℕ) : 0 ≤ regionStage n k A v h W := by
  unfold regionStage price
  positivity

variable {E : Type*} [Field E]

theorem prod_linear_mem_region {α : Type*} (V : Finset α) (c : α → E) {a B G : ℕ}
    (hV : V.card ≤ a) :
    (∏ y ∈ V, (X none - C (c y)) : MvPolynomial (Option (Fin 3)) E) ∈
      restrictSupport E (region a B G) := by
  have hb := prod_linear_mem (r := 2) V c
  intro m hm
  have h1 := (mem_restrictBidegree.mp hb) m hm
  rw [some_degree_three] at h1
  refine ⟨h1.1.trans hV, by omega, by omega⟩

variable [IsAlgClosed E] {n : ℕ}

/-- The pinned count of second-order regular bad challenges with a fixed centre off the grid, in
the index-capped region embedding. -/
theorem fixed_center_region (dom : Fin n ↪ E) (u₀ u₁ : Fin n → E)
    (Q : DifferentialPolynomial (Polynomial E) 2) {k A v h W : ℕ}
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hjet : jetTotalDegree Q ≤ v) (hheight : CoeffNatDegreeLE Q h)
    (hidx : Q.weightedTotalDegree (indexWeight 3) ≤ W)
    (hreg : 2 * max 1 (W - 1) ≤ PinnedJetCuts.unitCost v)
    (hcase : 2 * max 1 (W - 1) < PinnedJetCuts.unitCost v ∨ v ≤ 2 * ((W + 1) / 2))
    (hbin : ∀ i, 2 < i → i < k → (i.choose 2 : E) ≠ 0)
    (hesc : (((n - k) / max 1 (2 * h) + 2 : ℕ) : ℚ) ≤ price n A k)
    (ξ : E) (hoff : ∀ i, dom i ≠ ξ)
    (S : Finset E) (W' : E → Polynomial E)
    (hdeg : ∀ z ∈ S, (W' z).degree < k)
    (hsol : ∀ z ∈ S, differentialSpecialization (challengeSpecialization Q z) (W' z) = 0)
    (hsep : ∀ z ∈ S, jetEvaluation (separant (challengeSpecialization Q z) (Fin.last 2)) ξ
      (polynomialJet ξ (W' z)) ≠ 0)
    (hA : ∀ z ∈ S, A ≤ {i | (W' z).eval (dom i) = u₀ i + z * u₁ i}.ncard)
    (hgraph : ∀ U : Finset (Fin n), U.card = k → ∃ P₀ P₁ : Polynomial E,
      (∀ (z : E) (P : Polynomial E), P.degree < k →
        (∀ i ∈ U, P.eval (dom i) = u₀ i + z * u₁ i) → P = P₀ + Polynomial.C z * P₁) ∧
      ∀ z ∈ S, W' z = P₀ + Polynomial.C z * P₁ → ∃ i, (W' z).eval (dom i) = u₀ i + z * u₁ i ∧
        ¬ (P₀.eval (dom i) = u₀ i ∧ P₁.eval (dom i) = u₁ i)) :
    (S.card : ℚ) ≤ regionStage n k A v h W := by
  classical
  set a := max 1 (2 * h) with ha_def
  set b := PinnedJetCuts.unitCost v with hb_def
  set g := max 1 (W - 1) with hg_def
  have ha : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hg : 0 < g := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hgb : 2 * g ≤ b := hreg
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simpa using regionStage_nonneg n k A v h W
  let σ' := region a b (2 * g)
  let x : E → Option (Fin 3) → E := fun z => jointPoint ξ z (W' z)
  let pt : E → (σ' → E) := fun z => monomialPoint σ' (x z)
  let e₀ : σ' := ⟨Finsupp.single none 1, single_mem_region ha (by omega) (by omega) none⟩
  let zOf : (σ' → E) → E := fun y => y e₀
  have hzOf : ∀ z, zOf (pt z) = z := fun z => by
    simp only [zOf, pt, e₀, monomialPoint_single, x, jointPoint_none]
  let Sₑ := S.image pt
  have hinj : Set.InjOn pt (S : Set E) := fun z _ z' _ he => by
    rw [← hzOf z, ← hzOf z', he]
  have hcardS : Sₑ.card = S.card := card_image_of_injOn hinj
  have hSₑ : ∀ y ∈ Sₑ, zOf y ∈ S ∧ pt (zOf y) = y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    rw [hzOf]
    exact ⟨hz, rfl⟩
  have hzinj : Set.InjOn zOf (Sₑ : Set (σ' → E)) := by
    intro y hy y' hy' he
    rw [← (hSₑ y hy).2, ← (hSₑ y' hy').2, he]
  have heval : ∀ (z : E) (p : MvPolynomial σ' E),
      aeval (pt z) p = aeval (x z) (monomialMap E σ' p) := by
    intro z p
    exact aeval_monomialPoint (x z) p
  have hjetx : ∀ z, (fun j => x z (some j)) = polynomialJet (d := 2) ξ (W' z) := fun z => by
    funext j
    rfl
  have hspec : ∀ z, MvPolynomial.map (Polynomial.aeval z).toRingHom Q =
      challengeSpecialization Q z := fun z => rfl
  -- The initial hypersurface and its pullback.
  let gQ := jointInitialJetEquation ξ Q
  have hgx : ∀ z ∈ S, aeval (x z) gQ = 0 := by
    intro z hz
    simp only [gQ, aeval_jointInitialJetEquation, hjetx]
    simp only [x, jointPoint_none, hspec]
    exact aeval_initialJetEquation_polynomialJet ξ _ (W' z) (hsol z hz)
  have hg0 : gQ ≠ 0 := by
    apply jointInitialJetEquation_ne_zero_of_regular ξ z₀ Q (polynomialJet ξ (W' z₀))
    have hQz : MvPolynomial.map (Polynomial.evalRingHom z₀) Q = challengeSpecialization Q z₀ := by
      simp [challengeSpecialization, Polynomial.evalRingHom]
    rw [hQz, aeval_initialJetSeparant]
    exact hsep z₀ hz₀
  have hproper : Ideal.span {gQ} ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Option (Fin 3)) E) ∈ Ideal.span {gQ} := htop ▸ trivial
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    have := congrArg (aeval (x z₀)) hc
    rw [map_mul, hgx z₀ hz₀, mul_zero, map_one] at this
    exact zero_ne_one this
  have hgreg := jointInitialJetEquation_mem_region ξ Q hheight hjet hidx
  let I := (Ideal.span {gQ}).comap (monomialMap E σ')
  have hmemI : ∀ y ∈ Sₑ, y ∈ zeroLocus E I := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    intro p hp
    rw [heval]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hp
    rw [← hc, map_mul, hgx z hz, mul_zero]
  have hdimI : (affineHilbertPolynomial I).natDegree = 2 + 1 :=
    natDegree_affineHilbertPolynomial_comap_region ha hg hgb hg0 hproper
  -- The relation and the slices.
  let rel : (σ' → E) → Fin n → Prop := fun y i =>
    (W' (zOf y)).eval (dom i) = u₀ i + zOf y * u₁ i
  have hR : 1 ≤ price n A k := price_one_le hk hkA hAn
  have hslice : Sliceable a Sₑ := by
    intro V hV hVc
    have hp := prod_linear_mem_region (a := a) (B := b) (G := 2 * g) V zOf hVc
    refine ⟨monomialLift _ hp, totalDegree_monomialLift_le_one _ hp, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    rw [heval, monomialMap_monomialLift, map_prod, prod_eq_zero_iff]
    simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self_apply, x, jointPoint_none,
      sub_eq_zero]
    constructor
    · rintro ⟨y', hy', he⟩
      rw [he, (hSₑ y' (hV hy')).2]
      exact hy'
    · intro hmem
      exact ⟨pt z, hmem, (hzOf z).symm⟩
  have hq : (((n - k) / a + 1 + 1 : ℕ) : ℚ) ≤ price n A k := by
    simpa [add_assoc] using hesc
  have hqc : n - k ≤ ((n - k) / a + 1) * a := by
    have := Nat.lt_div_mul_add (a := n - k) ha
    rw [Nat.succ_mul]
    omega
  -- The local tests on a finite subfamily.
  have htests : ∀ T ⊆ Sₑ, 1 < T.card →
      LocalIncidence.LocalCuts rel A (price n A k) T ∨ T.card ≤ ((n - k) / a + 1) * a + 1 := by
    intro T hT hT1
    let pins := univ.filter fun i => ∀ y ∈ T, rel y i
    have hpin : ∀ i, i ∈ pins ↔ ∀ y ∈ T, rel y i := fun i => by simp [pins]
    by_cases hu : pins.card < k
    · left
      let s := pins.image dom
      have hs : s.card = pins.card := card_image_of_injective pins dom.injective
      have hout : ξ ∉ s := by
        intro hm
        obtain ⟨i, _, he⟩ := mem_image.mp hm
        exact hoff i he
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      let v₀ : s → E := fun t => u₀ (Function.invFun dom t.val)
      let v₁ : s → E := fun t => u₁ (Function.invFun dom t.val)
      have hval : ∀ y ∈ T, ∀ t : s, (W' (zOf y)).eval t.val = v₀ t + zOf y * v₁ t := by
        intro y hy t
        obtain ⟨i, hi, he⟩ := mem_image.mp t.property
        simp only [v₀, v₁]
        rw [← he, Function.leftInverse_invFun dom.injective i]
        exact (hpin i).mp hi y hy
      choose wts bb hw using fun i => PinnedTaylor.eval_weights k hout (dom i)
      let l := k - s.card
      have hl : 0 < l := by omega
      let c₀ : Fin n → E := fun i => (∑ t, bb i t * v₀ t) - u₀ i
      let c₁ : Fin n → E := fun i => (∑ t, bb i t * v₁ t) - u₁ i
      have hmem := fun i => jointCut_mem_region ξ Q hl hheight hjet hidx (wts i) (c₀ i) (c₁ i)
      choose lift hlift hlmap using fun i =>
        _root_.ProximityGap.S16L30Region.exists_lift a b g l hgb _ (hmem i)
      refine ⟨pins, l, lift, hu.trans_le hkA, ?_, fun i hi => ⟨hlift i, ?_, ?_⟩⟩
      · rw [Fintype.card_fin]
        have := short_price (n := n) hu hkA hAn
        simp only [l, hs]
        exact this
      · by_contra! hall
        exact hi ((hpin i).mpr hall)
      · intro y hy
        obtain ⟨hzS, hy'⟩ := hSₑ y (hT hy)
        set z := zOf y with hz
        rw [← hy', heval, hlmap, aeval_jointCut]
        simp only [x, jointPoint_none]
        rw [hjetx, ← hspec z, hspec z]
        have hsep' := hsep z hzS
        rw [PinnedJetCuts.eval_cut ξ (challengeSpecialization Q z) (W' z) (hsol z hzS) hsep' hbin
          (Nat.sub_le k s.card) (wts i) (c₀ i + z * c₁ i)]
        have key : (W' z).eval (dom i) - (u₀ i + z * u₁ i) =
            (∑ j, wts i j * (Polynomial.taylor ξ (W' z)).coeff j.val) + (c₀ i + z * c₁ i) := by
          rw [hw i (W' z) (hdeg z hzS)]
          have hsum : ∑ t : s, bb i t * (W' z).eval t.val =
              (∑ t, bb i t * v₀ t) + z * ∑ t, bb i t * v₁ t := by
            rw [mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun t _ => ?_
            rw [hval y hy t]
            ring
          rw [hsum]
          simp only [c₀, c₁]
          ring
        show rel (pt z) i ↔ _
        simp only [rel, hzOf]
        rw [← key, sub_eq_zero]
    · right
      push_neg at hu
      have hT' : ∀ y ∈ T, zOf y ∈ S := fun y hy => (hSₑ y (hT hy)).1
      have hpriv : ∀ y ∈ T, ∃ i ∉ pins,
          (W' (zOf y)).eval (dom i) = u₀ i + zOf y * u₁ i := by
        obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := one_lt_card.mp hT1
        have hz12 : zOf y₁ ≠ zOf y₂ := fun he => hne (hzinj (hT hy₁) (hT hy₂) he)
        obtain ⟨U, hUp, hUc⟩ := exists_subset_card_eq hu
        obtain ⟨P₀, P₁, hgr, hbad⟩ := hgraph U hUc
        have hline : ∀ y ∈ T, W' (zOf y) = P₀ + Polynomial.C (zOf y) * P₁ := fun y hy =>
          hgr _ _ (hdeg _ (hT' y hy)) fun i hi => (hpin i).mp (hUp hi) y hy
        intro y hy
        by_contra! hno
        obtain ⟨i, hhit, hfail⟩ := hbad _ (hT' y hy) (hline y hy)
        have hip : i ∈ pins := by
          by_contra hip
          exact hno i hip hhit
        have h₁ := (hpin i).mp hip y₁ hy₁
        have h₂ := (hpin i).mp hip y₂ hy₂
        simp only [rel] at h₁ h₂
        rw [hline y₁ hy₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h₁
        rw [hline y₂ hy₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h₂
        have hd : (zOf y₁ - zOf y₂) * (P₁.eval (dom i) - u₁ i) = 0 := by
          linear_combination h₁ - h₂
        have hP₁ : P₁.eval (dom i) = u₁ i := by
          have := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hz12)
          exact sub_eq_zero.mp this
        apply hfail
        refine ⟨?_, hP₁⟩
        rw [hP₁] at h₁
        linear_combination h₁
      have hcard := card_le_of_private_hits dom u₀ u₁ zOf (fun y => W' (zOf y)) T
        (hzinj.mono (by exact_mod_cast hT)) (fun y hy => hdeg _ (hT' y hy)) pins hpin hu hpriv
      omega
  -- Assemble over the minimal primes.
  have hcover : ∀ y ∈ Sₑ, ∃ P ∈ I.minimalPrimesFinset, y ∈ zeroLocus E P := by
    intro y hy
    have hI : I ≤ RingHom.ker (aeval y) := mem_zeroLocus_iff_le_ker_aeval.mp (hmemI y hy)
    have : (RingHom.ker (aeval y : MvPolynomial σ' E →ₐ[E] E)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨P, hP, hPle⟩ := Ideal.exists_minimalPrimes_le hI
    exact ⟨P, Ideal.mem_minimalPrimesFinset.mpr hP, mem_zeroLocus_iff_le_ker_aeval.mpr hPle⟩
  have hbound : ∀ P ∈ I.minimalPrimesFinset,
      (((Sₑ : Set (σ' → E)) ∩ zeroLocus E P).ncard : ℚ) ≤
        affineDegree P * price n A k ^ (2 + 1) := by
    intro P hP
    have hmin := Ideal.mem_minimalPrimesFinset.mp hP
    have : P.IsPrime := hmin.isPrime
    let U := Sₑ.filter (· ∈ zeroLocus E P)
    have heq : (Sₑ : Set (σ' → E)) ∩ zeroLocus E P = ↑U := by rw [coe_filter]; rfl
    rw [heq, Set.ncard_coe_finset]
    have hc := card_le_escape (P := P) rel hR hq U (fun y hy => (mem_filter.mp hy).2)
      (fun y hy => hA _ (hSₑ y (mem_filter.mp hy).1).1) (hslice.mono (filter_subset _ _))
      (fun T hT h1 => htests T (hT.trans (filter_subset _ _)) h1)
    have hdim : (affineHilbertPolynomial P).natDegree ≤ 2 + 1 := by
      have := natDegree_affineHilbertPolynomial_le_of_le hmin.1.2
      rwa [hdimI] at this
    exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hdim)
      (affineDegree_nonneg P))
  have hsum := card_le_sum_of_forall_mem_zeroLocus _ _ Sₑ hcover hbound
  rw [← sum_mul] at hsum
  have hdegsum := sum_affineDegree_minimalPrimes_comap_region_le (k := E) ha hg hgb hcase hg0
    hgreg
  rw [← hcardS]
  refine hsum.trans ?_
  unfold regionStage stageDegree
  exact mul_le_mul_of_nonneg_right hdegsum (pow_nonneg (zero_le_one.trans hR) _)

end

end ProximityGap.S16L30Region

#print axioms ProximityGap.S16L30Region.fixed_center_region
