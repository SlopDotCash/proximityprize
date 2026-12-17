/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionCount

/-! # The pinned count on a supplied variety of the region embedding

`fixed_center_on` is `fixed_center_region` with the initial hypersurface of the stage replaced by
any finite family of primes of the embedding ring that carries the joint points, of dimension at
most `d` and total affine degree at most `Dg`; the bound is `Dg * (k n / A)^d`. With the two-cut
family of `_S16L30RegionTwoCut` (`d = 2`) this is the charge of a later second-order stage on the
singular cut `V(F, ∂F)` of step 1d. The stage still supplies the Taylor cuts, which must fit the
embedding (`max 1 (2h) ≤ α`, `unitCost v ≤ β`, `max 1 (W - 1) ≤ g`). No threshold is claimed.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30Region

open MvPolynomial PolynomialDifferential Finset
open ProximityGap.S16L27PinnedMca

noncomputable section

theorem region_mono {a B c a' B' c' : ℕ} (ha : a ≤ a') (hB : B ≤ B') (hc : c ≤ c') :
    region a B c ⊆ region a' B' c' := fun _ hm => ⟨hm.1.trans ha, hm.2.1.trans hB, hm.2.2.trans hc⟩

variable {E : Type*} [Field E]

variable [IsAlgClosed E] {n : ℕ}

/-- The pinned count of second-order regular bad challenges with a fixed centre off the grid,
when their joint points lie on a supplied family of primes `𝒬` of the region embedding
`region α β (2g)` of dimension at most `d` and total degree at most `Dg`. The cuts come from the
stage `Q`, whose bounds must fit the embedding. -/
theorem fixed_center_on (dom : Fin n ↪ E) (u₀ u₁ : Fin n → E)
    (Q : DifferentialPolynomial (Polynomial E) 2) {k A v h W a b g d : ℕ} {Dg : ℚ}
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hjet : jetTotalDegree Q ≤ v) (hheight : CoeffNatDegreeLE Q h)
    (hidx : Q.weightedTotalDegree (indexWeight 3) ≤ W)
    (hha : max 1 (2 * h) ≤ a) (hhb : PinnedJetCuts.unitCost v ≤ b) (hγ : max 1 (W - 1) ≤ g)
    (hgb : 2 * g ≤ b)
    (hbin : ∀ i, 2 < i → i < k → (i.choose 2 : E) ≠ 0)
    (hesc : (((n - k) / a + 2 : ℕ) : ℚ) ≤ price n A k)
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
        ¬ (P₀.eval (dom i) = u₀ i ∧ P₁.eval (dom i) = u₁ i))
    (𝒬 : Finset (Ideal (MvPolynomial (region a b (2 * g)) E)))
    (hprime : ∀ P ∈ 𝒬, P.IsPrime)
    (hdim : ∀ P ∈ 𝒬, (affineHilbertPolynomial P).natDegree ≤ d)
    (hDg : ∑ P ∈ 𝒬, affineDegree P ≤ Dg)
    (hon : ∀ z ∈ S, ∃ P ∈ 𝒬,
      monomialPoint (region a b (2 * g)) (jointPoint ξ z (W' z)) ∈ zeroLocus E P) :
    (S.card : ℚ) ≤ Dg * price n A k ^ d := by
  classical
  have hR : 1 ≤ price n A k := price_one_le hk hkA hAn
  have ha : 0 < a := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hha)
  have hg : 0 < g := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hγ)
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have h0 : (0 : ℚ) ≤ ∑ P ∈ 𝒬, affineDegree P :=
      Finset.sum_nonneg fun P _ => affineDegree_nonneg P
    simpa using mul_nonneg (h0.trans hDg) (pow_nonneg (zero_le_one.trans hR) d)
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
  -- The relation and the slices.
  let rel : (σ' → E) → Fin n → Prop := fun y i =>
    (W' (zOf y)).eval (dom i) = u₀ i + zOf y * u₁ i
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
      have hmem := fun i => restrictSupport_mono E (region_mono (Nat.mul_le_mul_left l hha)
        (Nat.mul_le_mul_left l hhb) (Nat.mul_le_mul_left l (Nat.mul_le_mul_left 2 hγ)))
        (jointCut_mem_region ξ Q hl hheight hjet hidx (wts i) (c₀ i) (c₁ i))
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
  -- Assemble over the supplied primes.
  have hcover : ∀ y ∈ Sₑ, ∃ P ∈ 𝒬, y ∈ zeroLocus E P := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact hon z hz
  have hbound : ∀ P ∈ 𝒬, (((Sₑ : Set (σ' → E)) ∩ zeroLocus E P).ncard : ℚ) ≤
      affineDegree P * price n A k ^ d := by
    intro P hP
    have := hprime P hP
    let U := Sₑ.filter (· ∈ zeroLocus E P)
    have heq : (Sₑ : Set (σ' → E)) ∩ zeroLocus E P = ↑U := by rw [coe_filter]; rfl
    rw [heq, Set.ncard_coe_finset]
    have hc := card_le_escape (P := P) rel hR hq U (fun y hy => (mem_filter.mp hy).2)
      (fun y hy => hA _ (hSₑ y (mem_filter.mp hy).1).1) (hslice.mono (filter_subset _ _))
      (fun T hT h1 => htests T (hT.trans (filter_subset _ _)) h1)
    exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (hdim P hP))
      (affineDegree_nonneg P))
  have hsum := card_le_sum_of_forall_mem_zeroLocus _ _ Sₑ hcover hbound
  rw [← sum_mul] at hsum
  rw [← hcardS]
  exact hsum.trans (mul_le_mul_of_nonneg_right hDg (pow_nonneg (zero_le_one.trans hR) _))

end

end ProximityGap.S16L30Region

#print axioms ProximityGap.S16L30Region.fixed_center_on
