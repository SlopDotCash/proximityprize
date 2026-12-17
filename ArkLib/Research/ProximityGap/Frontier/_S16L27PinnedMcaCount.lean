/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaIncidence
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaTests
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertBidegree

/-! # The pinned count of regular bad MCA challenges at a fixed centre

Fix a regular stage `Q` over the challenge polynomial ring, a centre `ξ` off the evaluation grid,
and a finite family of challenges `z` with witnesses `W z` solving the specialized stage.
The joint points `(z, jet of W z)` lie on the initial hypersurface. They are embedded by the
monomials of bidegree at most `(max 1 (2h), unitCost v)`, where the hypersurface has affine degree
at most `embeddedDegree r v h`, and the agreement cuts with `l` remaining Taylor coefficients have
degree `l`.

`fixed_center` bounds the family by `embeddedDegree r v h * (k n / A) ^ (r + 1)`. A subfamily with
at least `k` common agreement sites lies on one affine message pair, and the hypothesis `hgraph`
supplies a private agreement site for each member; such subfamilies are paid for by linear slices
in the challenge coordinate. This needs `(n-k)/max 1 (2h) + 2 ≤ k n / A` (`hesc`).
-/

set_option autoImplicit false

namespace ProximityGap.S16L27PinnedMca

open MvPolynomial PolynomialDifferential Finset

noncomputable section

/-- The pinned price per dimension. -/
def price (n A k : ℕ) : ℚ := ((k * n : ℕ) : ℚ) / A

/-- The affine degree bound of the embedded initial hypersurface. -/
def embeddedDegree (r v h : ℕ) : ℕ :=
  h * PinnedJetCuts.unitCost v ^ (r + 1) +
    (r + 1) * v * max 1 (2 * h) * PinnedJetCuts.unitCost v ^ r

/-- The pinned bound of one regular stage. -/
def stageBound (r n k A v h : ℕ) : ℚ := (embeddedDegree r v h : ℚ) * price n A k ^ (r + 1)

theorem price_one_le {n A k : ℕ} (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n) :
    1 ≤ price n A k := by
  unfold price
  rw [le_div_iff₀ (by exact_mod_cast hk.trans_le hkA : (0 : ℚ) < A), one_mul]
  exact_mod_cast hAn.trans (Nat.le_mul_of_pos_left n hk)

theorem stageBound_nonneg (r n k A v h : ℕ) : 0 ≤ stageBound r n k A v h := by
  unfold stageBound price
  positivity

theorem short_price {n A k a : ℕ} (ha : a < k) (hkA : k ≤ A) (hAn : A ≤ n) :
    (((n - a) * (k - a) : ℕ) : ℚ) ≤ price n A k * ((A - a : ℕ) : ℚ) := by
  unfold price
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast (by omega : 0 < A) : (0 : ℚ) < A)]
  have h := PinnedTaylor.shortened_incidence ha.le hkA hAn
  have h' : (n - a) * (k - a) * A ≤ k * n * (A - a) := by
    calc (n - a) * (k - a) * A = (k - a) * (n - a) * A := by ring
      _ ≤ _ := h
  exact_mod_cast h'

variable {E : Type*} [Field E] {r : ℕ}

theorem X_none_mem :
    (X none : MvPolynomial (Option (Fin (r + 1))) E) ∈ restrictBidegree (Fin (r + 1)) E 1 0 := by
  rw [mem_restrictBidegree]
  intro m hm
  rw [mem_support_iff, coeff_X] at hm
  split_ifs at hm with h0
  · subst h0
    simp [Finsupp.some_single_none]
  · exact absurd rfl hm

theorem prod_linear_mem {α : Type*} (V : Finset α) (c : α → E) :
    (∏ y ∈ V, (X none - C (c y)) : MvPolynomial (Option (Fin (r + 1))) E) ∈
      restrictBidegree (Fin (r + 1)) E V.card 0 := by
  classical
  induction V using Finset.induction_on with
  | empty => simpa using C_mem_restrictBidegree (r := r) (1 : E)
  | insert y V hy ih =>
    rw [prod_insert hy, card_insert_of_notMem hy, add_comm V.card 1]
    have hl : (X none - C (c y) : MvPolynomial (Option (Fin (r + 1))) E) ∈
        restrictBidegree (Fin (r + 1)) E 1 0 :=
      Submodule.sub_mem _ X_none_mem
        (mem_restrictBidegree_mono (C_mem_restrictBidegree (c y)) (Nat.zero_le 1) le_rfl)
    simpa using mul_mem_restrictBidegree hl ih

variable [IsAlgClosed E] {n : ℕ}

/-- The pinned count of regular bad challenges with a fixed centre off the grid. -/
theorem fixed_center (dom : Fin n ↪ E) (u₀ u₁ : Fin n → E)
    (Q : DifferentialPolynomial (Polynomial E) r) {k A v h : ℕ}
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hjet : jetTotalDegree Q ≤ v) (hheight : CoeffNatDegreeLE Q h)
    (hbin : ∀ i, r < i → i < k → (i.choose r : E) ≠ 0)
    (hesc : (((n - k) / max 1 (2 * h) + 2 : ℕ) : ℚ) ≤ price n A k)
    (ξ : E) (hoff : ∀ i, dom i ≠ ξ)
    (S : Finset E) (W : E → Polynomial E)
    (hdeg : ∀ z ∈ S, (W z).degree < k)
    (hsol : ∀ z ∈ S, differentialSpecialization (challengeSpecialization Q z) (W z) = 0)
    (hsep : ∀ z ∈ S, jetEvaluation (separant (challengeSpecialization Q z) (Fin.last r)) ξ
      (polynomialJet ξ (W z)) ≠ 0)
    (hA : ∀ z ∈ S, A ≤ {i | (W z).eval (dom i) = u₀ i + z * u₁ i}.ncard)
    (hgraph : ∀ U : Finset (Fin n), U.card = k → ∃ P₀ P₁ : Polynomial E,
      (∀ (z : E) (P : Polynomial E), P.degree < k →
        (∀ i ∈ U, P.eval (dom i) = u₀ i + z * u₁ i) → P = P₀ + Polynomial.C z * P₁) ∧
      ∀ z ∈ S, W z = P₀ + Polynomial.C z * P₁ → ∃ i, (W z).eval (dom i) = u₀ i + z * u₁ i ∧
        ¬ (P₀.eval (dom i) = u₀ i ∧ P₁.eval (dom i) = u₁ i)) :
    (S.card : ℚ) ≤ stageBound r n k A v h := by
  classical
  set a := max 1 (2 * h) with ha_def
  set b := PinnedJetCuts.unitCost v with hb_def
  have ha : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hb : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simpa using stageBound_nonneg r n k A v h
  let σ' := bidegreeExponents (Fin (r + 1)) a b
  let x : E → Option (Fin (r + 1)) → E := fun z => jointPoint ξ z (W z)
  let pt : E → (σ' → E) := fun z => monomialPoint σ' (x z)
  let e₀ : σ' := ⟨Finsupp.single none 1, single_mem_bidegreeExponents ha hb none⟩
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
  have hmap : bidegreeMap (Fin (r + 1)) E a b = monomialMap E σ' := rfl
  have heval : ∀ (z : E) (p : MvPolynomial σ' E),
      aeval (pt z) p = aeval (x z) (bidegreeMap (Fin (r + 1)) E a b p) := by
    intro z p
    rw [hmap]
    exact aeval_monomialPoint (x z) p
  have hjetx : ∀ z, (fun j => x z (some j)) = polynomialJet (d := r) ξ (W z) := fun z => by
    funext j
    rfl
  have hspec : ∀ z, MvPolynomial.map (Polynomial.aeval z).toRingHom Q =
      challengeSpecialization Q z := fun z => rfl
  -- The initial hypersurface and its pullback.
  let g := jointInitialJetEquation ξ Q
  have hgx : ∀ z ∈ S, aeval (x z) g = 0 := by
    intro z hz
    simp only [g, aeval_jointInitialJetEquation, hjetx]
    simp only [x, jointPoint_none, hspec]
    exact aeval_initialJetEquation_polynomialJet ξ _ (W z) (hsol z hz)
  have hg0 : g ≠ 0 := by
    apply jointInitialJetEquation_ne_zero_of_regular ξ z₀ Q (polynomialJet ξ (W z₀))
    have hQz : MvPolynomial.map (Polynomial.evalRingHom z₀) Q = challengeSpecialization Q z₀ := by
      simp [challengeSpecialization, Polynomial.evalRingHom]
    rw [hQz, aeval_initialJetSeparant]
    exact hsep z₀ hz₀
  have hproper : Ideal.span {g} ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Option (Fin (r + 1))) E) ∈ Ideal.span {g} := htop ▸ trivial
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    have := congrArg (aeval (x z₀)) hc
    rw [map_mul, hgx z₀ hz₀, mul_zero, map_one] at this
    exact zero_ne_one this
  let I := (Ideal.span {g}).comap (bidegreeMap (Fin (r + 1)) E a b)
  have hmemI : ∀ y ∈ Sₑ, y ∈ zeroLocus E I := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    intro p hp
    rw [heval]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hp
    rw [← hc, map_mul, hgx z hz, mul_zero]
  have hdimI : (affineHilbertPolynomial I).natDegree = r + 1 := by
    have := natDegree_affineHilbertPolynomial_comap_bidegreeMap_span_singleton ha hb hg0 hproper
    simpa using this
  have hdegI : affineDegree I ≤ (embeddedDegree r v h : ℚ) := by
    have := affineDegree_comap_bidegreeMap_span_singleton_le ha hb hg0
      (initialJetEquation_mem_restrictBidegree ξ Q h v hheight hjet)
    simpa [embeddedDegree, ha_def, hb_def] using this
  -- The relation and the slices.
  let rel : (σ' → E) → Fin n → Prop := fun y i =>
    (W (zOf y)).eval (dom i) = u₀ i + zOf y * u₁ i
  have hR : 1 ≤ price n A k := price_one_le hk hkA hAn
  have hslice : Sliceable a Sₑ := by
    intro V hV hVc
    have hp := mem_restrictBidegree_mono (prod_linear_mem (r := r) V zOf) hVc (Nat.zero_le b)
    refine ⟨bidegreeLift _ hp, totalDegree_bidegreeLift_le_one _ hp, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    rw [heval, bidegreeMap_bidegreeLift, map_prod, prod_eq_zero_iff]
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
      have hval : ∀ y ∈ T, ∀ t : s, (W (zOf y)).eval t.val = v₀ t + zOf y * v₁ t := by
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
      have hmem := fun i => jointCut_mem ξ Q hl hheight hjet (wts i) (c₀ i) (c₁ i)
      choose lift hlift hlmap using fun i => exists_lift a b l _ (hmem i)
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
        rw [PinnedJetCuts.eval_cut ξ (challengeSpecialization Q z) (W z) (hsol z hzS) hsep' hbin
          (Nat.sub_le k s.card) (wts i) (c₀ i + z * c₁ i)]
        have key : (W z).eval (dom i) - (u₀ i + z * u₁ i) =
            (∑ j, wts i j * (Polynomial.taylor ξ (W z)).coeff j.val) + (c₀ i + z * c₁ i) := by
          rw [hw i (W z) (hdeg z hzS)]
          have hsum : ∑ t : s, bb i t * (W z).eval t.val =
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
          (W (zOf y)).eval (dom i) = u₀ i + zOf y * u₁ i := by
        obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := one_lt_card.mp hT1
        have hz12 : zOf y₁ ≠ zOf y₂ := fun he => hne (hzinj (hT hy₁) (hT hy₂) he)
        obtain ⟨U, hUp, hUc⟩ := exists_subset_card_eq hu
        obtain ⟨P₀, P₁, hgr, hbad⟩ := hgraph U hUc
        have hline : ∀ y ∈ T, W (zOf y) = P₀ + Polynomial.C (zOf y) * P₁ := fun y hy =>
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
      have hcard := card_le_of_private_hits dom u₀ u₁ zOf (fun y => W (zOf y)) T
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
        affineDegree P * price n A k ^ (r + 1) := by
    intro P hP
    have hmin := Ideal.mem_minimalPrimesFinset.mp hP
    have : P.IsPrime := hmin.isPrime
    let U := Sₑ.filter (· ∈ zeroLocus E P)
    have heq : (Sₑ : Set (σ' → E)) ∩ zeroLocus E P = ↑U := by rw [coe_filter]; rfl
    rw [heq, Set.ncard_coe_finset]
    have hc := card_le_escape (P := P) rel hR hq U (fun y hy => (mem_filter.mp hy).2)
      (fun y hy => hA _ (hSₑ y (mem_filter.mp hy).1).1) (hslice.mono (filter_subset _ _))
      (fun T hT h1 => htests T (hT.trans (filter_subset _ _)) h1)
    have hdim : (affineHilbertPolynomial P).natDegree ≤ r + 1 := by
      have := natDegree_affineHilbertPolynomial_le_of_le hmin.1.2
      rwa [hdimI] at this
    exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hdim)
      (affineDegree_nonneg P))
  have hsum := card_le_sum_of_forall_mem_zeroLocus _ _ Sₑ hcover hbound
  rw [← sum_mul] at hsum
  have hdegsum := sum_affineDegree_minimalPrimes_comap_bidegreeMap_span_singleton_le
    (k := E) ha hb g
  rw [← hcardS]
  refine hsum.trans ?_
  unfold stageBound
  exact mul_le_mul_of_nonneg_right (hdegsum.trans hdegI)
    (pow_nonneg (zero_le_one.trans hR) _)

end

end ProximityGap.S16L27PinnedMca

#print axioms ProximityGap.S16L27PinnedMca.fixed_center
