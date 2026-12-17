/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionStage
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionOnCut
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionTwoCut

/-! # One cubic charge for all top stages (step 1d)

Let `G 0, G 1, …` be the iterated separants of a second-order equation in its top jet. A bad
challenge of top stage `i` has a witness solving `G 0, …, G i` whose separant `G (i+1)` does not
vanish. With one centre `ξ` for all top stages, every joint point lies on a minimal prime `p` of
the pulled-back hypersurface `I₀` of `Γ 0 = jointInitialJetEquation ξ (G 0)` in the region
embedding. Classify `p` by `c p`, the least `j` whose lifted `Γ j` is not in `p`:

* if `c p = i + 1`, the point is charged on `p` itself at the cubic price; these primes are
  disjoint for different `i`, so all top stages together pay the hypersurface degree once;
* if `c p ≤ i`, the point lies on a minimal prime of `p ⊔ (Γ (c p))` with `Γ (c p) ∉ p`, a
  two-dimensional cut of total degree at most `deg p`, charged at the square of the price.

No factorization or coprimality hypothesis is needed: primes containing a later separant are
charged on the three-dimensional side, once each. `jointInitialJetEquation_separant` shows the
joint equations are iterated partial derivatives, so `Γ 0 ≠ 0` as soon as some `Γ (i+1)` is.

* `top_card_le`: the finite count `Σ_{i<e} |S_i| ≤ D R³ + (e - 1) D R²`.
* `top_exceptional`: one exceptional set for all top stages with that size.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30Region

open MvPolynomial PolynomialDifferential Finset ReedSolomon ReedSolomon.HiddenDerivative
open ProximityGap.S16L27PinnedMca
open scoped Polynomial

noncomputable section

/-! ### Joint equations of separants are partial derivatives -/

section Derivative

variable {R : Type*} [CommRing R] {σ : Type*}

theorem pderiv_optionEquivRight (i : σ) (p : MvPolynomial (Option σ) R) :
    pderiv i (optionEquivRight R σ p) = optionEquivRight R σ (pderiv (some i) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [optionEquivRight_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    congr 2
    cases n with
    | none =>
      rw [optionEquivRight_X_none, pderiv_C, pderiv_X, Pi.single_apply, if_neg (by simp),
        map_zero]
    | some j =>
      rw [optionEquivRight_X_some, pderiv_X, pderiv_X]
      by_cases h : i = j
      · subst h
        simp
      · simp [Pi.single_apply, h, Ne.symm h]

theorem pderiv_optionEquivRight_symm (i : σ) (q : MvPolynomial σ (Polynomial R)) :
    pderiv (some i) ((optionEquivRight R σ).symm q) =
      (optionEquivRight R σ).symm (pderiv i q) := by
  have h := pderiv_optionEquivRight i ((optionEquivRight R σ).symm q)
  rw [AlgEquiv.apply_symm_apply] at h
  rw [h, AlgEquiv.symm_apply_apply]

theorem pderiv_initialJetEquation {r : ℕ} (c : R) (j : Fin (r + 1))
    (Q : DifferentialPolynomial R r) :
    pderiv j (initialJetEquation c Q) = initialJetEquation c (separant Q j) := by
  classical
  unfold initialJetEquation separant
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    congr 2
    cases n with
    | none =>
      simp [pderiv_X, Pi.single_apply]
    | some l =>
      simp only [aeval_X, Option.elim_some, pderiv_X]
      by_cases h : j = l
      · subst h
        simp
      · simp [Pi.single_apply, h, Ne.symm h]

/-- The joint equation of a separant is the partial derivative of the joint equation. -/
theorem jointInitialJetEquation_separant {E : Type*} [Field E] {r : ℕ} (ξ : E)
    (Q : DifferentialPolynomial (Polynomial E) r) (j : Fin (r + 1)) :
    jointInitialJetEquation ξ (separant Q j) = pderiv (some j) (jointInitialJetEquation ξ Q) := by
  rw [jointInitialJetEquation, jointInitialJetEquation, pderiv_optionEquivRight_symm,
    pderiv_initialJetEquation]

end Derivative

theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℚ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
    linarith

/-! ### The joint top-stage count -/

variable {F E : Type*} [Field F] [Field E] [IsAlgClosed E] {n : ℕ}

open Classical in
/-- Bad challenges of top stage `i`: a witness solves `G 0, …, G i`, not the separant of `G i`,
and has no exact agreement. -/
def topBad (domain : Fin n ↪ F) (values : Fin 2 → Fin n → F) (iota : F →+* E)
    (G : ℕ → DifferentialPolynomial (Polynomial E) 2) (k A i : ℕ) : Set E :=
  {z | ∃ P : Polynomial E, P.degree < k ∧
    A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
      (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card ∧
    (∀ j ≤ i, differentialSpecialization (challengeSpecialization (G j) z) P = 0) ∧
    differentialSpecialization (separant (challengeSpecialization (G i) z) (Fin.last 2)) P ≠ 0 ∧
    ¬ HasExactPowerAgreement domain values iota k z P}

open Classical in
/-- All top stages of an iterated-separant sequence pay the region degree once at the cubic
price and once more per later stage at the square of the price. -/
theorem top_card_le (domain : Fin n ↪ F) (values : Fin 2 → Fin n → F) (iota : F →+* E)
    (G : ℕ → DifferentialPolynomial (Polynomial E) 2)
    (hG : ∀ j, G (j + 1) = separant (G j) (Fin.last 2)) {k A v h W e : ℕ}
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hjet : ∀ j ≤ e, jetTotalDegree (G j) ≤ v) (hheight : ∀ j ≤ e, CoeffNatDegreeLE (G j) h)
    (hidx : ∀ j ≤ e, (G j).weightedTotalDegree (indexWeight 3) ≤ W)
    (hreg : 2 * max 1 (W - 1) ≤ PinnedJetCuts.unitCost v)
    (hcase : 2 * max 1 (W - 1) < PinnedJetCuts.unitCost v ∨ v ≤ 2 * ((W + 1) / 2))
    (hbin : ∀ i, 2 < i → i < k → (i.choose 2 : E) ≠ 0)
    (hesc : (((n - k) / max 1 (2 * h) + 2 : ℕ) : ℚ) ≤ price n A k)
    (S : ℕ → Finset E) (hS : ∀ i < e, ↑(S i) ⊆ topBad domain values iota G k A i) :
    ∑ i ∈ range e, ((S i).card : ℚ) ≤
      (stageDegree v h W : ℚ) * price n A k ^ 3 +
        ((e - 1 : ℕ) : ℚ) * (stageDegree v h W : ℚ) * price n A k ^ 2 := by
  classical
  set a := max 1 (2 * h) with ha_def
  set b := PinnedJetCuts.unitCost v with hb_def
  set g := max 1 (W - 1) with hg_def
  have ha : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hg : 0 < g := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hgb : 2 * g ≤ b := hreg
  have hR : 1 ≤ price n A k := price_one_le hk hkA hAn
  have hR0 : (0 : ℚ) ≤ price n A k := zero_le_one.trans hR
  set Dq : ℚ := (stageDegree v h W : ℚ) with hDq
  have hD0 : 0 ≤ Dq := Nat.cast_nonneg _
  have hrhs : 0 ≤ Dq * price n A k ^ 3 + ((e - 1 : ℕ) : ℚ) * Dq * price n A k ^ 2 := by
    positivity
  -- Nothing to count unless some stage has a bad challenge.
  by_cases hne : ∃ i < e, (S i).Nonempty
  swap
  · push_neg at hne
    rw [sum_eq_zero fun i hi => by rw [hne i (mem_range.mp hi), card_empty, Nat.cast_zero]]
    exact hrhs
  -- Witnesses.
  let D := domain.trans ⟨iota, iota.injective⟩
  have hD : ∀ i, D i = iota (domain i) := fun i => rfl
  let u₀ : Fin n → E := fun i => iota (values 0 i)
  let u₁ : Fin n → E := fun i => iota (values 1 i)
  have hword : ∀ z i, powerBatchedWord (fun t i => iota (values t i)) z i = u₀ i + z * u₁ i :=
    fun z i => powerBatchedWord_two _ z i
  let Wt : ℕ → E → Polynomial E := fun i z =>
    if hz : i < e ∧ z ∈ S i then Classical.choose (hS i hz.1 hz.2) else 0
  have hw (i : ℕ) (hi : i < e) (z : E) (hz : z ∈ S i) := Classical.choose_spec (hS i hi hz)
  have hWz : ∀ i (hi : i < e) z (hz : z ∈ S i), Wt i z = Classical.choose (hS i hi hz) :=
    fun i hi z hz => dif_pos ⟨hi, hz⟩
  have hdeg : ∀ i < e, ∀ z ∈ S i, (Wt i z).degree < k := fun i hi z hz => by
    rw [hWz i hi z hz]; exact (hw i hi z hz).1
  have hagree : ∀ i < e, ∀ z ∈ S i, A ≤ (polynomialAgreementSet D
      (powerBatchedWord (fun t i => iota (values t i)) z) (Wt i z)).card := fun i hi z hz => by
    rw [hWz i hi z hz]; exact (hw i hi z hz).2.1
  have hsol : ∀ i < e, ∀ z ∈ S i, ∀ j ≤ i,
      differentialSpecialization (challengeSpecialization (G j) z) (Wt i z) = 0 :=
    fun i hi z hz => by rw [hWz i hi z hz]; exact (hw i hi z hz).2.2.1
  have hsep : ∀ i < e, ∀ z ∈ S i, differentialSpecialization
      (separant (challengeSpecialization (G i) z) (Fin.last 2)) (Wt i z) ≠ 0 :=
    fun i hi z hz => by rw [hWz i hi z hz]; exact (hw i hi z hz).2.2.2.1
  have hbad : ∀ i < e, ∀ z ∈ S i, ¬ HasExactPowerAgreement domain values iota k z (Wt i z) :=
    fun i hi z hz => by rw [hWz i hi z hz]; exact (hw i hi z hz).2.2.2.2
  -- One centre for every top stage.
  let U := (range e).biUnion fun i => (S i).image fun z => differentialSpecialization
    (separant (challengeSpecialization (G i) z) (Fin.last 2)) (Wt i z)
  let V := univ.image fun i => Polynomial.X - Polynomial.C (D i)
  have hn : ∀ q ∈ U ∪ V, q ≠ 0 := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · obtain ⟨i, hi, hm⟩ := mem_biUnion.mp h
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hm
      exact hsep i (mem_range.mp hi) z hz
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact Polynomial.X_sub_C_ne_zero _
  obtain ⟨ξ, hξ⟩ := Polynomial.exists_forall_eval_ne_zero (U ∪ V) id hn
  have hoff : ∀ i, D i ≠ ξ := by
    intro i hi
    have he := hξ _ (mem_union_right U (mem_image_of_mem _ (mem_univ i)))
    simp [hi] at he
  have hsepξ : ∀ i < e, ∀ z ∈ S i,
      jetEvaluation (separant (challengeSpecialization (G i) z) (Fin.last 2)) ξ
        (polynomialJet ξ (Wt i z)) ≠ 0 := by
    intro i hi z hz
    rw [← eval_differentialSpecialization]
    exact hξ _ (mem_union_left V (mem_biUnion.mpr ⟨i, mem_range.mpr hi,
      mem_image_of_mem _ hz⟩))
  have hA : ∀ i < e, ∀ z ∈ S i, A ≤ {l | (Wt i z).eval (D l) = u₀ l + z * u₁ l}.ncard := by
    intro i hi z hz
    have he : {l | (Wt i z).eval (D l) = u₀ l + z * u₁ l} =
        ↑(polynomialAgreementSet D (powerBatchedWord (fun t i => iota (values t i)) z)
          (Wt i z)) := by
      ext l
      simp [polynomialAgreementSet, hword]
    rw [he, Set.ncard_coe_finset]
    exact hagree i hi z hz
  -- Joint points, joint equations and their lifts.
  let σ' := region a b (2 * g)
  let x : ℕ → E → Option (Fin 3) → E := fun i z => jointPoint ξ z (Wt i z)
  let pt : ℕ → E → (σ' → E) := fun i z => monomialPoint σ' (x i z)
  have heval : ∀ i z (p : MvPolynomial σ' E),
      aeval (pt i z) p = aeval (x i z) (monomialMap E σ' p) :=
    fun i z p => aeval_monomialPoint (x i z) p
  have hjetx : ∀ i z, (fun j => x i z (some j)) = polynomialJet (d := 2) ξ (Wt i z) :=
    fun i z => by funext j; rfl
  have hspec : ∀ (Q : DifferentialPolynomial (Polynomial E) 2) z,
      MvPolynomial.map (Polynomial.aeval z).toRingHom Q = challengeSpecialization Q z :=
    fun Q z => rfl
  let Γ : ℕ → MvPolynomial (Option (Fin 3)) E := fun j => jointInitialJetEquation ξ (G j)
  have hΓsucc : ∀ j, Γ (j + 1) = pderiv (some (Fin.last 2)) (Γ j) := fun j => by
    simp only [Γ, hG j, jointInitialJetEquation_separant]
  have hΓzero : ∀ i < e, ∀ z ∈ S i, ∀ j ≤ i, aeval (x i z) (Γ j) = 0 := by
    intro i hi z hz j hj
    simp only [Γ, aeval_jointInitialJetEquation, hjetx]
    simp only [x, jointPoint_none, hspec]
    exact aeval_initialJetEquation_polynomialJet ξ _ (Wt i z) (hsol i hi z hz j hj)
  have hΓne : ∀ i < e, ∀ z ∈ S i, aeval (x i z) (Γ (i + 1)) ≠ 0 := by
    intro i hi z hz
    simp only [Γ, hG i, aeval_jointInitialJetEquation, hjetx]
    simp only [x, jointPoint_none]
    rw [map_separant, hspec]
    rw [show initialJetEquation ξ (separant (challengeSpecialization (G i) z) (Fin.last 2)) =
      initialJetSeparant ξ (challengeSpecialization (G i) z) from rfl, aeval_initialJetSeparant]
    exact hsepξ i hi z hz
  have hΓ0 : Γ 0 ≠ 0 := by
    obtain ⟨i, hi, z, hz⟩ := hne
    intro h0
    have hall : ∀ j, Γ j = 0 := by
      intro j
      induction j with
      | zero => exact h0
      | succ j ih => rw [hΓsucc, ih, map_zero]
    exact hΓne i hi z hz (by rw [hall, map_zero])
  have hΓreg : ∀ j ≤ e, Γ j ∈ restrictSupport E (region (1 * a) (1 * b) (1 * (2 * g))) := by
    intro j hj
    have hm := jointInitialJetEquation_mem_region ξ (G j) (hheight j hj) (hjet j hj) (hidx j hj)
    refine restrictSupport_mono E (region_mono ?_ ?_ ?_) hm
    · simp only [one_mul, a]; omega
    · simp only [one_mul, b, PinnedJetCuts.unitCost]; omega
    · simp only [one_mul, g]; omega
  have hlift : ∀ j, ∃ q : MvPolynomial σ' E, j ≤ e →
      q.totalDegree ≤ 1 ∧ monomialMap E σ' q = Γ j := by
    intro j
    by_cases hj : j ≤ e
    · obtain ⟨q, hq, hqm⟩ := exists_lift a b g 1 hgb (Γ j) (hΓreg j hj)
      exact ⟨q, fun _ => ⟨hq, hqm⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose gl hgl using hlift
  have hglzero : ∀ i < e, ∀ z ∈ S i, ∀ j ≤ i, aeval (pt i z) (gl j) = 0 := by
    intro i hi z hz j hj
    rw [heval, (hgl j (by omega)).2]
    exact hΓzero i hi z hz j hj
  have hglne : ∀ i < e, ∀ z ∈ S i, aeval (pt i z) (gl (i + 1)) ≠ 0 := by
    intro i hi z hz
    rw [heval, (hgl (i + 1) (by omega)).2]
    exact hΓne i hi z hz
  -- The hypersurface and its minimal primes.
  let I := (Ideal.span {Γ 0}).comap (monomialMap E σ')
  let M := I.minimalPrimesFinset
  have hg0I : gl 0 ∈ I := by
    show monomialMap E σ' (gl 0) ∈ Ideal.span {Γ 0}
    rw [(hgl 0 (Nat.zero_le e)).2]
    exact Ideal.mem_span_singleton_self _
  have hMprime : ∀ p ∈ M, p.IsPrime := fun p hp => (Ideal.mem_minimalPrimesFinset.mp hp).isPrime
  have hMdim : ∀ p ∈ M, (affineHilbertPolynomial p).natDegree = 3 :=
    fun p hp => natDegree_minimalPrimes_comap_region ha hg hgb hΓ0 hp
  have hMdeg : ∑ p ∈ M, affineDegree p ≤ Dq :=
    sum_affineDegree_minimalPrimes_comap_region_le ha hg hgb hcase hΓ0
      (jointInitialJetEquation_mem_region ξ (G 0) (hheight 0 (Nat.zero_le e))
        (hjet 0 (Nat.zero_le e)) (hidx 0 (Nat.zero_le e)))
  have hcoverM : ∀ i < e, ∀ z ∈ S i, ∃ p ∈ M, pt i z ∈ zeroLocus E p := by
    intro i hi z hz
    have hI : I ≤ RingHom.ker (aeval (pt i z)) := by
      intro q hq
      rw [RingHom.mem_ker, heval]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hq
      rw [← hc, map_mul, hΓzero i hi z hz 0 (Nat.zero_le i), mul_zero]
    have : (RingHom.ker (aeval (pt i z) : MvPolynomial σ' E →ₐ[E] E)).IsPrime :=
      RingHom.ker_isPrime _
    obtain ⟨p, hp, hple⟩ := Ideal.exists_minimalPrimes_le hI
    exact ⟨p, Ideal.mem_minimalPrimesFinset.mpr hp, mem_zeroLocus_iff_le_ker_aeval.mpr hple⟩
  -- The first lifted separant outside a prime.
  have hex : ∀ p : Ideal (MvPolynomial σ' E), ∃ j, gl j ∉ p ∨ j = e + 1 :=
    fun _ => ⟨e + 1, Or.inr rfl⟩
  let c : Ideal (MvPolynomial σ' E) → ℕ := fun p => Nat.find (hex p)
  have hcmin : ∀ p j, j < c p → gl j ∈ p := by
    intro p j hj
    have := Nat.find_min (hex p) hj
    push_neg at this
    exact this.1
  have hcpos : ∀ p ∈ M, 1 ≤ c p := by
    intro p hp
    by_contra h0
    have hc0 : c p = 0 := by omega
    have hs := Nat.find_spec (hex p)
    change gl (c p) ∉ p ∨ c p = e + 1 at hs
    rw [hc0] at hs
    rcases hs with hs | hs
    · exact hs ((Ideal.mem_minimalPrimesFinset.mp hp).1.2 hg0I)
    · omega
  have hcle : ∀ p, ∀ j, gl j ∉ p → c p ≤ j := fun p j hj => Nat.find_le (Or.inl hj)
  have hcout : ∀ p, c p ≤ e → gl (c p) ∉ p := by
    intro p hp
    have hs := Nat.find_spec (hex p)
    change gl (c p) ∉ p ∨ c p = e + 1 at hs
    rcases hs with hs | hs
    · exact hs
    · omega
  -- The two families of each stage.
  let B : ℕ → Finset (Ideal (MvPolynomial σ' E)) := fun i => M.filter fun p => c p = i + 1
  let Acut : ℕ → Finset (Ideal (MvPolynomial σ' E)) := fun i =>
    (M.filter fun p => c p ≤ i).biUnion fun p => (p ⊔ Ideal.span {gl (c p)}).minimalPrimesFinset
  -- One application of the pinned count on a supplied family.
  have hcount : ∀ i < e, ∀ T ⊆ S i, ∀ (𝒬 : Finset (Ideal (MvPolynomial σ' E))) (d : ℕ) (Dg : ℚ),
      (∀ P ∈ 𝒬, P.IsPrime) → (∀ P ∈ 𝒬, (affineHilbertPolynomial P).natDegree ≤ d) →
      ∑ P ∈ 𝒬, affineDegree P ≤ Dg →
      (∀ z ∈ T, ∃ P ∈ 𝒬, pt i z ∈ zeroLocus E P) →
      (T.card : ℚ) ≤ Dg * price n A k ^ d := by
    intro i hi T hT 𝒬 d Dg hprime hdim hDg hon
    refine fixed_center_on D u₀ u₁ (G i) hk hkA hAn (hjet i hi.le) (hheight i hi.le)
      (hidx i hi.le) le_rfl le_rfl le_rfl hgb hbin hesc ξ hoff T (Wt i)
      (fun z hz => hdeg i hi z (hT hz))
      (fun z hz => hsol i hi z (hT hz) i le_rfl)
      (fun z hz => hsepξ i hi z (hT hz))
      (fun z hz => hA i hi z (hT hz)) ?_ 𝒬 hprime hdim hDg hon
    intro Us hUs
    obtain ⟨P, hPdeg, hPs, hgraph⟩ := exists_polynomialGraph_of_sample domain values Us hUs
    refine ⟨(P 0).map iota, (P 1).map iota, fun z q hq hqs => ?_, fun z hz hWeq => ?_⟩
    · rw [← powerBatch_two (fun t => (P t).map iota) z]
      refine hgraph iota z q hq fun l hl => ?_
      rw [← hD, hqs l hl]
      simp [Fin.sum_univ_two, u₀, u₁]
    · by_contra hno
      push_neg at hno
      apply hbad i hi z (hT hz)
      refine ⟨P, hPdeg, by rw [hWeq, powerBatch_two], ?_⟩
      ext l
      have hev : ∀ t, ((P t).map iota).eval (D l) = iota ((P t).eval (domain l)) := fun t => by
        rw [hD, Polynomial.eval_map_apply]
      simp only [polynomialAgreementSet, commonCurveAgreementSet, mem_filter, mem_univ,
        true_and, hword]
      constructor
      · intro hhit t
        obtain ⟨h0, h1⟩ := hno l hhit
        rw [hev 0] at h0
        rw [hev 1] at h1
        fin_cases t
        · exact iota.injective h0
        · exact iota.injective h1
      · intro hall
        have h0 := hall 0
        have h1 := hall 1
        rw [hWeq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hev 0, hev 1, h0,
          h1]
  -- Each stage: cubic part on `B i`, quadratic part on `Acut i`.
  have hstage : ∀ i < e, ((S i).card : ℚ) ≤
      (∑ P ∈ B i, affineDegree P) * price n A k ^ 3 +
        (∑ P ∈ Acut i, affineDegree P) * price n A k ^ 2 := by
    intro i hi
    let SB := (S i).filter fun z => ∃ p ∈ B i, pt i z ∈ zeroLocus E p
    let SA := (S i).filter fun z => ¬ ∃ p ∈ B i, pt i z ∈ zeroLocus E p
    have hsplit : (S i).card = SB.card + SA.card :=
      (card_filter_add_card_filter_not _).symm
    have h1 : (SB.card : ℚ) ≤ (∑ P ∈ B i, affineDegree P) * price n A k ^ 3 :=
      hcount i hi SB (filter_subset _ _) (B i) 3 _
        (fun P hP => hMprime P (mem_filter.mp hP).1)
        (fun P hP => (hMdim P (mem_filter.mp hP).1).le) le_rfl
        (fun z hz => (mem_filter.mp hz).2)
    have h2 : (SA.card : ℚ) ≤ (∑ P ∈ Acut i, affineDegree P) * price n A k ^ 2 := by
      refine hcount i hi SA (filter_subset _ _) (Acut i) 2 _ ?_ ?_ le_rfl ?_
      · intro P hP
        obtain ⟨p, _, hP'⟩ := mem_biUnion.mp hP
        exact (Ideal.mem_minimalPrimesFinset.mp hP').isPrime
      · intro P hP
        obtain ⟨p, hp, hP'⟩ := mem_biUnion.mp hP
        obtain ⟨hpM, hpc⟩ := mem_filter.mp hp
        have := hMprime p hpM
        exact (natDegree_twoCut (hMdim p hpM) (hcout p (by omega)) hP').le
      · intro z hz
        obtain ⟨hzS, hnot⟩ := mem_filter.mp hz
        obtain ⟨p, hpM, hpz⟩ := hcoverM i hi z hzS
        have hout : gl (i + 1) ∉ p := fun hm =>
          hglne i hi z hzS (mem_zeroLocus_iff_le_ker_aeval.mp hpz hm)
        have hci : c p ≤ i := by
          have h1 := hcle p (i + 1) hout
          rcases Nat.lt_or_eq_of_le h1 with h | h
          · omega
          · exact (hnot ⟨p, mem_filter.mpr ⟨hpM, h⟩, hpz⟩).elim
        have hcut : p ⊔ Ideal.span {gl (c p)} ≤ RingHom.ker (aeval (pt i z)) := by
          refine sup_le (mem_zeroLocus_iff_le_ker_aeval.mp hpz) ?_
          rw [Ideal.span_le, Set.singleton_subset_iff]
          exact hglzero i hi z hzS (c p) hci
        have : (RingHom.ker (aeval (pt i z) : MvPolynomial σ' E →ₐ[E] E)).IsPrime :=
          RingHom.ker_isPrime _
        obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le hcut
        exact ⟨q, mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpM, hci⟩,
          Ideal.mem_minimalPrimesFinset.mpr hq⟩, mem_zeroLocus_iff_le_ker_aeval.mpr hqle⟩
    rw [hsplit, Nat.cast_add]
    exact add_le_add h1 h2
  -- Degrees of the families.
  have hBsum : ∑ i ∈ range e, ∑ P ∈ B i, affineDegree P ≤ Dq := by
    have hdisj : (↑(range e) : Set ℕ).PairwiseDisjoint B := by
      intro i _ j _ hij
      refine disjoint_filter.mpr fun p _ hpi hpj => hij ?_
      omega
    rw [← sum_biUnion hdisj]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => affineDegree_nonneg P) hMdeg
    intro P hP
    obtain ⟨i, _, hP'⟩ := mem_biUnion.mp hP
    exact (mem_filter.mp hP').1
  have hAone : ∀ i < e, ∑ P ∈ Acut i, affineDegree P ≤ Dq := by
    intro i hi
    refine (sum_biUnion_le_of_nonneg _ _ _ affineDegree_nonneg).trans ?_
    refine le_trans ?_ hMdeg
    calc _ ≤ ∑ p ∈ M.filter (fun p => c p ≤ i), affineDegree p := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hpM, hpc⟩ := mem_filter.mp hp
          have := hMprime p hpM
          have hcut := principalCut_sum_affineDegree_minimalPrimes_le (P := p)
            (hcout p (by omega)) (hgl (c p) (by omega)).1
          simpa using hcut
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun P _ _ => affineDegree_nonneg P
  have hAzero : ∑ P ∈ Acut 0, affineDegree P = 0 := by
    have : Acut 0 = ∅ := by
      refine eq_empty_of_forall_notMem fun P hP => ?_
      obtain ⟨p, hp, _⟩ := mem_biUnion.mp hP
      obtain ⟨hpM, hpc⟩ := mem_filter.mp hp
      have := hcpos p hpM
      omega
    rw [this, sum_empty]
  have hAsum : ∑ i ∈ range e, ∑ P ∈ Acut i, affineDegree P ≤ ((e - 1 : ℕ) : ℚ) * Dq := by
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      simp
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [sum_range_succ', hAzero, add_zero, Nat.add_sub_cancel]
    calc _ ≤ ∑ _i ∈ range e', Dq := sum_le_sum fun i hi => hAone (i + 1) (by simp at hi; omega)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  -- Assemble.
  calc ∑ i ∈ range e, ((S i).card : ℚ) ≤ ∑ i ∈ range e,
        ((∑ P ∈ B i, affineDegree P) * price n A k ^ 3 +
          (∑ P ∈ Acut i, affineDegree P) * price n A k ^ 2) :=
        sum_le_sum fun i hi => hstage i (mem_range.mp hi)
    _ = (∑ i ∈ range e, ∑ P ∈ B i, affineDegree P) * price n A k ^ 3 +
        (∑ i ∈ range e, ∑ P ∈ Acut i, affineDegree P) * price n A k ^ 2 := by
        rw [sum_add_distrib, sum_mul, sum_mul]
    _ ≤ Dq * price n A k ^ 3 + ((e - 1 : ℕ) : ℚ) * Dq * price n A k ^ 2 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hBsum (pow_nonneg hR0 3)
        · exact mul_le_mul_of_nonneg_right hAsum (pow_nonneg hR0 2)

end

end ProximityGap.S16L30Region

#print axioms ProximityGap.S16L30Region.jointInitialJetEquation_separant
#print axioms ProximityGap.S16L30Region.top_card_le
