/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertBlocks
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertEMSound
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertSound
import ArkLib.Research.ProximityGap.Frontier.TaylorHilbert
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! # Assembly of the tilted Taylor-Hilbert origin rank bound

Connects `TiltedHilbertBlocks`, `TiltedHilbertSlices`, `TiltedHilbertEMSound`,
and `TiltedHilbertSound` to prove:
1. `sourceEM_le_tiltedExponents`: `sumSourceEM` lower-bounds `(tiltedExponents ...).card`.
2. `tilted_rank_le_EM`: `tiltedMatrix` origin rank ≤ `sumPreEM + sumLayerSegEM`.
3. `exists_tilted_interpolant_of_EM`: EM surplus + `segsValid` yields a nonzero
   interpolant `Q : DifferentialPolynomial F 3` with full contact order `m`.
-/
set_option autoImplicit false
namespace ProximityGap.TiltedHilbertAssembly
open ReedSolomon ReedSolomon.HiddenDerivative MvPolynomial PolynomialDifferential Finset
open ProximityGap.TiltedHilbertQuasi ProximityGap.TiltedHilbertEval
open ProximityGap.TiltedHilbertCounts ProximityGap.TiltedHilbertSlices
open ProximityGap.TiltedHilbertEM ProximityGap.TiltedHilbertEMSound
open ProximityGap.TiltedHilbertBlocks ProximityGap.TiltedHilbertSound
open ProximityGap.TaylorHilbert

noncomputable section

/-! ### Part 1: Source counts and `triplesTilt` cardinalities -/

private lemma fullDerivativeJetWeight_eq (u : JetVariable 3 →₀ ℕ) :
    fullDerivativeJetWeight u = u (some 1) + 2 * u (some 2) + 3 * u (some 3) := by
  classical
  change (u.weight jetDerivativeWeight) = _
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option,
    Fin.sum_univ_four]
  simp only [jetDerivativeWeight, smul_eq_mul, mul_zero, zero_add]
  change u (some 0) * 0 + u (some 1) * 1 + u (some 2) * 2 + u (some 3) * 3 = _
  ring

private lemma finrank_sup_le_sum_aux {F M ι : Type*} [Field F] [AddCommGroup M] [Module F M]
    [DecidableEq ι] (s : Finset ι) (S : ι → Submodule F M)
    (hfin : ∀ i ∈ s, Module.Finite F (S i)) :
    Module.Finite F (s.sup S : Submodule F M) ∧
      Module.finrank F (s.sup S : Submodule F M) ≤ ∑ i ∈ s, Module.finrank F (S i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, sum_empty]
    exact ⟨inferInstance, (finrank_bot F M).le⟩
  | insert a s ha ih =>
    have haF : Module.Finite F (S a) := hfin a (mem_insert_self a s)
    obtain ⟨hsF, hsR⟩ := ih fun i hi => hfin i (mem_insert_of_mem hi)
    rw [Finset.sup_insert, sum_insert ha]
    have : Module.Finite F (S a) := haF
    have : Module.Finite F (s.sup S : Submodule F M) := hsF
    have h := Submodule.finrank_sup_add_finrank_inf_eq (S a) (s.sup S)
    exact ⟨inferInstance, by omega⟩

private lemma finrank_sup_le_sum {F M ι : Type*} [Field F] [AddCommGroup M] [Module F M]
    [DecidableEq ι] (s : Finset ι) (S : ι → Submodule F M)
    (hfin : ∀ i ∈ s, Module.Finite F (S i)) :
    Module.finrank F (s.sup S : Submodule F M) ≤ ∑ i ∈ s, Module.finrank F (S i) :=
  (finrank_sup_le_sum_aux s S hfin).2

private lemma swap_rank_u {F E A B : Type*} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B] [Module.Finite F E]
    (f : E →ₗ[F] A) (g : E →ₗ[F] B) :
    Module.finrank F (LinearMap.range (g.domRestrict (LinearMap.ker f))) +
      Module.finrank F (LinearMap.range f) =
      Module.finrank F (LinearMap.range (f.domRestrict (LinearMap.ker g))) +
      Module.finrank F (LinearMap.range g) := by
  let e : LinearMap.ker (g.domRestrict (LinearMap.ker f)) ≃ₗ[F]
      LinearMap.ker (f.domRestrict (LinearMap.ker g)) :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := e.finrank_eq
  have h1 := (g.domRestrict (LinearMap.ker f)).finrank_range_add_finrank_ker
  have h2 := (f.domRestrict (LinearMap.ker g)).finrank_range_add_finrank_ker
  have h3 := f.finrank_range_add_finrank_ker
  have h4 := g.finrank_range_add_finrank_ker
  omega

private lemma mem_triplesCap_iff {t a c : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ triplesCap t a c ↔
      x.1 + x.2.1 + x.2.2 ≤ t ∧ x.1 + 2 * x.2.1 + 3 * x.2.2 < a ∧ x.2.2 ≤ c := by
  simp only [triplesCap, triples, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨_, h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨by omega, by omega, by omega⟩, h1, h2⟩, h3⟩

private lemma mem_triplesTilt_iff {t a c B : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ triplesTilt t a c B ↔
      x.1 + x.2.1 + x.2.2 ≤ t ∧ x.1 + 2 * x.2.1 + 3 * x.2.2 < a ∧ x.2.2 ≤ c ∧
        2 * x.1 + 5 * x.2.1 + 8 * x.2.2 ≤ B := by
  simp only [triplesTilt, mem_filter, mem_triplesCap_iff]; tauto

theorem triplesTilt_eq_bound (t W c B : ℕ) :
    triplesTilt t (min (W + 1) ((B + t) / 3 + 1)) c B = triplesTilt t (W + 1) c B := by
  ext x; simp only [mem_triplesTilt_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hw : x.1 + 2 * x.2.1 + 3 * x.2.2 ≤ (B + t) / 3 := by omega
    exact ⟨h1, by omega, h3, h4⟩

theorem triplesTilt_card_eq {t b c B : ℕ} (hb : b ≤ (B + t) / 3 + 1) :
    ((triplesTilt t b c B).card : ℤ) = cappedFn Fz t b c - lossFn b c B := by
  have hloss : lossFn b c B =
      (((triplesCap t b c).filter fun x => B < 2 * x.1 + 5 * x.2.1 + 8 * x.2.2).card : ℤ) := by
    rw [lossFn_eq_card b c (B : ℤ)]
    congr 1; congr 1
    ext ⟨i, j, r⟩
    simp only [mem_filter, mem_triplesCap_iff, mem_product, mem_range]
    constructor
    · rintro ⟨⟨_, _, h3⟩, h4, h5⟩
      have hwb : i + 2 * j + 3 * r < b := by omega
      have h3w : 3 * (i + 2 * j + 3 * r) ≤ B + t := by omega
      exact ⟨⟨by omega, hwb, by omega⟩, by omega⟩
    · rintro ⟨⟨_, hw, hrc⟩, hgt⟩
      exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  have hpart : (triplesCap t b c).card =
      (triplesTilt t b c B).card +
      ((triplesCap t b c).filter fun x => B < 2 * x.1 + 5 * x.2.1 + 8 * x.2.2).card := by
    rw [← card_filter_add_card_filter_not (s := triplesCap t b c)
      (p := fun x => 2 * x.1 + 5 * x.2.1 + 8 * x.2.2 ≤ B)]
    congr 1; congr 1; ext x; simp [not_le]
  have hcap : ((triplesCap t b c).card : ℤ) = cappedFn Fz t b c :=
    (cappedFn_Fz_eq_card t b c).symm
  rw [hloss, ← hcap]; omega

theorem triplesTilt_card_mono_eq {t a b c B : ℕ} (hab : a ≤ b) (hb : b ≤ (B + t) / 3 + 1) :
    ((triplesTilt t a c B).card : ℤ) = cappedFn Fz t a c - lossFn a c B :=
  triplesTilt_card_eq (hab.trans hb)

theorem tiltedExponents_card_eq {kD W L c B v : ℕ} (hD : 0 < kD) (_hv : kD * v < L) :
    (tiltedExponents kD W (L : ℝ) c B v hD).card =
      ∑ t ∈ range (v + 1), (L - kD * t) * (triplesTilt t (W + 1) c B).card := by
  classical
  let T := (range (v + 1)).sigma fun t =>
    range (L - kD * t) ×ˢ triplesTilt t (W + 1) c B
  have hcard : T.card = ∑ t ∈ range (v + 1), (L - kD * t) * (triplesTilt t (W + 1) c B).card := by
    simp [T, card_sigma, card_product]
  rw [← hcard]
  refine card_bij (fun u _ => ⟨totalJetDegree u, (u none, (u (some 1), u (some 2), u (some 3)))⟩)
    ?_ ?_ ?_
  · intro u hu
    have h := mem_tiltedExponents.mp hu
    have hdeg : totalJetDegree u ≤ v := h.1.2.2
    have hwt : u (some 1) + 2 * u (some 2) + 3 * u (some 3) ≤ W := by
      have := h.1.1.1; rwa [fullDerivativeJetWeight_eq] at this
    have hsum : u (some 1) + u (some 2) + u (some 3) ≤ totalJetDegree u := by
      rw [totalJetDegree_eq_sum, Fin.sum_univ_four]; omega
    have hL : u none + kD * totalJetDegree u < L := by
      have := h.1.1.2
      exact_mod_cast (by simpa [differentialWeight] using this :
        ((u none + kD * totalJetDegree u : ℕ) : ℝ) < (L : ℝ))
    have hc : u (some 3) ≤ c := h.1.2.1
    have hB : 2 * u (some 1) + 5 * u (some 2) + 8 * u (some 3) ≤ B := by
      have := h.2; rwa [weight_tiltWeight] at this
    simp only [T, mem_sigma, mem_range, mem_product, mem_triplesTilt_iff]
    exact ⟨by omega, by omega, hsum, by omega, hc, hB⟩
  · intro u1 _ u2 _ he
    have h1 := congrArg Sigma.fst he
    have h2 := congrArg (fun p => p.2.1) he
    have h3 := congrArg (fun p => p.2.2.1) he
    have h4 := congrArg (fun p => p.2.2.2.1) he
    have h5 := congrArg (fun p => p.2.2.2.2) he
    dsimp only at h1 h2 h3 h4 h5
    have h0 : u1 (some 0) = u2 (some 0) := by
      rw [totalJetDegree_eq_sum, totalJetDegree_eq_sum, Fin.sum_univ_four, Fin.sum_univ_four] at h1
      omega
    ext x; cases x with
    | none => exact h2
    | some i => fin_cases i <;> assumption
  · rintro ⟨t, x, i, j, r⟩ hmem
    simp only [T, mem_sigma, mem_range, mem_product, mem_triplesTilt_iff] at hmem
    rcases hmem with ⟨ht, hx, hsum, hwt, hrc, hB⟩
    let u : JetVariable 3 →₀ ℕ :=
      Finsupp.single none x + Finsupp.single (some 0) (t - (i + j + r)) +
      Finsupp.single (some 1) i + Finsupp.single (some 2) j + Finsupp.single (some 3) r
    have htot : totalJetDegree u = t := by
      rw [totalJetDegree_eq_sum, Fin.sum_univ_four]
      simp [u, Finsupp.add_apply]; omega
    have hu_mem : u ∈ tiltedExponents kD W (L : ℝ) c B v hD := by
      rw [mem_tiltedExponents]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · rw [fullDerivativeJetWeight_eq]; simp [u, Finsupp.add_apply]; omega
      · have hu0 : u none = x := by simp [u, Finsupp.add_apply]
        have : ((u none + kD * totalJetDegree u : ℕ) : ℝ) < (L : ℝ) := by
          rw [hu0, htot]; exact_mod_cast (by omega : x + kD * t < L)
        simpa [differentialWeight] using this
      · simp [u, Finsupp.add_apply]; omega
      · omega
      · rw [weight_tiltWeight]; simp [u, Finsupp.add_apply]; omega
    refine ⟨u, hu_mem, Sigma.ext htot (heq_of_eq ?_)⟩
    simp [u, Finsupp.add_apply]

theorem sourceEM_le_tiltedExponents {kD W L c B v : ℕ} (hD : 0 < kD)
    (hB : B ≤ 3 * W + 3) (hv : kD * v < L) :
    let src := sumSourceEM W v c B
    (L : ℤ) * src.1 - (kD : ℤ) * src.2 ≤
      TiltedHilbertEM.D * ((tiltedExponents kD W (L : ℝ) c B v hD).card : ℤ) := by
  intro src
  obtain ⟨h1, h2⟩ := sumSourceEM_bounds W v c B hB
  rw [tiltedExponents_card_eq hD hv, Nat.cast_sum]
  have hRHS : ∑ t ∈ range (v + 1), (((L - kD * t) * (triplesTilt t (W + 1) c B).card : ℕ) : ℤ) =
      (L : ℤ) * (∑ t ∈ range (v + 1), ((triplesTilt t (W + 1) c B).card : ℤ)) -
      (kD : ℤ) * (∑ t ∈ range (v + 1), (t : ℤ) * ((triplesTilt t (W + 1) c B).card : ℤ)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    have hlt : kD * t ≤ L := by
      have : t ≤ v := by rw [mem_range] at ht; omega
      exact (Nat.mul_le_mul_left kD this).trans hv.le
    rw [Nat.cast_mul, Nat.cast_sub hlt, Nat.cast_mul]; ring
  rw [hRHS, mul_sub]
  have hsum_eq : ∀ t : ℕ, ((triplesTilt t (W + 1) c B).card : ℤ) =
      (let b := min (W + 1) ((B + t) / 3 + 1); cappedFn Fz t b c - lossFn b c B) := fun t => by
    rw [← triplesTilt_eq_bound t W c B]
    exact triplesTilt_card_eq (min_le_right _ _)
  have h1' : src.1 ≤ TiltedHilbertEM.D *
      ∑ t ∈ range (v + 1), ((triplesTilt t (W + 1) c B).card : ℤ) := by
    convert h1 using 2; exact sum_congr rfl fun t _ => hsum_eq t
  have h2' : TiltedHilbertEM.D *
      ∑ t ∈ range (v + 1), (t : ℤ) * ((triplesTilt t (W + 1) c B).card : ℤ) ≤ src.2 := by
    convert h2 using 2; exact sum_congr rfl fun t _ => by rw [hsum_eq t]
  have hL_nn : (0 : ℤ) ≤ L := Nat.cast_nonneg _
  have hk_nn : (0 : ℤ) ≤ kD := Nat.cast_nonneg _
  nlinarith

/-! ### Part 2: Polynomial `U ↔ V` change of variables and `f(ker g)` rank bound -/

private def uToV (F : Type*) [Field F] :
    MvPolynomial (Fin 4) F →ₐ[F] MvPolynomial (Fin 4) F :=
  aeval ![X 0, X 0 - X 1, X 2 - X 1, X 2 - X 3]

private def vToU (F : Type*) [Field F] :
    MvPolynomial (Fin 4) F →ₐ[F] MvPolynomial (Fin 4) F :=
  aeval ![X 0, X 0 - X 1, X 0 - X 1 + X 2, X 0 - X 1 + X 2 - X 3]

private lemma uToV_comp_vToU (F : Type*) [Field F] :
    (uToV F).comp (vToU F) = AlgHom.id F _ := by
  apply algHom_ext; intro i; fin_cases i <;> simp [uToV, vToU]

private lemma vToU_comp_uToV (F : Type*) [Field F] :
    (vToU F).comp (uToV F) = AlgHom.id F _ := by
  apply algHom_ext; intro i; fin_cases i <;> simp [uToV, vToU]

private def wt4 (m : Fin 4 →₀ ℕ) : ℕ := m 1 + 2 * m 2 + 3 * m 3
private def deg4 (m : Fin 4 →₀ ℕ) : ℕ := m 0 + m 1 + m 2 + m 3
private def tilt4 (m : Fin 4 →₀ ℕ) : ℕ := 2 * m 1 + 5 * m 2 + 8 * m 3

private def exp4 (a b d e : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 d + Finsupp.single 3 e

private lemma exp4_apply (a b d e : ℕ) :
    exp4 a b d e 0 = a ∧ exp4 a b d e 1 = b ∧ exp4 a b d e 2 = d ∧ exp4 a b d e 3 = e := by
  simp [exp4]

private lemma exp4_eq_self (m : Fin 4 →₀ ℕ) : exp4 (m 0) (m 1) (m 2) (m 3) = m := by
  ext i; fin_cases i <;> simp [exp4]

private lemma monomial4_eq (F : Type*) [Field F] (a b d e : ℕ) (r : F) :
    C r * (X 0 ^ a * X 1 ^ b * X 2 ^ d * X 3 ^ e : MvPolynomial (Fin 4) F) =
      monomial (exp4 a b d e) r := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
  simp [exp4_apply, mul_assoc]

private lemma supp_X {F : Type*} [Field F] {σ : Type*} (i : σ) {m : σ →₀ ℕ}
    (hm : m ∈ (X i : MvPolynomial σ F).support) : m = Finsupp.single i 1 := by
  rw [MvPolynomial.X] at hm; exact mem_singleton.mp (support_monomial_subset hm)

private lemma supp_sub {F : Type*} [Field F] {σ : Type*} {p q : MvPolynomial σ F}
    {m : σ →₀ ℕ} (hm : m ∈ (p - q).support) : m ∈ p.support ∨ m ∈ q.support := by
  classical
  rw [sub_eq_add_neg] at hm
  rcases mem_union.mp (support_add hm) with h | h
  · exact Or.inl h
  · exact Or.inr (by rwa [support_neg] at h)

private lemma supp_add {F : Type*} [Field F] {σ : Type*} {p q : MvPolynomial σ F}
    {m : σ →₀ ℕ} (hm : m ∈ (p + q).support) : m ∈ p.support ∨ m ∈ q.support := by
  classical
  exact mem_union.mp (support_add hm)

private lemma tilt_support_bound {F : Type*} [Field F]
    (φ : MvPolynomial (Fin 4) F →ₐ[F] MvPolynomial (Fin 4) F)
    (hgen : ∀ i : Fin 4, ∀ m ∈ (φ (X i)).support,
      deg4 m = 1 ∧ wt4 m ≤ i.val ∧ m 3 ≤ (if i = 3 then 1 else 0) ∧
      tilt4 m ≤ (match i with | 0 => 0 | 1 => 2 | 2 => 5 | 3 => 8))
    {t b c B : ℕ} {p : MvPolynomial (Fin 4) F}
    (hp : ∀ m ∈ p.support, deg4 m = t ∧ wt4 m < b ∧ m 3 ≤ c ∧ tilt4 m ≤ B) :
    ∀ m ∈ (φ p).support, deg4 m = t ∧ wt4 m < b ∧ m 3 ≤ c ∧ tilt4 m ≤ B := by
  classical
  have hmul : ∀ (q1 q2 : MvPolynomial (Fin 4) F) (d1 d2 w1 w2 c1 c2 B1 B2 : ℕ),
      (∀ m ∈ q1.support, deg4 m = d1 ∧ wt4 m ≤ w1 ∧ m 3 ≤ c1 ∧ tilt4 m ≤ B1) →
      (∀ m ∈ q2.support, deg4 m = d2 ∧ wt4 m ≤ w2 ∧ m 3 ≤ c2 ∧ tilt4 m ≤ B2) →
      ∀ m ∈ (q1 * q2).support,
        deg4 m = d1 + d2 ∧ wt4 m ≤ w1 + w2 ∧ m 3 ≤ c1 + c2 ∧ tilt4 m ≤ B1 + B2 := by
    intro q1 q2 d1 d2 w1 w2 c1 c2 B1 B2 h1 h2 m hm
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul q1 q2 hm)
    have a1 := h1 m1 hm1; have a2 := h2 m2 hm2
    simp only [deg4, wt4, tilt4, Finsupp.add_apply] at a1 a2 ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩
  let ti : Fin 4 → ℕ := fun i => match i with | 0 => 0 | 1 => 2 | 2 => 5 | 3 => 8
  have hpow : ∀ (i : Fin 4) (n : ℕ), ∀ m ∈ (φ (X i) ^ n).support,
      deg4 m = n ∧ wt4 m ≤ n * i.val ∧ m 3 ≤ n * (if i = 3 then 1 else 0) ∧
      tilt4 m ≤ n * ti i := fun i n => by
    induction n with
    | zero =>
      intro m hm
      have h0 : m = 0 := mem_singleton.mp (support_C_subset (r := (1 : F)) (by
        rw [pow_zero] at hm; rwa [map_one]))
      subst h0; simp [deg4, wt4, tilt4]
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
      exact hmul _ _ n 1 (n * i.val) i.val (n * (if i = 3 then 1 else 0))
        (if i = 3 then 1 else 0) (n * ti i) (ti i) ih (hgen i)
  intro m hm
  rw [p.as_sum, map_sum] at hm
  obtain ⟨e, he, hme⟩ := mem_biUnion.mp (support_sum hm)
  have he' := hp e he
  have hm_eq : φ (monomial e (p.coeff e)) =
      C (p.coeff e) * (φ (X 0) ^ e 0 * φ (X 1) ^ e 1 * φ (X 2) ^ e 2 * φ (X 3) ^ e 3) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
    simp [mul_assoc]
  rw [hm_eq] at hme
  have hC : ∀ μ ∈ (C (p.coeff e) : MvPolynomial (Fin 4) F).support,
      deg4 μ = 0 ∧ wt4 μ ≤ 0 ∧ μ 3 ≤ 0 ∧ tilt4 μ ≤ 0 := fun μ hμ => by
    rw [mem_singleton.mp (support_C_subset hμ)]; simp [deg4, wt4, tilt4]
  have h01 := hmul _ _ (e 0) (e 1) 0 (e 1) 0 0 0 (2 * e 1)
    (by simpa [ti] using hpow 0 (e 0)) (by simpa [ti, mul_comm] using hpow 1 (e 1))
  have h012 := hmul _ _ (e 0 + e 1) (e 2) (e 1) (2 * e 2) 0 0 (2 * e 1) (5 * e 2)
    (by simpa using h01) (by simpa [ti, mul_comm] using hpow 2 (e 2))
  have h0123 := hmul _ _ (e 0 + e 1 + e 2) (e 3) (e 1 + 2 * e 2) (3 * e 3) 0 (e 3)
    (2 * e 1 + 5 * e 2) (8 * e 3) (by simpa using h012)
    (by simpa [ti, mul_comm] using hpow 3 (e 3))
  have htot := hmul _ _ 0 (e 0 + e 1 + e 2 + e 3) 0 (e 1 + 2 * e 2 + 3 * e 3) 0 (e 3)
    0 (2 * e 1 + 5 * e 2 + 8 * e 3) hC (by simpa using h0123)
  have hres := htot m hme
  simp only [deg4, wt4, tilt4] at he' hres ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma uToV_tilt_bound {F : Type*} [Field F] {t b c B : ℕ}
    {p : MvPolynomial (Fin 4) F}
    (hp : ∀ m ∈ p.support, deg4 m = t ∧ wt4 m < b ∧ m 3 ≤ c ∧ tilt4 m ≤ B) :
    ∀ m ∈ (uToV F p).support, deg4 m = t ∧ wt4 m < b ∧ m 3 ≤ c ∧ tilt4 m ≤ B := by
  refine tilt_support_bound (uToV F) (fun i m hm => ?_) hp
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, uToV, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hm ⊢
  · rw [supp_X 0 hm]; simp [deg4, wt4, tilt4]
  · rcases supp_sub hm with h | h <;> rw [supp_X _ h] <;> simp [deg4, wt4, tilt4]
  · rcases supp_sub hm with h | h <;> rw [supp_X _ h] <;> simp [deg4, wt4, tilt4]
  · rcases supp_sub hm with h | h <;> rw [supp_X _ h] <;> simp [deg4, wt4, tilt4]

private lemma uToV_wt_ge_mon {F : Type*} [Field F] (a b c d : ℕ) :
    ∀ μ ∈ (uToV F (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d)).support,
      c + 2 * d ≤ wt4 μ := by
  have hmul : ∀ (p q : MvPolynomial (Fin 4) F) (k1 k2 : ℕ),
      (∀ μ ∈ p.support, k1 ≤ wt4 μ) → (∀ μ ∈ q.support, k2 ≤ wt4 μ) →
      ∀ μ ∈ (p * q).support, k1 + k2 ≤ wt4 μ := fun p q k1 k2 hp hq μ hμ => by
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := mem_add.mp (support_mul p q hμ)
    have h1 := hp m1 hm1; have h2 := hq m2 hm2
    simp only [wt4, Finsupp.add_apply] at h1 h2 ⊢; omega
  have hpow : ∀ (p : MvPolynomial (Fin 4) F) (k r : ℕ),
      (∀ μ ∈ p.support, k ≤ wt4 μ) → ∀ μ ∈ (p ^ r).support, r * k ≤ wt4 μ := by
    intro p k r hp; induction r with
    | zero => intro μ hμ; simp
    | succ r ih =>
      intro μ hμ; rw [pow_succ] at hμ
      have := hmul _ _ (r * k) k ih hp μ hμ; rw [Nat.succ_mul]; exact this
  have h2 : ∀ μ ∈ (uToV F (X 2)).support, 1 ≤ wt4 μ := fun μ hμ => by
    simp only [uToV, aeval_X, Matrix.cons_val] at hμ
    rcases supp_sub hμ with h | h <;> rw [supp_X _ h] <;> simp [wt4]
  have h3 : ∀ μ ∈ (uToV F (X 3)).support, 2 ≤ wt4 μ := fun μ hμ => by
    simp only [uToV, aeval_X, Matrix.cons_val] at hμ
    rcases supp_sub hμ with h | h <;> rw [supp_X _ h] <;> simp [wt4]
  have h01 := hmul (uToV F (X 0) ^ a) (uToV F (X 1) ^ b) 0 0
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  have h2p := hpow (uToV F (X 2)) 1 c h2
  have h3p := hpow (uToV F (X 3)) 2 d h3
  have h012 := hmul (uToV F (X 0) ^ a * uToV F (X 1) ^ b) (uToV F (X 2) ^ c) 0 c
    (by simp) (by simpa using h2p)
  have htot := hmul ((uToV F (X 0) ^ a * uToV F (X 1) ^ b) * uToV F (X 2) ^ c)
    (uToV F (X 3) ^ d) c (2 * d) (by simpa using h012) (by simpa [mul_comm] using h3p)
  intro μ hμ
  simp only [map_mul, map_pow] at hμ
  exact htot μ hμ

private lemma vToU_tilt_bound {F : Type*} [Field F] {t b c B : ℕ}
    {p : MvPolynomial (Fin 4) F}
    (hp : ∀ m ∈ p.support, deg4 m = t ∧ wt4 m < b ∧ m 3 ≤ c ∧ tilt4 m ≤ B) :
    ∀ m ∈ (vToU F p).support, deg4 m = t ∧ wt4 m < b ∧ m 3 ≤ c ∧ tilt4 m ≤ B := by
  refine tilt_support_bound (vToU F) (fun i m hm => ?_) hp
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vToU, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hm ⊢
  · rw [supp_X 0 hm]; simp [deg4, wt4, tilt4]
  · rcases supp_sub hm with h | h <;> rw [supp_X _ h] <;> simp [deg4, wt4, tilt4]
  · rcases supp_add hm with h | h
    · rcases supp_sub h with h | h <;> rw [supp_X _ h] <;> simp [deg4, wt4, tilt4]
    · rw [supp_X _ h]; simp [deg4, wt4, tilt4]
  · rcases supp_sub hm with h | h
    · rcases supp_add h with h | h
      · rcases supp_sub h with h | h <;> rw [supp_X _ h] <;> simp [deg4, wt4, tilt4]
      · rw [supp_X _ h]; simp [deg4, wt4, tilt4]
    · rw [supp_X _ h]; simp [deg4, wt4, tilt4]

private lemma vToU_support_bound {F : Type*} [Field F] {t b c : ℕ}
    {p : MvPolynomial (Fin 4) F}
    (hp : ∀ m ∈ p.support, deg4 m = t ∧ wt4 m < b ∧ m 3 ≤ c) :
    ∀ m ∈ (vToU F p).support, deg4 m = t ∧ wt4 m < b ∧ m 3 ≤ c := by
  have h := vToU_tilt_bound (B := 8 * t) fun m hm => by
    have := hp m hm; refine ⟨this.1, this.2.1, this.2.2, ?_⟩
    simp only [deg4, tilt4] at this ⊢; omega
  exact fun m hm => ⟨(h m hm).1, (h m hm).2.1, (h m hm).2.2.1⟩

/-- Pure polynomial map `U₀ ↦ 1, U₁ ↦ X, U₂ ↦ Y(1 - X), U₃ ↦ Z(1 - X)(1 + Y)`. -/
private def psi (F : Type*) [Field F] :
    MvPolynomial (Fin 4) F →ₐ[F] MvPolynomial (Fin 3) F :=
  aeval ![1, X 0, X 1 * (1 - X 0), X 2 * (1 - X 0) * (1 + X 1)]

private lemma psi_vToU_monomial {F : Type*} [Field F] (a b d e : ℕ) :
    psi F (vToU F (X 0 ^ a * X 1 ^ b * X 2 ^ d * X 3 ^ e)) =
      (1 - X 0) ^ (b + d + e) * (1 + X 1) ^ (d + e) * (1 - X 2) ^ e := by
  have h0 : psi F (vToU F (X 0)) = 1 := by simp [psi, vToU]
  have h1 : psi F (vToU F (X 1)) = 1 - X 0 := by simp [psi, vToU]
  have h2 : psi F (vToU F (X 2)) = (1 - X 0) * (1 + X 1) := by
    simp only [vToU, aeval_X, Matrix.cons_val, map_add, map_sub, psi, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have h3 : psi F (vToU F (X 3)) = (1 - X 0) * (1 + X 1) * (1 - X 2) := by
    simp only [vToU, aeval_X, Matrix.cons_val, map_add, map_sub, psi, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  simp only [map_mul, map_pow, h0, h1, h2, h3, one_pow, one_mul, mul_pow, pow_add]; ring

private lemma psi_monomial_lead {F : Type*} [Field F] (a i j r : ℕ) :
    let m0 := exp3 i j r
    (psi F (X 0 ^ a * X 1 ^ i * X 2 ^ j * X 3 ^ r)).coeff m0 = 1 ∧
    ∀ μ ∈ (psi F (X 0 ^ a * X 1 ^ i * X 2 ^ j * X 3 ^ r)).support,
      μ = m0 ∨ i + 2 * j + 3 * r < wt3 μ := by
  intro m0
  have hfac : psi F (X 0 ^ a * X 1 ^ i * X 2 ^ j * X 3 ^ r) =
      monomial m0 1 * ((1 - X 0) ^ (j + r) * (1 + X 1) ^ r) := by
    have hp : psi F (X 0 ^ a * X 1 ^ i * X 2 ^ j * X 3 ^ r) =
        X 0 ^ i * (X 1 * (1 - X 0)) ^ j * (X 2 * (1 - X 0) * (1 + X 1)) ^ r := by simp [psi]
    rw [hp]
    have hm : monomial m0 (1 : F) = X 0 ^ i * X 1 ^ j * X 2 ^ r := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp [m0, exp3_0, exp3_1, exp3_2]
    rw [hm, mul_pow, mul_pow, mul_pow, pow_add]; ring
  set rem : MvPolynomial (Fin 3) F := (1 - X 0) ^ (j + r) * (1 + X 1) ^ r
  have hrem0 : rem.coeff 0 = 1 := by
    have h0 : eval (0 : Fin 3 → F) rem = 1 := by simp [rem]
    rw [← h0, eval_eq', sum_eq_single 0]
    · simp
    · intro μ _ hne
      have hex : ∃ k : Fin 3, μ k ≠ 0 := by
        by_contra hall; push Not at hall; apply hne; ext k; exact hall k
      obtain ⟨k, hk⟩ := hex
      have hp0 : ∏ s : Fin 3, (0 : F) ^ μ s = 0 :=
        prod_eq_zero (mem_univ k) (zero_pow hk)
      change rem.coeff μ * ∏ s : Fin 3, (0 : F) ^ μ s = 0
      rw [hp0, mul_zero]
    · intro hc; simp [notMem_support_iff.mp hc]
  rw [hfac]
  constructor
  · rw [coeff_monomial_mul', ite_eq_left le_rfl, tsub_self, one_mul, hrem0]
  · intro μ hμ
    obtain ⟨m1, hm1, m2, _, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hμ)
    rw [mem_singleton.mp (support_monomial_subset hm1)]
    by_cases h2 : m2 = 0
    · exact Or.inl (by simp [h2])
    · right
      have hwt_pos : 0 < wt3 m2 := by
        by_contra hz
        have : m2 0 = 0 ∧ m2 1 = 0 ∧ m2 2 = 0 := by unfold wt3 at hz; omega
        apply h2; ext k; fin_cases k <;> tauto
      simp only [wt3, Finsupp.add_apply, m0, exp3_0, exp3_1, exp3_2] at hwt_pos ⊢; omega

private lemma coeff_prod_binom {F : Type*} [Field F] (x q z i j r : ℕ) :
    (((1 - X 0 : MvPolynomial (Fin 3) F) ^ x * (1 + X 1) ^ q * (1 - X 2) ^ z).coeff
      (exp3 i j r)) =
      ((-1 : F) ^ (i + r)) * (x.choose i : F) * (q.choose j : F) * (z.choose r : F) := by
  have hsingle : ∀ (idx : Fin 3) (k : ℕ),
      (Finsupp.single idx k).prod (fun s e => (X s : MvPolynomial (Fin 3) F) ^ e) = X idx ^ k := by
    intro idx k
    rw [Finsupp.prod_fintype _ _ (by simp), prod_eq_single idx
      (fun s _ hne => by simp [hne]) (fun h => absurd (mem_univ idx) h)]
    simp
  have hpow_sub : ∀ (idx : Fin 3) (n : ℕ),
      (1 - X idx : MvPolynomial (Fin 3) F) ^ n =
        ∑ k ∈ range (n + 1),
          monomial (Finsupp.single idx k) ((-1 : F) ^ k * (n.choose k : F)) := by
    intro idx n; rw [sub_eq_add_neg, add_comm, add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, show (-X idx : MvPolynomial (Fin 3) F) = C (-1) * X idx by simp,
      mul_pow, ← map_pow, ← map_natCast C, MvPolynomial.monomial_eq, hsingle,
      map_mul, map_pow, map_neg, map_one]; ring
  have hpow_add : ∀ (idx : Fin 3) (n : ℕ),
      (1 + X idx : MvPolynomial (Fin 3) F) ^ n =
        ∑ k ∈ range (n + 1), monomial (Finsupp.single idx k) (n.choose k : F) := by
    intro idx n; rw [add_comm, add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, MvPolynomial.monomial_eq, hsingle, map_natCast]; ring
  rw [hpow_sub 0 x, hpow_add 1 q, hpow_sub 2 z]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, coeff_sum, monomial_mul_monomial, coeff_monomial]
  have heq : ∀ a b d : ℕ,
      Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 d = exp3 i j r ↔
        a = i ∧ b = j ∧ d = r := by
    intro a b d
    constructor
    · intro h
      have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h; have h2 := congrArg (· 2) h
      simp [exp3_0, exp3_1, exp3_2] at h0 h1 h2; exact ⟨h0, h1, h2⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  simp_rw [heq]
  by_cases hi : i < x + 1
  · by_cases hj : j < q + 1
    · by_cases hr : r < z + 1
      · rw [sum_eq_single i (fun a _ hne => sum_eq_zero fun d _ => sum_eq_zero fun b _ =>
          ite_eq_right (by tauto)) (fun hc => absurd (mem_range.mpr hi) hc)]
        rw [sum_eq_single r (fun d _ hne => sum_eq_zero fun b _ =>
          ite_eq_right (by tauto)) (fun hc => absurd (mem_range.mpr hr) hc)]
        rw [sum_eq_single j (fun b _ hne => ite_eq_right (by tauto))
          (fun hc => absurd (mem_range.mpr hj) hc)]
        simp only [and_self, ↓reduceIte, pow_add]; ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : z < r), Nat.cast_zero, mul_zero]
        exact sum_eq_zero fun a _ => sum_eq_zero fun d hd => sum_eq_zero fun b _ =>
          ite_eq_right fun ⟨_, _, h⟩ => hr (by subst h; exact mem_range.mp hd)
    · rw [Nat.choose_eq_zero_of_lt (by omega : q < j), Nat.cast_zero, mul_zero, zero_mul]
      exact sum_eq_zero fun a _ => sum_eq_zero fun d _ => sum_eq_zero fun b hb =>
        ite_eq_right fun ⟨_, h, _⟩ => hj (by subst h; exact mem_range.mp hb)
  · rw [Nat.choose_eq_zero_of_lt (by omega : x < i), Nat.cast_zero, mul_zero, zero_mul, zero_mul]
    exact sum_eq_zero fun a ha => sum_eq_zero fun d _ => sum_eq_zero fun b _ =>
      ite_eq_right fun ⟨h, _, _⟩ => hi (by subst h; exact mem_range.mp ha)

private lemma choose_cast_in_span {F : Type*} [Field F] (k : ℕ)
    (hk : (k.factorial : F) ≠ 0) :
    ∃ cs : ℕ → F, ∀ x : ℕ, (x.choose k : F) = ∑ i ∈ range (k + 1), cs i * (x : F) ^ i := by
  have hpoly : ∀ n : ℕ, ∃ p : Polynomial F,
      p.natDegree ≤ n ∧ ∀ x : ℕ, p.eval (x : F) = ((x.descFactorial n : ℕ) : F) := by
    intro n; induction n with
    | zero => exact ⟨1, by simp, fun x => by simp⟩
    | succ n ih =>
      obtain ⟨p, hdeg, hev⟩ := ih
      refine ⟨p * (Polynomial.X - Polynomial.C (n : F)), ?_, ?_⟩
      · refine Polynomial.natDegree_mul_le.trans ?_
        have : (Polynomial.X - Polynomial.C (n : F)).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        omega
      · intro x
        rw [Polynomial.eval_mul, hev, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Nat.descFactorial_succ]
        by_cases hx : n ≤ x
        · rw [Nat.cast_mul, Nat.cast_sub hx, mul_comm]
        · have : x.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          simp [this, Nat.sub_eq_zero_of_le (by omega : x ≤ n)]
  obtain ⟨p, hdeg, hev⟩ := hpoly k
  refine ⟨fun i => (k.factorial : F)⁻¹ * p.coeff i, fun x => ?_⟩
  have hfac : (k.factorial : F) * (x.choose k : F) = (x.descFactorial k : F) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose x k).symm
    have h' := congrArg (Nat.cast : ℕ → F) h
    simpa [Nat.cast_mul] using h'
  have hx : (x.choose k : F) = (k.factorial : F)⁻¹ * (x.descFactorial k : F) := by
    rw [← hfac, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rw [hx, ← hev x, Polynomial.eval_eq_sum_range' (by omega : p.natDegree < k + 1), mul_sum]
  exact sum_congr rfl fun i _ => by ring

private lemma natCast_inj_lt {F : Type*} [Field F] {b : ℕ}
    (hch : ringChar F = 0 ∨ b ≤ ringChar F) {a d : ℕ} (ha : a < b) (hd : d < b)
    (heq : (a : F) = (d : F)) : a = d := by
  by_contra hne
  have hsub : ∀ p q : ℕ, p < q → q < b → (p : F) = (q : F) → False := by
    intro p q hpq hqb he
    have hdv := (ringChar.spec F (q - p)).mp
      (by rw [Nat.cast_sub hpq.le, he, sub_self] : ((q - p : ℕ) : F) = 0)
    rcases hch with h0 | hc
    · rw [h0, zero_dvd_iff] at hdv; omega
    · exact absurd (Nat.le_of_dvd (by omega) hdv) (by omega)
  rcases lt_or_gt_of_ne hne with h | h
  · exact hsub a d h hd heq
  · exact hsub d a h ha heq.symm

/-- Key rank bound for `f(ker g)` in `taylor-hilbert-lists.md` (1)-(3) and
`hilbert-slices.md` (1)-(2). `v : Uset → F` is in `V`-coordinates, `g` selects
`V`-weight `< M`, and `f` applies `vToU` and selects `U`-weight `< y`. -/
theorem f_ker_g_rank_le {F : Type*} [Field F] {t m b c y : ℕ}
    (hM_pos : t ≤ m + y) (hMb : m + y - t ≤ b) (hyb : y ≤ b)
    (hyT : y < b - (m + y - t) + y)
    (hch : ringChar F = 0 ∨ 2 * (b - 1) + t + 1 < ringChar F) :
    let M := m + y - t
    let T := b - M + y
    let Uset := triplesCap t b c
    let Fset := triplesCap t y c
    let Vlow := triplesCap t M c
    let f : (↥Uset → F) →ₗ[F] (↥Fset → F) :=
      { toFun := fun v α =>
          (vToU F (∑ β : Uset, C (v β) *
            (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
             X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2))).coeff
            (exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2) α.val.1 α.val.2.1 α.val.2.2)
        map_add' := fun u v => by
          funext α
          let mon (β : ℕ × ℕ × ℕ) : MvPolynomial (Fin 4) F :=
            X 0 ^ (t - β.1 - β.2.1 - β.2.2) * X 1 ^ β.1 * X 2 ^ β.2.1 * X 3 ^ β.2.2
          let e := exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2) α.val.1 α.val.2.1 α.val.2.2
          change (vToU F (∑ β : Uset, C (u β + v β) * mon β.val)).coeff e =
            (vToU F (∑ β : Uset, C (u β) * mon β.val)).coeff e +
            (vToU F (∑ β : Uset, C (v β) * mon β.val)).coeff e
          rw [show (∑ β : Uset, C (u β + v β) * mon β.val) =
              (∑ β : Uset, C (u β) * mon β.val) + (∑ β : Uset, C (v β) * mon β.val) by
                rw [← sum_add_distrib]; exact sum_congr rfl fun β _ => by rw [map_add, add_mul],
            map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        map_smul' := fun s v => by
          funext α
          show (vToU F (∑ β : Uset, C (s * v β) * _)).coeff _ =
            s * (vToU F (∑ β : Uset, C (v β) * _)).coeff _
          have hCs : vToU F (C s) = C s := aeval_C _ _
          rw [← coeff_C_mul, ← hCs, ← map_mul, mul_sum]
          exact congrArg (fun p => (vToU F p).coeff _)
            (sum_congr rfl fun β _ => by rw [map_mul, mul_assoc]) }
    let g : (↥Uset → F) →ₗ[F] (↥Vlow → F) :=
      { toFun := fun v α => if h : α.val ∈ Uset then v ⟨α.val, h⟩ else 0
        map_add' := fun _ _ => by funext α; by_cases h : α.val ∈ Uset <;> simp [h]
        map_smul' := fun _ _ => by funext α; by_cases h : α.val ∈ Uset <;> simp [h] }
    (Module.finrank F (LinearMap.range (f.domRestrict (LinearMap.ker g))) : ℤ) ≤
      (Fset.card : ℤ) - discardedFn t m T c y := by
  classical
  intro M T Uset Fset Vlow f g
  let toPoly : (↥Fset → F) →ₗ[F] MvPolynomial (Fin 4) F :=
    { toFun := fun w => ∑ α : Fset, C (w α) *
        (X 0 ^ (t - α.val.1 - α.val.2.1 - α.val.2.2) *
         X 1 ^ α.val.1 * X 2 ^ α.val.2.1 * X 3 ^ α.val.2.2)
      map_add' := fun _ _ => by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, map_mul, mul_assoc,
          mul_sum, RingHom.id_apply] }
  let proj : MvPolynomial (Fin 3) F →ₗ[F] (↥Fset → F) :=
    LinearMap.pi fun α : Fset => lcoeff F (exp3 α.val.1 α.val.2.1 α.val.2.2)
  let psiL : (↥Fset → F) →ₗ[F] (↥Fset → F) :=
    proj.comp ((psi F).toLinearMap.comp toPoly)
  have hpsiL_inj : Function.Injective psiL := by
    rw [injective_iff_map_eq_zero]
    intro w hw; by_contra hne
    have hsupp : (univ.filter fun α : Fset => w α ≠ 0).Nonempty := by
      by_contra hem; apply hne; funext α
      by_contra hwa; exact hem ⟨α, mem_filter.mpr ⟨mem_univ α, hwa⟩⟩
    obtain ⟨α0, hα0_mem, hα0_min⟩ := exists_min_image
      (univ.filter fun α : Fset => w α ≠ 0)
      (fun α : Fset => α.val.1 + 2 * α.val.2.1 + 3 * α.val.2.2) hsupp
    have hval := congrFun hw α0
    simp only [psiL, LinearMap.comp_apply, proj, LinearMap.pi_apply, lcoeff_apply,
      AlgHom.toLinearMap_apply, toPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
      Pi.zero_apply] at hval
    rw [Finset.sum_eq_single α0] at hval
    · rw [map_mul, show psi F (C (w α0)) = C (w α0) from aeval_C _ _, coeff_C_mul,
        (psi_monomial_lead (F := F) (t - α0.val.1 - α0.val.2.1 - α0.val.2.2)
          α0.val.1 α0.val.2.1 α0.val.2.2).1, mul_one] at hval
      exact (mem_filter.mp hα0_mem).2 hval
    · intro α _ hne_α
      by_cases hwa : w α = 0
      · simp [hwa]
      · have hle := hα0_min α (mem_filter.mpr ⟨mem_univ α, hwa⟩)
        rw [map_mul, show psi F (C (w α)) = C (w α) from aeval_C _ _, coeff_C_mul]
        have hcz : ((psi F) (X 0 ^ (t - α.val.1 - α.val.2.1 - α.val.2.2) *
            X 1 ^ α.val.1 * X 2 ^ α.val.2.1 * X 3 ^ α.val.2.2)).coeff
            (exp3 α0.val.1 α0.val.2.1 α0.val.2.2) = 0 := by
          by_contra hc
          rcases (psi_monomial_lead (F := F)
            (t - α.val.1 - α.val.2.1 - α.val.2.2) α.val.1 α.val.2.1 α.val.2.2).2 _
            (mem_support_iff.mpr hc) with heq | hlt
          · apply hne_α; apply Subtype.ext
            have h0 := congrArg (· 0) heq; have h1 := congrArg (· 1) heq
            have h2 := congrArg (· 2) heq
            simp [exp3_0, exp3_1, exp3_2] at h0 h1 h2
            exact Prod.ext h0.symm (Prod.ext h1.symm h2.symm)
          · simp only [wt3, exp3_0, exp3_1, exp3_2] at hlt; omega
        rw [hcz, mul_zero]
    · intro hc; exact absurd (mem_univ α0) hc
  let Pset : Finset (ℕ × ℕ × ℕ) :=
    (range (t + 1) ×ˢ range (t + 1) ×ˢ range (c + 1)).filter fun p =>
      p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 ≤ t ∧ M ≤ p.1 + p.2.1 + p.2.2 ∧ p.1 + p.2.1 + p.2.2 < b
  let embP : ℕ × ℕ × ℕ → (Fin 3 → F) := fun p i =>
    match i with | 0 => (p.1 : F) | 1 => (p.2.1 : F) | 2 => (p.2.2 : F)
  let P : Finset (Fin 3 → F) := Pset.image embP
  let evSpan := Submodule.span F
    ((fun x : ℕ × ℕ × ℕ => fun p : P =>
      p.val 0 ^ x.1 * p.val 1 ^ x.2.1 * p.val 2 ^ x.2.2) '' (Fset : Set (ℕ × ℕ × ℕ)))
  have hfac_ne : ∀ k : ℕ, k < b → (k.factorial : F) ≠ 0 := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      refine mul_ne_zero (fun hc => ?_) (ih (by omega))
      have hd := (ringChar.spec F (k + 1)).mp hc
      rcases hch with h0 | hlt
      · rw [h0, zero_dvd_iff] at hd; omega
      · exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hle_ev : Module.finrank F (LinearMap.range (f.domRestrict (LinearMap.ker g))) ≤
      Module.finrank F evSpan := by
    have hinj_eq : Module.finrank F (LinearMap.range (f.domRestrict (LinearMap.ker g))) =
        Module.finrank F (LinearMap.range (psiL.comp (f.domRestrict (LinearMap.ker g)))) := by
      let S := LinearMap.range (f.domRestrict (LinearMap.ker g))
      have heq_r : LinearMap.range (psiL.comp (f.domRestrict (LinearMap.ker g))) =
          LinearMap.range (psiL.domRestrict S) := by
        ext x; simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearMap.domRestrict_apply,
          S]
        constructor
        · rintro ⟨a, rfl⟩; exact ⟨⟨_, ⟨a, rfl⟩⟩, rfl⟩
        · rintro ⟨⟨_, ⟨a, rfl⟩⟩, rfl⟩; exact ⟨a, rfl⟩
      rw [heq_r]
      exact (LinearEquiv.ofInjective (psiL.domRestrict S) fun a b hab =>
        Subtype.ext (hpsiL_inj hab)).finrank_eq
    rw [hinj_eq]
    let binomVec : P → (↥Fset → F) := fun p α =>
      let t3 := Classical.choose (mem_image.mp p.property)
      (-1 : F) ^ (α.val.1 + α.val.2.2) *
        (t3.1.choose α.val.1 : F) * (t3.2.1.choose α.val.2.1 : F) * (t3.2.2.choose α.val.2.2 : F)
    let evVec : (ℕ × ℕ × ℕ) → (P → F) := fun x p =>
      p.val 0 ^ x.1 * p.val 1 ^ x.2.1 * p.val 2 ^ x.2.2
    let Mmap : (P → F) →ₗ[F] (↥Fset → F) :=
      { toFun := fun fn α => ∑ p : P, fn p * binomVec p α
        map_add' := fun _ _ => by funext α; simp [add_mul, sum_add_distrib]
        map_smul' := fun _ _ => by funext α; simp [mul_assoc, ← mul_sum] }
    have hsub_M : LinearMap.range (psiL.comp (f.domRestrict (LinearMap.ker g))) ≤
        LinearMap.range Mmap := by
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      have hker : ∀ α (hα : α ∈ Uset), α.1 + 2 * α.2.1 + 3 * α.2.2 < M → v ⟨α, hα⟩ = 0 := by
        intro α hα hlt
        have hm : α ∈ Vlow := by
          have := mem_triplesCap_iff.mp hα
          exact mem_triplesCap_iff.mpr ⟨this.1, hlt, this.2.2⟩
        have h0 := congrFun (LinearMap.mem_ker.mp hv) ⟨α, hm⟩
        simpa [g, hα] using h0
      let Vpoly : MvPolynomial (Fin 4) F := ∑ β : Uset, C (v β) *
        (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
         X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2)
      let Upoly : MvPolynomial (Fin 4) F := vToU F Vpoly
      have hU_supp : ∀ μ ∈ Upoly.support, deg4 μ = t ∧ wt4 μ < b ∧ μ 3 ≤ c :=
        vToU_support_bound fun μ hμ => by
          obtain ⟨β, _, hβ⟩ := mem_biUnion.mp (support_sum hμ)
          rw [monomial4_eq] at hβ
          have heq := mem_singleton.mp (support_monomial_subset hβ)
          subst heq
          have hb' := mem_triplesCap_iff.mp β.property
          simp only [deg4, wt4, exp4_apply]; exact ⟨by omega, by omega, by omega⟩
      have htoPoly : toPoly (f v) =
          ∑ μ ∈ Upoly.support.filter (fun μ => wt4 μ < y), monomial μ (Upoly.coeff μ) := by
        have hsum1 : toPoly (f v) =
            ∑ α ∈ Fset, monomial (exp4 (t - α.1 - α.2.1 - α.2.2) α.1 α.2.1 α.2.2)
              (Upoly.coeff (exp4 (t - α.1 - α.2.1 - α.2.2) α.1 α.2.1 α.2.2)) := by
          dsimp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk, f]
          rw [← Finset.sum_coe_sort Fset]
          exact sum_congr rfl fun α _ => monomial4_eq F _ _ _ _ _
        rw [hsum1]
        refine Finset.sum_bij_ne_zero (fun α _ _ =>
          exp4 (t - α.1 - α.2.1 - α.2.2) α.1 α.2.1 α.2.2) ?_ ?_ ?_ ?_
        · intro α hα hne
          have hm0 : Upoly.coeff (exp4 (t - α.1 - α.2.1 - α.2.2) α.1 α.2.1 α.2.2) ≠ 0 :=
            fun h0 => hne (by simp [h0])
          have hα' := mem_triplesCap_iff.mp hα
          exact mem_filter.mpr ⟨mem_support_iff.mpr hm0,
            by simp only [wt4, exp4_apply]; exact hα'.2.1⟩
        · intro α1 _ _ α2 _ _ he
          have h1 := congrArg (· 1) he; have h2 := congrArg (· 2) he
          have h3 := congrArg (· 3) he
          simp [exp4_apply] at h1 h2 h3; exact Prod.ext h1 (Prod.ext h2 h3)
        · intro μ hμ hne
          have ⟨hms, hmw⟩ := mem_filter.mp hμ
          have hmb := hU_supp μ hms
          have hαm : (μ 1, μ 2, μ 3) ∈ Fset := by
            have hd := hmb.1; have hc := hmb.2.2
            simp only [deg4, wt4] at hd hmw
            exact mem_triplesCap_iff.mpr ⟨by dsimp only; omega, hmw, hc⟩
          have heq_m : exp4 (t - μ 1 - μ 2 - μ 3) (μ 1) (μ 2) (μ 3) = μ := by
            have := hmb.1; dsimp [deg4] at this
            rw [show t - μ 1 - μ 2 - μ 3 = μ 0 by omega]; exact exp4_eq_self μ
          exact ⟨(μ 1, μ 2, μ 3), hαm, by rwa [heq_m], heq_m⟩
        · intro _ _ _; rfl
      have hpsi_eq : psiL (f v) = proj (psi F Upoly) := by
        funext α
        have hlhs : psiL (f v) α =
            ((psi F) (∑ μ ∈ Upoly.support.filter (fun μ => wt4 μ < y),
              monomial μ (Upoly.coeff μ))).coeff (exp3 α.val.1 α.val.2.1 α.val.2.2) := by
          simp only [psiL, LinearMap.comp_apply, AlgHom.toLinearMap_apply, proj,
            LinearMap.pi_apply, lcoeff_apply, htoPoly]
        rw [hlhs]
        change _ = ((psi F) Upoly).coeff (exp3 α.val.1 α.val.2.1 α.val.2.2)
        have htail : ∀ μ ∈ Upoly.support, ¬ wt4 μ < y →
            ((psi F) (monomial μ (Upoly.coeff μ))).coeff
              (exp3 α.val.1 α.val.2.1 α.val.2.2) = 0 := by
          intro μ _ hge
          have hmeq : monomial μ (Upoly.coeff μ) =
              C (Upoly.coeff μ) * (X 0 ^ μ 0 * X 1 ^ μ 1 * X 2 ^ μ 2 * X 3 ^ μ 3) := by
            simpa [exp4_eq_self] using (monomial4_eq F (μ 0) (μ 1) (μ 2) (μ 3) (Upoly.coeff μ)).symm
          rw [hmeq, map_mul, show psi F (C _) = C _ from aeval_C _ _, coeff_C_mul]
          have hcz : ((psi F) (X 0 ^ μ 0 * X 1 ^ μ 1 * X 2 ^ μ 2 * X 3 ^ μ 3)).coeff
              (exp3 α.val.1 α.val.2.1 α.val.2.2) = 0 := by
            by_contra hc
            have hwt := (mem_triplesCap_iff.mp α.property).2.1
            rcases (psi_monomial_lead (F := F) (μ 0) (μ 1) (μ 2) (μ 3)).2 _
              (mem_support_iff.mpr hc) with heq | hlt
            · have h0 := congrArg (· 0) heq; have h1 := congrArg (· 1) heq
              have h2 := congrArg (· 2) heq
              simp [exp3_0, exp3_1, exp3_2] at h0 h1 h2; dsimp [wt4] at hge; omega
            · simp only [wt3, exp3_0, exp3_1, exp3_2] at hlt; dsimp [wt4] at hge; omega
          rw [hcz, mul_zero]
        have hsplit : Upoly =
            ∑ μ ∈ Upoly.support.filter (fun μ => wt4 μ < y), monomial μ (Upoly.coeff μ) +
            ∑ μ ∈ Upoly.support.filter (fun μ => ¬ wt4 μ < y), monomial μ (Upoly.coeff μ) := by
          rw [sum_filter_add_sum_filter_not]; exact Upoly.as_sum
        conv_rhs => rw [hsplit]
        rw [map_add, map_sum, map_sum, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, coeff_sum, coeff_sum]
        have hz_tail : ∑ μ ∈ Upoly.support.filter (fun μ => ¬ wt4 μ < y),
            ((psi F) (monomial μ (Upoly.coeff μ))).coeff
              (exp3 α.val.1 α.val.2.1 α.val.2.2) = 0 :=
          sum_eq_zero fun μ hμ => htail μ (mem_filter.mp hμ).1 (mem_filter.mp hμ).2
        rw [hz_tail, add_zero]
      refine ⟨fun p =>
        let t3 := Classical.choose (mem_image.mp p.property)
        ∑ β : Uset,
          if (β.val.1 + β.val.2.1 + β.val.2.2, β.val.2.1 + β.val.2.2, β.val.2.2) = t3
          then v β else 0, ?_⟩
      funext α
      change Mmap _ α = psiL (f v) α
      rw [hpsi_eq]
      have hV_eq : proj (psi F Upoly) α =
          ∑ β : Uset, v β * ((-1 : F) ^ (α.val.1 + α.val.2.2) *
            ((β.val.1 + β.val.2.1 + β.val.2.2).choose α.val.1 : F) *
            ((β.val.2.1 + β.val.2.2).choose α.val.2.1 : F) *
            (β.val.2.2.choose α.val.2.2 : F)) := by
        have hmul : ∀ (a : F) (q : MvPolynomial (Fin 4) F),
            psi F (vToU F (C a * q)) = C a * psi F (vToU F q) := fun a q => by
          rw [map_mul, map_mul, show psi F (vToU F (C a)) = C a by simp [psi, vToU]]
        simp only [proj, LinearMap.pi_apply, lcoeff_apply, Upoly, Vpoly, map_sum,
          hmul, coeff_C_mul, psi_vToU_monomial, coeff_prod_binom]

      have hmap_eq : ∀ β : Uset, v β ≠ 0 →
          (β.val.1 + β.val.2.1 + β.val.2.2, β.val.2.1 + β.val.2.2, β.val.2.2) ∈ Pset := by
        intro β hne
        have hβ := mem_triplesCap_iff.mp β.property
        have hge : M ≤ β.val.1 + 2 * β.val.2.1 + 3 * β.val.2.2 := by
          by_contra hlt; exact hne (hker β.val β.property (not_le.mp hlt))
        simp only [Pset, mem_filter, mem_product, mem_range]
        exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega⟩
      have hch_b : ringChar F = 0 ∨ b ≤ ringChar F :=
        hch.imp_right fun hc => by omega
      have hP_inj : ∀ s1 ∈ Pset, ∀ s2 ∈ Pset, embP s1 = embP s2 → s1 = s2 := by
        intro s1 hs1 s2 hs2 he
        simp only [Pset, mem_filter, mem_product, mem_range] at hs1 hs2
        have e0 := congrFun he 0; have e1 := congrFun he 1; have e2 := congrFun he 2
        dsimp [embP] at e0 e1 e2
        exact Prod.ext (natCast_inj_lt hch_b (by omega) (by omega) e0)
          (Prod.ext (natCast_inj_lt hch_b (by omega) (by omega) e1)
            (natCast_inj_lt hch_b (by omega) (by omega) e2))
      dsimp only [Mmap, LinearMap.coe_mk, AddHom.coe_mk, binomVec]
      rw [hV_eq]
      symm
      rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun β : Uset => v β ≠ 0)]
      have hz0 : ∑ β ∈ univ.filter (fun β : Uset => ¬ v β ≠ 0),
          v β * ((-1 : F) ^ (α.val.1 + α.val.2.2) *
            ((β.val.1 + β.val.2.1 + β.val.2.2).choose α.val.1 : F) *
            ((β.val.2.1 + β.val.2.2).choose α.val.2.1 : F) *
            (β.val.2.2.choose α.val.2.2 : F)) = 0 :=
        sum_eq_zero fun β hβ => by have := (mem_filter.mp hβ).2; push Not at this; simp [this]
      rw [hz0, add_zero]
      rw [← sum_fiberwise_of_maps_to (s := univ.filter fun β : Uset => v β ≠ 0) (t := P)
        (g := fun β : Uset => embP (β.val.1 + β.val.2.1 + β.val.2.2,
          β.val.2.1 + β.val.2.2, β.val.2.2))
        (fun β hβ => mem_image_of_mem embP (hmap_eq β (mem_filter.mp hβ).2))]
      rw [← Finset.sum_coe_sort P]
      refine sum_congr rfl fun p _ => ?_
      set t3 := Classical.choose (mem_image.mp p.property)
      have ht3_spec := Classical.choose_spec (mem_image.mp p.property)
      rw [sum_mul, ← sum_filter_add_sum_filter_not (s := univ) (p := fun β : Uset => v β ≠ 0)]
      have hz1 : ∑ β ∈ univ.filter (fun β : Uset => ¬ v β ≠ 0),
          (if (β.val.1 + β.val.2.1 + β.val.2.2, β.val.2.1 + β.val.2.2, β.val.2.2) = t3
            then v β else 0) * binomVec p α = 0 :=
        sum_eq_zero fun β hβ => by
          have := (mem_filter.mp hβ).2; push Not at this; simp [this]
      rw [hz1, add_zero]
      simp_rw [ite_mul, zero_mul]
      rw [← sum_filter]
      refine sum_congr ?_ fun β hβ => by
        have ht := (mem_filter.mp hβ).2
        have h1 : β.val.1 + β.val.2.1 + β.val.2.2 = t3.1 := congrArg Prod.fst ht
        have h2 : β.val.2.1 + β.val.2.2 = t3.2.1 := congrArg (fun q => q.2.1) ht
        have h3 : β.val.2.2 = t3.2.2 := congrArg (fun q => q.2.2) ht
        rw [h1, h2, h3]
      ext β; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hne, hemb⟩
        exact ⟨hne, hP_inj _ (hmap_eq β hne) t3 ht3_spec.1 (hemb.trans ht3_spec.2.symm)⟩
      · rintro ⟨hne, ht⟩; exact ⟨hne, by rw [ht, ht3_spec.2]⟩
    have hM_le : Module.finrank F (LinearMap.range Mmap) ≤ Module.finrank F evSpan := by
      have hcol : ∀ α : Fset, ∃ cs : ↥Fset → F,
          ∀ p : P, binomVec p α = ∑ γ : Fset, cs γ * evVec γ.val p := by
        intro ⟨⟨i, j, r⟩, hα⟩
        have hα' := mem_triplesCap_iff.mp hα
        dsimp only at hα'
        obtain ⟨c1, hc1⟩ := choose_cast_in_span i (hfac_ne i (by omega))
        obtain ⟨c2, hc2⟩ := choose_cast_in_span j (hfac_ne j (by omega))
        obtain ⟨c3, hc3⟩ := choose_cast_in_span r (hfac_ne r (by omega))
        let coeffFn : ↥Fset → F := fun γ =>
          if γ.val.1 ≤ i ∧ γ.val.2.1 ≤ j ∧ γ.val.2.2 ≤ r then
            (-1 : F) ^ (i + r) * c1 γ.val.1 * c2 γ.val.2.1 * c3 γ.val.2.2
          else 0
        refine ⟨coeffFn, fun p => ?_⟩
        set t3 := Classical.choose (mem_image.mp p.property)
        have ht3_eq : embP t3 = p.val := (Classical.choose_spec (mem_image.mp p.property)).2
        have hp0 : p.val 0 = (t3.1 : F) := by rw [← ht3_eq]
        have hp1 : p.val 1 = (t3.2.1 : F) := by rw [← ht3_eq]
        have hp2 : p.val 2 = (t3.2.2 : F) := by rw [← ht3_eq]
        change (-1 : F) ^ (i + r) * (t3.1.choose i : F) * (t3.2.1.choose j : F) *
            (t3.2.2.choose r : F) = _
        rw [hc1, hc2, hc3]; simp only [mul_sum, sum_mul]
        let box := range (i + 1) ×ˢ range (j + 1) ×ˢ range (r + 1)
        have hbox : (∑ d ∈ range (r + 1), ∑ b' ∈ range (j + 1), ∑ a ∈ range (i + 1),
            (-1 : F) ^ (i + r) * (c1 a * (t3.1 : F) ^ a) *
              (c2 b' * (t3.2.1 : F) ^ b') * (c3 d * (t3.2.2 : F) ^ d)) =
            ∑ γ ∈ box, (-1 : F) ^ (i + r) * c1 γ.1 * c2 γ.2.1 * c3 γ.2.2 *
              ((t3.1 : F) ^ γ.1 * (t3.2.1 : F) ^ γ.2.1 * (t3.2.2 : F) ^ γ.2.2) := by
          rw [show ∑ γ ∈ box, (-1 : F) ^ (i + r) * c1 γ.1 * c2 γ.2.1 * c3 γ.2.2 *
                ((t3.1 : F) ^ γ.1 * (t3.2.1 : F) ^ γ.2.1 * (t3.2.2 : F) ^ γ.2.2) =
              ∑ a ∈ range (i + 1), ∑ b' ∈ range (j + 1), ∑ d ∈ range (r + 1),
                (-1 : F) ^ (i + r) * (c1 a * (t3.1 : F) ^ a) *
                  (c2 b' * (t3.2.1 : F) ^ b') * (c3 d * (t3.2.2 : F) ^ d) by
            dsimp only [box]
            rw [sum_product]
            refine sum_congr rfl fun a _ => ?_
            rw [sum_product]
            refine sum_congr rfl fun b' _ => sum_congr rfl fun d _ => by ring]
          conv_lhs => enter [2, a]; rw [sum_comm]
          rw [sum_comm]
          conv_lhs => enter [2, d]; rw [sum_comm]
        rw [show (∑ d ∈ range (r + 1), ∑ b' ∈ range (j + 1), ∑ a ∈ range (i + 1),
            (-1 : F) ^ (i + r) * (c1 a * (t3.1 : F) ^ a) *
              (c2 b' * (t3.2.1 : F) ^ b') * (c3 d * (t3.2.2 : F) ^ d)) = _ from hbox]
        have hsub_box : box ⊆ Fset := fun ⟨a, b', d⟩ hab => by
          simp only [box, mem_product, mem_range] at hab
          exact mem_triplesCap_iff.mpr ⟨by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega⟩
        have heq_f : Fset.filter (fun γ => γ.1 ≤ i ∧ γ.2.1 ≤ j ∧ γ.2.2 ≤ r) = box := by
          ext ⟨a, b', d⟩; simp only [mem_filter, box, mem_product, mem_range]
          exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨by omega, by omega, by omega⟩,
            fun ⟨h1, h2, h3⟩ => ⟨hsub_box (by
              simp only [box, mem_product, mem_range]; exact ⟨h1, h2, h3⟩),
              by omega, by omega, by omega⟩⟩
        have hbox_eq : ∑ γ ∈ box,
            (if γ.1 ≤ i ∧ γ.2.1 ≤ j ∧ γ.2.2 ≤ r then
              (-1 : F) ^ (i + r) * c1 γ.1 * c2 γ.2.1 * c3 γ.2.2 else 0) *
              evVec γ p =
            ∑ γ ∈ box, (-1 : F) ^ (i + r) * c1 γ.1 * c2 γ.2.1 * c3 γ.2.2 *
              ((t3.1 : F) ^ γ.1 * (t3.2.1 : F) ^ γ.2.1 * (t3.2.2 : F) ^ γ.2.2) :=
          sum_congr rfl fun γ hγ => by
            simp only [box, mem_product, mem_range] at hγ
            simp [evVec, hp0, hp1, hp2, show γ.1 ≤ i ∧ γ.2.1 ≤ j ∧ γ.2.2 ≤ r by omega]
        rw [show ∑ γ : Fset, coeffFn γ * evVec γ.val p =
            ∑ γ ∈ Fset, (if γ.1 ≤ i ∧ γ.2.1 ≤ j ∧ γ.2.2 ≤ r then
              (-1 : F) ^ (i + r) * c1 γ.1 * c2 γ.2.1 * c3 γ.2.2 else 0) * evVec γ p from
          Finset.sum_coe_sort Fset (fun γ => (if γ.1 ≤ i ∧ γ.2.1 ≤ j ∧ γ.2.2 ≤ r then
            (-1 : F) ^ (i + r) * c1 γ.1 * c2 γ.2.1 * c3 γ.2.2 else 0) * evVec γ p)]
        have hz2 : ∑ γ ∈ Fset.filter (fun γ => ¬ (γ.1 ≤ i ∧ γ.2.1 ≤ j ∧ γ.2.2 ≤ r)),
            (if γ.1 ≤ i ∧ γ.2.1 ≤ j ∧ γ.2.2 ≤ r then
              (-1 : F) ^ (i + r) * c1 γ.1 * c2 γ.2.1 * c3 γ.2.2 else 0) * evVec γ p = 0 :=
          sum_eq_zero fun γ hγ => by rw [ite_eq_right (mem_filter.mp hγ).2, zero_mul]
        rw [← sum_filter_add_sum_filter_not Fset (fun γ => γ.1 ≤ i ∧ γ.2.1 ≤ j ∧ γ.2.2 ≤ r),
          hz2, add_zero, heq_f, hbox_eq, ← hbox]
      choose Cmat hCmat using hcol
      let evDual : (P → F) →ₗ[F] (↥Fset → F) :=
        { toFun := fun fn γ => ∑ p : P, fn p * evVec γ.val p
          map_add' := fun _ _ => by funext γ; simp [add_mul, sum_add_distrib]
          map_smul' := fun _ _ => by funext γ; simp [mul_assoc, ← mul_sum] }
      let Cmap : (↥Fset → F) →ₗ[F] (↥Fset → F) :=
        { toFun := fun w α => ∑ γ : Fset, Cmat α γ * w γ
          map_add' := fun _ _ => by funext α; simp [mul_add, sum_add_distrib]
          map_smul' := fun _ _ => by funext α; simp [mul_left_comm, ← mul_sum] }
      have hMeq : Mmap = Cmap.comp evDual := by
        apply LinearMap.ext; intro fn; funext α
        change ∑ p : P, fn p * binomVec p α = ∑ γ : Fset, Cmat α γ * (∑ p : P, fn p * evVec γ.val p)
        simp_rw [hCmat α, Finset.mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun γ _ => sum_congr rfl fun p _ => by ring
      let evMat : Matrix ↥Fset P F := Matrix.of fun γ p => evVec γ.val p
      have hevDual_eq : Module.finrank F (LinearMap.range evDual) = evMat.rank := by
        change Module.finrank F (LinearMap.range evDual) =
          Module.finrank F (LinearMap.range evMat.mulVecLin)
        have : LinearMap.range evDual = LinearMap.range evMat.mulVecLin := by
          ext w; simp only [LinearMap.mem_range, evDual, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.mulVecLin_apply, evMat]
          constructor <;>
            (rintro ⟨fn, rfl⟩; exact ⟨fn, funext fun γ => sum_congr rfl fun p _ => mul_comm _ _⟩)
        rw [this]
      have hevSpan_eq : Module.finrank F evSpan = evMat.rank := by
        rw [← Matrix.rank_transpose evMat]
        change Module.finrank F evSpan =
          Module.finrank F (LinearMap.range evMat.transpose.mulVecLin)
        have : evSpan = LinearMap.range evMat.transpose.mulVecLin := by
          ext fn; constructor
          · intro hfn
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hfn
            · rintro _ ⟨x, hx, rfl⟩
              refine ⟨fun γ => if γ.val = x then 1 else 0, funext fun p => ?_⟩
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                evMat, Matrix.of_apply]
              rw [sum_eq_single ⟨x, hx⟩]
              · simp [evVec]
              · intro γ _ hne; simp [show γ.val ≠ x from fun h => hne (Subtype.ext h)]
              · intro hc; exact absurd (mem_univ _) hc
            · exact ⟨0, by simp⟩
            · rintro _ _ _ _ ⟨w1, rfl⟩ ⟨w2, rfl⟩; exact ⟨w1 + w2, by simp [map_add]⟩
            · rintro s _ _ ⟨w, rfl⟩; exact ⟨s • w, by simp [map_smul]⟩
          · rintro ⟨w, rfl⟩
            have : evMat.transpose.mulVecLin w = ∑ γ : Fset, w γ • evVec γ.val := by
              funext p
              simp [Matrix.mulVec, dotProduct,
                evMat, Matrix.of_apply, evVec, Finset.sum_apply, mul_comm]
            rw [this]
            exact Submodule.sum_mem _ fun γ _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ.val, γ.property, rfl⟩)
        rw [this]
      calc Module.finrank F (LinearMap.range Mmap)
          ≤ Module.finrank F (LinearMap.range evDual) := by
              rw [hMeq, LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
        _ = evMat.rank := hevDual_eq
        _ = Module.finrank F evSpan := hevSpan_eq.symm
    exact (Submodule.finrank_mono hsub_M).trans hM_le
  have hBsub : badSet t m T c y ⊆ Fset := filter_subset _ _
  have hcard_ev : Module.finrank F evSpan ≤ Fset.card - (badSet t m T c y).card :=
    eval_rank_le_sub_card hBsub fun x hx => badSet_has_relation hM_pos hMb hch x hx
  have hdisc := discardedFn_card_le t m T c y hyT
  have hBT_le : (badSet t m T c y).card ≤ Fset.card := card_le_card hBsub
  omega

/-! ### Part 3: Full origin rank bound and `segsValid` endpoint checker -/

private def readout (F : Type*) [Field F] (m : ℕ) :
    LocalPolynomial F 3 →+ (LowContactIndex 3 m → F) :=
  (LinearMap.pi fun i : LowContactIndex 3 m =>
    lcoeff F (normalizeLocalExponent 3 i.val)).toAddMonoidHom

private lemma readout_kills_pow {F : Type*} [Field F] (m : ℕ) (P : LocalPolynomial F 3)
    (h : (X (localT 3) : LocalPolynomial F 3) ^ m ∣ P) : readout F m P = 0 := by
  obtain ⟨Q, rfl⟩ := h
  funext i
  change ((X (localT 3)) ^ m * Q).coeff (normalizeLocalExponent 3 i.val) = 0
  rw [MvPolynomial.X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right]
  rw [Finsupp.single_le_iff, normalizeLocalExponent_T_eq_contact]
  exact not_le.mpr i.property

private lemma readout_norm {F : Type*} [Field F] (m : ℕ) (P : DifferentialPolynomial F 3) :
    readout F m (normalizedLocalSubstitution 3 (0 : F) 0 P) =
      localConstraintCoordinatesAt m (0 : F) 0 P := by
  rw [normalizedLocalSubstitution_eq_normalize_comp_unscaled, AlgHom.comp_apply]
  funext i
  let Q := unscaledLocalSubstitution 3 (0 : F) 0 P
  change (normalizeError 3 Q).coeff (normalizeLocalExponent 3 i.val) = Q.coeff i.val
  rw [Q.as_sum, map_sum, coeff_sum, coeff_sum]
  exact sum_congr rfl fun j _ => by
    simp only [normalizeError_monomial, coeff_monomial,
      (normalizeLocalExponent_injective 3).eq_iff]

/-- Single `(t, y)` block rank bounds: column bound, raw row bound, and `swap_rank` bound. -/
private lemma block_rank_bounds {F : Type*} [Field F] {t m b c B : ℕ} (y : ℤ)
    (hb : b ≤ (B + t) / 3 + 1)
    (hch : ringChar F = 0 ∨ 2 * (b - 1) + t + 1 < ringChar F) :
    let cols := (triplesTilt t b c B).filter fun x => y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)
    let colPoly (x : ℕ × ℕ × ℕ) : DifferentialPolynomial F 3 :=
      monomial (Finsupp.single none ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
        Finsupp.single (some 0) (t - x.1 - x.2.1 - x.2.2) +
        Finsupp.single (some 1) x.1 + Finsupp.single (some 2) x.2.1 +
        Finsupp.single (some 3) x.2.2) (1 : F)
    let blockImg := Submodule.span F
      ((fun x => readout F m (normalizedLocalSubstitution 3 (0 : F) 0 (colPoly x))) ''
        (cols : Set (ℕ × ℕ × ℕ)))
    let M : ℕ := (m + y - t).toNat
    (Module.finrank F blockImg : ℤ) ≤
      (cappedFn Fz t b c - lossFn b c B) -
        (if 0 ≤ y then
          cappedFn Fz t ((min b y.toNat : ℕ) : ℤ) c - lossFn (min b y.toNat) c B else 0) ∧
    (Module.finrank F blockImg : ℤ) ≤
      (if m + y - t ≤ 0 then 0 else
        cappedFn Fz t ((min b M : ℕ) : ℤ) c - lossFn (min b M) c B) ∧
    (∀ yn : ℕ, y = (yn : ℤ) → t ≤ m + yn → m + yn - t ≤ b → yn < b →
      yn < b - (m + yn - t) + yn →
      (Module.finrank F blockImg : ℤ) ≤
        (cappedFn Fz t (m + yn - t) c - lossFn (m + yn - t) c B) +
          lossFn yn c B - discardedFn t m ((b - (m + yn - t) + yn : ℕ) : ℤ) c yn) := by
  classical
  intro cols colPoly blockImg M
  let Tvar : LocalPolynomial F 3 := X (localT 3)
  let Ivar : LocalPolynomial F 3 := X (localY 0)
  let Jvar : LocalPolynomial F 3 := X (localY 1)
  let Kvar : LocalPolynomial F 3 := X (localY 2)
  let Evar : LocalPolynomial F 3 := X (localE 3)
  let V0 : LocalPolynomial F 3 := Ivar - Tvar * Jvar + Tvar ^ 2 * Kvar + Tvar ^ 3 * Evar
  let V1 : LocalPolynomial F 3 := -Jvar + Tvar * Kvar + Tvar ^ 2 * Evar
  let V2 : LocalPolynomial F 3 := Kvar + Tvar * Evar
  let V3 : LocalPolynomial F 3 := Evar
  let embedV : MvPolynomial (Fin 4) F →ₐ[F] LocalPolynomial F 3 := aeval ![V0, V1, V2, V3]
  let evT : MvPolynomial (Fin 4) F →ₐ[F] LocalPolynomial F 3 :=
    aeval ![V0, Tvar * V1, Tvar ^ 2 * V2, Tvar ^ 3 * V3]
  let Etilt := triplesTilt t b c B
  let Mb := min b M
  let yb := if 0 ≤ y then min b y.toNat else 0
  let VlowT := triplesTilt t Mb c B
  let Ftilt := triplesTilt t yb c B
  have hsub_X : normalizedLocalSubstitution 3 (0 : F) 0 (X none) = Tvar := by simp [Tvar]
  have hsub_Y0 : normalizedLocalSubstitution 3 (0 : F) 0 (X (some 0)) = Tvar * V0 := by
    rw [normalizedLocalSubstitution_Y_zero]
    norm_num [localCorrection, Fin.sum_univ_three, Tvar, Ivar, Jvar, Kvar, Evar, V0]; ring
  have hsub_Y1 : normalizedLocalSubstitution 3 (0 : F) 0 (X (some 1)) = V0 - Tvar * V1 := by
    change normalizedLocalSubstitution 3 (0 : F) 0 (X (some (Fin.succ 0))) = _
    rw [normalizedLocalSubstitution_Y_succ]
    simp only [Tvar, Ivar, Jvar, Kvar, Evar, V0, V1]; ring
  have hsub_Y2 : normalizedLocalSubstitution 3 (0 : F) 0 (X (some 2)) = Tvar * V2 - V1 := by
    change normalizedLocalSubstitution 3 (0 : F) 0 (X (some (Fin.succ 1))) = _
    rw [normalizedLocalSubstitution_Y_succ]
    simp only [Tvar, Jvar, Kvar, Evar, V1, V2]; ring
  have hsub_Y3 : normalizedLocalSubstitution 3 (0 : F) 0 (X (some 3)) = V2 - Tvar * V3 := by
    change normalizedLocalSubstitution 3 (0 : F) 0 (X (some (Fin.succ 2))) = _
    rw [normalizedLocalSubstitution_Y_succ]
    simp only [Tvar, Kvar, Evar, V2, V3]; ring
  -- Define the linear maps `fT, gT` on `Etilt → F`.
  let φ : (↥VlowT → F) →ₗ[F] (LowContactIndex 3 m → F) :=
    { toFun := fun w => ∑ α : VlowT, w α •
        readout F m (Tvar ^ (t + wt4 (exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2)
          α.val.1 α.val.2.1 α.val.2.2) - y).toNat *
          embedV (monomial (exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2)
            α.val.1 α.val.2.1 α.val.2.2) 1))
      map_add' := fun _ _ => by simp [add_smul, sum_add_distrib]
      map_smul' := fun _ _ => by simp [smul_smul, smul_sum] }
  let gT : (↥Etilt → F) →ₗ[F] (↥VlowT → F) :=
    { toFun := fun v α => if h : α.val ∈ Etilt then v ⟨α.val, h⟩ else 0
      map_add' := fun _ _ => by funext α; by_cases h : α.val ∈ Etilt <;> simp [h]
      map_smul' := fun _ _ => by funext α; by_cases h : α.val ∈ Etilt <;> simp [h] }
  let fT : (↥Etilt → F) →ₗ[F] (↥Ftilt → F) :=
    { toFun := fun v α =>
        (vToU F (∑ β : Etilt, C (v β) *
          (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
           X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2))).coeff
          (exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2) α.val.1 α.val.2.1 α.val.2.2)
      map_add' := fun u v => by
        funext α
        let mon (β : ℕ × ℕ × ℕ) : MvPolynomial (Fin 4) F :=
          X 0 ^ (t - β.1 - β.2.1 - β.2.2) * X 1 ^ β.1 * X 2 ^ β.2.1 * X 3 ^ β.2.2
        let e := exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2) α.val.1 α.val.2.1 α.val.2.2
        change (vToU F (∑ β : Etilt, C (u β + v β) * mon β.val)).coeff e =
          (vToU F (∑ β : Etilt, C (u β) * mon β.val)).coeff e +
          (vToU F (∑ β : Etilt, C (v β) * mon β.val)).coeff e
        rw [show (∑ β : Etilt, C (u β + v β) * mon β.val) =
            (∑ β : Etilt, C (u β) * mon β.val) + (∑ β : Etilt, C (v β) * mon β.val) by
              rw [← sum_add_distrib]; exact sum_congr rfl fun β _ => by rw [map_add, add_mul],
          map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      map_smul' := fun s v => by
        funext α
        show (vToU F (∑ β : Etilt, C (s * v β) * _)).coeff _ =
          s * (vToU F (∑ β : Etilt, C (v β) * _)).coeff _
        have hCs : vToU F (C s) = C s := aeval_C _ _
        rw [← coeff_C_mul, ← hCs, ← map_mul, mul_sum]
        exact congrArg (fun p => (vToU F p).coeff _)
          (sum_congr rfl fun β _ => by rw [map_mul, mul_assoc]) }
  -- `gT` is surjective (since `VlowT ⊆ Etilt`), `fT` is surjective (via `uToV`).
  have hgT_surj : Function.Surjective gT := fun w =>
    ⟨fun β => if h : β.val ∈ VlowT then w ⟨β.val, h⟩ else 0, by
      funext α
      have hmem : α.val ∈ Etilt := by
        have h := mem_triplesTilt_iff.mp α.property
        exact mem_triplesTilt_iff.mpr
          ⟨h.1, lt_of_lt_of_le h.2.1 (min_le_left _ _), h.2.2.1, h.2.2.2⟩
      simp [gT, hmem, α.property]⟩
  have hfT_surj : Function.Surjective fT := by
    intro w
    let pw : MvPolynomial (Fin 4) F := ∑ α : Ftilt, C (w α) *
      (X 0 ^ (t - α.val.1 - α.val.2.1 - α.val.2.2) *
       X 1 ^ α.val.1 * X 2 ^ α.val.2.1 * X 3 ^ α.val.2.2)
    let pv : MvPolynomial (Fin 4) F := uToV F pw
    have hpv_supp : ∀ μ ∈ pv.support, deg4 μ = t ∧ wt4 μ < b ∧ μ 3 ≤ c ∧ tilt4 μ ≤ B :=
      uToV_tilt_bound fun μ hμ => by
        obtain ⟨α, _, hα⟩ := mem_biUnion.mp (support_sum hμ)
        rw [monomial4_eq] at hα
        rw [mem_singleton.mp (support_monomial_subset hα)]
        have ha := mem_triplesTilt_iff.mp α.property
        have hyb_le : yb ≤ b := by dsimp [yb]; split_ifs <;> omega
        simp only [deg4, wt4, tilt4, exp4_apply]; exact ⟨by omega, by omega, by omega, ha.2.2.2⟩
    refine ⟨fun β => pv.coeff (exp4 (t - β.val.1 - β.val.2.1 - β.val.2.2)
      β.val.1 β.val.2.1 β.val.2.2), ?_⟩
    funext α
    have hback : (∑ β : Etilt, C (pv.coeff (exp4 (t - β.val.1 - β.val.2.1 - β.val.2.2)
          β.val.1 β.val.2.1 β.val.2.2)) *
        (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
         X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2)) = pv := by
      conv_rhs => rw [pv.as_sum]
      refine Finset.sum_bij_ne_zero (fun β _ _ =>
        exp4 (t - β.val.1 - β.val.2.1 - β.val.2.2) β.val.1 β.val.2.1 β.val.2.2) ?_ ?_ ?_ ?_
      · intro β _ hne; exact mem_support_iff.mpr fun h0 => hne (by simp [h0])
      · intro β1 _ _ β2 _ _ he
        have h1 := congrArg (· 1) he; have h2 := congrArg (· 2) he
        have h3 := congrArg (· 3) he
        simp [exp4_apply] at h1 h2 h3; exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
      · intro μ hμ hne
        have hmb := hpv_supp μ hμ
        have hβ : (μ 1, μ 2, μ 3) ∈ Etilt := by
          simp only [deg4, wt4, tilt4] at hmb
          exact mem_triplesTilt_iff.mpr ⟨by dsimp only; omega, hmb.2.1, hmb.2.2.1, hmb.2.2.2⟩
        have heq : exp4 (t - μ 1 - μ 2 - μ 3) (μ 1) (μ 2) (μ 3) = μ := by
          have := hmb.1; simp only [deg4] at this
          rw [show t - μ 1 - μ 2 - μ 3 = μ 0 by omega]; exact exp4_eq_self μ
        exact ⟨⟨(μ 1, μ 2, μ 3), hβ⟩, mem_univ _,
          (fun h0 => by
            rw [monomial4_eq, heq] at h0
            exact hne h0), heq⟩
      · intro β _ _; exact monomial4_eq F _ _ _ _ _
    dsimp only [fT, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hback, show vToU F pv = pw from by
      change ((vToU F).comp (uToV F)) pw = pw; rw [vToU_comp_uToV]; rfl]
    dsimp only [pw]
    rw [coeff_sum, sum_eq_single α]
    · rw [monomial4_eq, coeff_monomial, ite_eq_left rfl]
    · intro γ _ hne
      rw [monomial4_eq, coeff_monomial, ite_eq_right]
      intro he; apply hne; apply Subtype.ext
      have h1 := congrArg (· 1) he; have h2 := congrArg (· 2) he
      have h3 := congrArg (· 3) he
      simp [exp4_apply] at h1 h2 h3; exact Prod.ext h1 (Prod.ext h2 h3)
    · intro hc; exact absurd (mem_univ α) hc
  -- Prove `blockImg ≤ LinearMap.range (φ.comp (gT.domRestrict (LinearMap.ker fT)))`.
  have hblk_le : Module.finrank F blockImg ≤
      Module.finrank F (LinearMap.range (gT.domRestrict (LinearMap.ker fT))) := by
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le φ _)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxt := mem_triplesTilt_iff.mp (mem_filter.mp hx).1
    have hwy : y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) := (mem_filter.mp hx).2
    let pU : MvPolynomial (Fin 4) F :=
      X 0 ^ (t - x.1 - x.2.1 - x.2.2) * X 1 ^ x.1 * X 2 ^ x.2.1 * X 3 ^ x.2.2
    let pV : MvPolynomial (Fin 4) F := uToV F pU
    have hpV_supp : ∀ μ ∈ pV.support, deg4 μ = t ∧ wt4 μ < b ∧ μ 3 ≤ c ∧ tilt4 μ ≤ B :=
      uToV_tilt_bound fun μ hμ => by
        rw [show pU = monomial (exp4 (t - x.1 - x.2.1 - x.2.2) x.1 x.2.1 x.2.2) 1 by
          dsimp only [pU]; simpa only [map_one, one_mul] using
            (monomial4_eq F (t - x.1 - x.2.1 - x.2.2) x.1 x.2.1 x.2.2 (1 : F))] at hμ
        rw [mem_singleton.mp (support_monomial_subset hμ)]
        simp only [deg4, wt4, tilt4, exp4_apply]; exact ⟨by omega, by omega, by omega, hxt.2.2.2⟩
    let vx : ↥Etilt → F := fun β =>
      pV.coeff (exp4 (t - β.val.1 - β.val.2.1 - β.val.2.2) β.val.1 β.val.2.1 β.val.2.2)
    have hback : (∑ β : Etilt, C (vx β) *
        (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
         X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2)) = pV := by
      conv_rhs => rw [pV.as_sum]
      refine Finset.sum_bij_ne_zero (fun β _ _ =>
        exp4 (t - β.val.1 - β.val.2.1 - β.val.2.2) β.val.1 β.val.2.1 β.val.2.2) ?_ ?_ ?_ ?_
      · intro β _ hne; exact mem_support_iff.mpr fun h0 => hne (by simp [vx, h0])
      · intro β1 _ _ β2 _ _ he
        have h1 := congrArg (· 1) he; have h2 := congrArg (· 2) he
        have h3 := congrArg (· 3) he
        simp [exp4_apply] at h1 h2 h3; exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
      · intro μ hμ hne
        have hmb := hpV_supp μ hμ
        have hβ : (μ 1, μ 2, μ 3) ∈ Etilt := by
          simp only [deg4, wt4, tilt4] at hmb
          exact mem_triplesTilt_iff.mpr ⟨by dsimp only; omega, hmb.2.1, hmb.2.2.1, hmb.2.2.2⟩
        have heq : exp4 (t - μ 1 - μ 2 - μ 3) (μ 1) (μ 2) (μ 3) = μ := by
          have := hmb.1; simp only [deg4] at this
          rw [show t - μ 1 - μ 2 - μ 3 = μ 0 by omega]; exact exp4_eq_self μ
        exact ⟨⟨(μ 1, μ 2, μ 3), hβ⟩, mem_univ _,
          (fun h0 => by
            dsimp only [vx] at h0
            rw [monomial4_eq F (t - μ 1 - μ 2 - μ 3) (μ 1) (μ 2) (μ 3), heq] at h0
            exact hne h0), heq⟩
      · intro β _ _; exact monomial4_eq F _ _ _ _ _
    have hvx_ker : vx ∈ LinearMap.ker fT := by
      rw [LinearMap.mem_ker]; funext α
      dsimp only [fT, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hback, show vToU F pV = pU from by
        change ((vToU F).comp (uToV F)) pU = pU; rw [vToU_comp_uToV]; rfl]
      rw [show pU = monomial (exp4 (t - x.1 - x.2.1 - x.2.2) x.1 x.2.1 x.2.2) 1 by
        dsimp only [pU]; simpa only [map_one, one_mul] using
          (monomial4_eq F (t - x.1 - x.2.1 - x.2.2) x.1 x.2.1 x.2.2 (1 : F)),
        coeff_monomial]
      exact ite_eq_right fun he => by
        have h1 := congrArg (· 1) he; have h2 := congrArg (· 2) he
        have h3 := congrArg (· 3) he
        simp [exp4_apply] at h1 h2 h3
        have hw := (mem_triplesTilt_iff.mp α.property).2.1
        have hy0 : 0 ≤ y := by dsimp [yb] at hw; split_ifs at hw <;> omega
        dsimp [yb] at hw; rw [ite_eq_left hy0] at hw
        omega
    refine ⟨gT vx, ⟨⟨vx, hvx_ker⟩, rfl⟩, ?_⟩
    -- Prove `φ (gT vx) = readout F m (normalizedLocalSubstitution 3 0 0 (colPoly x))`!
    have hcol_eq : colPoly x = X none ^ ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat *
        (X (some 0) ^ (t - x.1 - x.2.1 - x.2.2) *
         X (some 1) ^ x.1 * X (some 2) ^ x.2.1 * X (some 3) ^ x.2.2) := by
      dsimp only [colPoly]
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
        Fintype.prod_option, Fin.prod_univ_four]
      simp [Finsupp.add_apply, mul_assoc]
    have himg_eq : normalizedLocalSubstitution 3 (0 : F) 0 (colPoly x) =
        ∑ α ∈ pV.support, C (pV.coeff α) *
          (Tvar ^ (t + wt4 α - y).toNat * embedV (monomial α 1)) := by
      have hT_pow : Tvar ^ (x.2.1 + 2 * x.2.2) *
          normalizedLocalSubstitution 3 (0 : F) 0 (colPoly x) =
          Tvar ^ (x.2.1 + 2 * x.2.2) *
          ∑ α ∈ pV.support, C (pV.coeff α) *
            (Tvar ^ (t + wt4 α - y).toNat * embedV (monomial α 1)) := by
        rw [hcol_eq]
        simp only [map_mul, map_pow, hsub_X, hsub_Y0, hsub_Y1, hsub_Y2, hsub_Y3]
        have h0 : evT (uToV F (X 0)) = V0 := by simp [evT, uToV]
        have h1 : evT (uToV F (X 1)) = V0 - Tvar * V1 := by simp [evT, uToV]
        have h2 : evT (uToV F (X 2)) = Tvar * (Tvar * V2 - V1) := by simp [evT, uToV]; ring
        have h3 : evT (uToV F (X 3)) = Tvar ^ 2 * (V2 - Tvar * V3) := by simp [evT, uToV]; ring
        have hmul_eq : Tvar ^ (x.2.1 + 2 * x.2.2) *
            (Tvar ^ ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat *
              ((Tvar * V0) ^ (t - x.1 - x.2.1 - x.2.2) *
                (V0 - Tvar * V1) ^ x.1 * (Tvar * V2 - V1) ^ x.2.1 * (V2 - Tvar * V3) ^ x.2.2)) =
            Tvar ^ (((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat + (t - x.1 - x.2.1 - x.2.2)) *
              evT pV := by
          simp only [pV, pU, map_mul, map_pow, h0, h1, h2, h3, mul_pow, ← pow_mul, pow_add]
          ring
        rw [show Tvar ^ (x.2.1 + 2 * x.2.2) * (Tvar ^ _ * _) = _ from hmul_eq]
        conv_lhs => rw [pV.as_sum, map_sum, mul_sum]
        rw [mul_sum]
        refine sum_congr rfl fun α hα => ?_
        have hαb := hpV_supp α hα
        rw [MvPolynomial.monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
        simp only [map_mul, map_pow, evT, embedV, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_pow, ← pow_mul]
        have hm1 : embedV (monomial α 1) = V0 ^ α 0 * V1 ^ α 1 * V2 ^ α 2 * V3 ^ α 3 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
            Fin.prod_univ_four]; simp [embedV, mul_assoc]
        rw [show embedV (monomial α 1) = _ from hm1]
        have hwt_ge : x.2.1 + 2 * x.2.2 ≤ wt4 α :=
          uToV_wt_ge_mon (t - x.1 - x.2.1 - x.2.2) x.1 x.2.1 x.2.2 α hα
        have htexp : ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
            (t - x.1 - x.2.1 - x.2.2) + (α 1 + 2 * α 2 + 3 * α 3) =
            (x.2.1 + 2 * x.2.2) + (t + wt4 α - y).toNat := by
          simp only [wt4] at hwt_ge ⊢; omega
        calc _ = C (pV.coeff α) * (Tvar ^ (((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
              (t - x.1 - x.2.1 - x.2.2) + (α 1 + 2 * α 2 + 3 * α 3)) *
              (V0 ^ α 0 * V1 ^ α 1 * V2 ^ α 2 * V3 ^ α 3)) := by
              simp only [pow_add]; ring
          _ = _ := by rw [htexp, pow_add]; ring
      have hTne : (Tvar : LocalPolynomial F 3) ^ (x.2.1 + 2 * x.2.2) ≠ 0 :=
        pow_ne_zero _ (X_ne_zero (localT 3))
      exact mul_left_cancel₀ hTne hT_pow
    dsimp only
    rw [himg_eq, map_sum]
    have hkill : ∀ α ∈ pV.support, ¬ wt4 α < M →
        readout F m (C (pV.coeff α) * (Tvar ^ (t + wt4 α - y).toNat * embedV (monomial α 1))) = 0 :=
      fun α _ hge => readout_kills_pow m _ ⟨C (pV.coeff α) *
        (Tvar ^ ((t + wt4 α - y).toNat - m) * embedV (monomial α 1)), by
        have : m ≤ (t + wt4 α - y).toNat := by omega
        calc _ = C (pV.coeff α) * ((Tvar ^ m * Tvar ^ ((t + wt4 α - y).toNat - m)) *
              embedV (monomial α 1)) := by rw [← pow_add, Nat.add_sub_of_le this]
          _ = _ := by ring⟩
    rw [← sum_filter_add_sum_filter_not pV.support (fun α => wt4 α < M),
      sum_eq_zero fun α hα => hkill α (mem_filter.mp hα).1 (mem_filter.mp hα).2, add_zero]
    symm
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    let termV (α : ℕ × ℕ × ℕ) : LowContactIndex 3 m → F :=
      (if h : α ∈ Etilt then vx ⟨α, h⟩ else 0) •
        readout F m (Tvar ^ (t + wt4 (exp4 (t - α.1 - α.2.1 - α.2.2) α.1 α.2.1 α.2.2) - y).toNat *
          embedV (monomial (exp4 (t - α.1 - α.2.1 - α.2.2) α.1 α.2.1 α.2.2) 1))
    have hlhs_eq : (∑ α : VlowT, gT vx α •
        readout F m (Tvar ^ (t + wt4 (exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2)
          α.val.1 α.val.2.1 α.val.2.2) - y).toNat *
          embedV (monomial (exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2)
            α.val.1 α.val.2.1 α.val.2.2) 1))) = ∑ α ∈ VlowT, termV α := by
      rw [← Finset.sum_coe_sort VlowT termV]; rfl
    change _ = ∑ α : VlowT, gT vx α •
      readout F m (Tvar ^ (t + wt4 (exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2)
        α.val.1 α.val.2.1 α.val.2.2) - y).toNat *
        embedV (monomial (exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2)
          α.val.1 α.val.2.1 α.val.2.2) 1))
    rw [hlhs_eq]
    refine (Finset.sum_bij_ne_zero (fun α _ _ =>
      exp4 (t - α.1 - α.2.1 - α.2.2) α.1 α.2.1 α.2.2) ?_ ?_ ?_ ?_).symm
    · intro α hα hne
      have hα' := mem_triplesTilt_iff.mp hα
      have hmemE : α ∈ Etilt := mem_triplesTilt_iff.mpr
        ⟨hα'.1, lt_of_lt_of_le hα'.2.1 (min_le_left _ _), hα'.2.2.1, hα'.2.2.2⟩
      have hcoeff : pV.coeff (exp4 (t - α.1 - α.2.1 - α.2.2) α.1 α.2.1 α.2.2) ≠ 0 := by
        intro h0; apply hne; simp [termV, hmemE, vx, h0]
      exact mem_filter.mpr ⟨mem_support_iff.mpr hcoeff,
        by simp only [wt4, exp4_apply]; exact lt_of_lt_of_le hα'.2.1 (min_le_right _ _)⟩
    · intro α1 _ _ α2 _ _ he
      have h1 := congrArg (· 1) he; have h2 := congrArg (· 2) he; have h3 := congrArg (· 3) he
      simp [exp4_apply] at h1 h2 h3; exact Prod.ext h1 (Prod.ext h2 h3)
    · intro α hα hne
      have ⟨hs, hw⟩ := mem_filter.mp hα
      have hmb := hpV_supp α hs
      have hαV : (α 1, α 2, α 3) ∈ VlowT := by
        simp only [deg4, wt4, tilt4] at hmb hw
        exact mem_triplesTilt_iff.mpr
          ⟨by dsimp only; omega, lt_min hmb.2.1 hw, hmb.2.2.1, hmb.2.2.2⟩
      have heq : exp4 (t - α 1 - α 2 - α 3) (α 1) (α 2) (α 3) = α := by
        have := hmb.1; simp only [deg4] at this
        rw [show t - α 1 - α 2 - α 3 = α 0 by omega]; exact exp4_eq_self α
      have hmemE : (α 1, α 2, α 3) ∈ Etilt := by
        have h := mem_triplesTilt_iff.mp hαV
        exact mem_triplesTilt_iff.mpr
          ⟨h.1, lt_of_lt_of_le h.2.1 (min_le_left _ _), h.2.2.1, h.2.2.2⟩
      refine ⟨(α 1, α 2, α 3), hαV, ?_, heq⟩
      intro h0; apply hne
      have h_eq : termV (α 1, α 2, α 3) =
          readout F m (C (pV.coeff α) *
            (Tvar ^ (t + wt4 α - y).toNat * embedV (monomial α 1))) := by
        dsimp only [termV]; rw [dite_eq_left hmemE]; dsimp only [vx]; rw [heq]
        funext i; simp [readout, coeff_C_mul]
      exact h_eq.symm.trans h0
    · intro α hα _
      have hα' := mem_triplesTilt_iff.mp hα
      have hmemE : α ∈ Etilt := mem_triplesTilt_iff.mpr
        ⟨hα'.1, lt_of_lt_of_le hα'.2.1 (min_le_left _ _), hα'.2.2.1, hα'.2.2.2⟩
      dsimp only [termV]; rw [dite_eq_left hmemE]; dsimp only [vx]
      funext i; simp [readout, coeff_C_mul]
  have hfr_f := fT.finrank_range_add_finrank_ker
  have hrg_f : Module.finrank F (LinearMap.range fT) = Ftilt.card := by
    rw [LinearMap.range_eq_top.mpr hfT_surj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hrg_g : Module.finrank F (LinearMap.range gT) = VlowT.card := by
    rw [LinearMap.range_eq_top.mpr hgT_surj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hE_card : Module.finrank F (↥Etilt → F) = Etilt.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hswap := swap_rank_u fT gT
  have hEtilt_eq := triplesTilt_card_eq (t := t) (c := c) (B := B) hb
  have hVlow_eq : (VlowT.card : ℤ) =
      if m + y - t ≤ 0 then 0
      else cappedFn Fz t ((min b M : ℕ) : ℤ) c - lossFn (min b M) c B := by
    split_ifs with hle
    · have : Mb = 0 := by dsimp [Mb, M]; omega
      simp [VlowT, this, triplesTilt, triplesCap, triples]
    · exact triplesTilt_card_mono_eq (t := t) (c := c) (B := B) (min_le_left b M) hb
  have hFtilt_eq : (Ftilt.card : ℤ) =
      if 0 ≤ y then cappedFn Fz t ((min b y.toNat : ℕ) : ℤ) c - lossFn (min b y.toNat) c B
      else 0 := by
    split_ifs with hy0
    · simp only [Ftilt, yb, ite_eq_left hy0]
      exact triplesTilt_card_mono_eq (t := t) (c := c) (B := B) (min_le_left b y.toNat) hb
    · simp [Ftilt, yb, ite_eq_right hy0, triplesTilt, triplesCap, triples]
  have hswapZ : (Module.finrank F (LinearMap.range (gT.domRestrict (LinearMap.ker fT))) : ℤ) +
      (Ftilt.card : ℤ) =
      (Module.finrank F (LinearMap.range (fT.domRestrict (LinearMap.ker gT))) : ℤ) +
      (VlowT.card : ℤ) := by
    have := hswap; rw [hrg_f, hrg_g] at this; exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (Module.finrank F blockImg : ℤ) ≤ (Module.finrank F (LinearMap.ker fT) : ℤ) :=
      Nat.cast_le.mpr (hblk_le.trans (LinearMap.finrank_range_le _))
    have hfrZ :
        (Ftilt.card : ℤ) + (Module.finrank F (LinearMap.ker fT) : ℤ) = (Etilt.card : ℤ) := by
      have := hfr_f; rw [hrg_f, hE_card] at this; exact_mod_cast this
    rw [hEtilt_eq, hFtilt_eq] at hfrZ
    split_ifs at hfrZ ⊢
    · exact_mod_cast (by omega : (Module.finrank F blockImg : ℤ) ≤ _)
    · omega
  · have h1 : (Module.finrank F blockImg : ℤ) ≤ (VlowT.card : ℤ) := by
      rw [← hrg_g]
      exact Nat.cast_le.mpr (hblk_le.trans (Submodule.finrank_mono fun _ ⟨x, hx⟩ => ⟨x.val, hx⟩))
    rw [hVlow_eq] at h1
    split_ifs at h1 ⊢
    · omega
    · exact h1
  · intro yn hyn hMpos hMb hyb hyT
    subst hyn
    have hM_eq : M = m + yn - t := by dsimp [M]; omega
    have hMb_eq : Mb = m + yn - t := by dsimp [Mb]; rw [hM_eq]; exact min_eq_right hMb
    have hyb_eq : yb = yn := by dsimp [yb]; simp [min_eq_right hyb.le]
    have hf_emb : (Module.finrank F (LinearMap.range (fT.domRestrict (LinearMap.ker gT))) : ℤ) ≤
        ((triplesCap t yn c).card : ℤ) -
          discardedFn (t : ℤ) (m : ℤ) ((b - (m + yn - t) + yn : ℕ) : ℤ) (c : ℤ) (yn : ℤ) := by
      -- Embed `Etilt → F` into `Uset := triplesCap t b c → F` via zero-extension!
      let Uset := triplesCap t b c
      let Fset := triplesCap t yn c
      let Vlow := triplesCap t (m + yn - t) c
      let incE : (↥Etilt → F) →ₗ[F] (↥Uset → F) :=
        { toFun := fun v α => if h : α.val ∈ Etilt then v ⟨α.val, h⟩ else 0
          map_add' := fun _ _ => by funext α; by_cases h : α.val ∈ Etilt <;> simp [h]
          map_smul' := fun _ _ => by funext α; by_cases h : α.val ∈ Etilt <;> simp [h] }
      let fU : (↥Uset → F) →ₗ[F] (↥Fset → F) :=
        { toFun := fun v α =>
            (vToU F (∑ β : Uset, C (v β) *
              (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
               X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2))).coeff
              (exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2) α.val.1 α.val.2.1 α.val.2.2)
          map_add' := fun u v => by
            funext α
            let mon (β : ℕ × ℕ × ℕ) : MvPolynomial (Fin 4) F :=
              X 0 ^ (t - β.1 - β.2.1 - β.2.2) * X 1 ^ β.1 * X 2 ^ β.2.1 * X 3 ^ β.2.2
            let e := exp4 (t - α.val.1 - α.val.2.1 - α.val.2.2) α.val.1 α.val.2.1 α.val.2.2
            change (vToU F (∑ β : Uset, C (u β + v β) * mon β.val)).coeff e =
              (vToU F (∑ β : Uset, C (u β) * mon β.val)).coeff e +
              (vToU F (∑ β : Uset, C (v β) * mon β.val)).coeff e
            rw [show (∑ β : Uset, C (u β + v β) * mon β.val) =
                (∑ β : Uset, C (u β) * mon β.val) + (∑ β : Uset, C (v β) * mon β.val) by
                  rw [← sum_add_distrib]; exact sum_congr rfl fun β _ => by rw [map_add, add_mul],
              map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          map_smul' := fun s v => by
            funext α
            show (vToU F (∑ β : Uset, C (s * v β) * _)).coeff _ =
              s * (vToU F (∑ β : Uset, C (v β) * _)).coeff _
            have hCs : vToU F (C s) = C s := aeval_C _ _
            rw [← coeff_C_mul, ← hCs, ← map_mul, mul_sum]
            exact congrArg (fun p => (vToU F p).coeff _)
              (sum_congr rfl fun β _ => by rw [map_mul, mul_assoc]) }
      let gU : (↥Uset → F) →ₗ[F] (↥Vlow → F) :=
        { toFun := fun v α => if h : α.val ∈ Uset then v ⟨α.val, h⟩ else 0
          map_add' := fun _ _ => by funext α; by_cases h : α.val ∈ Uset <;> simp [h]
          map_smul' := fun _ _ => by funext α; by_cases h : α.val ∈ Uset <;> simp [h] }
      have hcap := f_ker_g_rank_le (F := F) (t := t) (m := m) (b := b) (c := c) (y := yn)
        hMpos hMb hyb.le hyT hch
      have hdisc := discardedFn_card_le t m (b - (m + yn - t) + yn) c yn hyT
      have hle_U : Module.finrank F (LinearMap.range (fT.domRestrict (LinearMap.ker gT))) ≤
          Module.finrank F (LinearMap.range (fU.domRestrict (LinearMap.ker gU))) := by
        let incF : (↥Ftilt → F) →ₗ[F] (↥Fset → F) :=
          { toFun := fun w α => if h : α.val ∈ Ftilt then w ⟨α.val, h⟩ else 0
            map_add' := fun _ _ => by funext α; by_cases h : α.val ∈ Ftilt <;> simp [h]
            map_smul' := fun _ _ => by funext α; by_cases h : α.val ∈ Ftilt <;> simp [h] }
        have hincF_inj : Function.Injective incF := fun w1 w2 hw => by
          funext α
          have hmem : α.val ∈ Fset := by
            have := mem_triplesTilt_iff.mp α.property
            exact mem_triplesCap_iff.mpr ⟨this.1, by simpa [hyb_eq] using this.2.1, this.2.2.1⟩
          have h := congrFun hw ⟨α.val, hmem⟩
          simpa [incF, α.property] using h
        have hmap_sub : ∀ v ∈ LinearMap.ker gT,
            incE v ∈ LinearMap.ker gU ∧ incF (fT v) = fU (incE v) := by
          intro v hv
          have hpoly : (∑ β : Uset, C (incE v β) *
              (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
               X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2)) =
              ∑ β : Etilt, C (v β) *
                (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
                 X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2) := by
            rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun β : Uset => β.val ∈ Etilt)]
            have hz : ∑ β ∈ univ.filter (fun β : Uset => ¬ β.val ∈ Etilt),
                C (incE v β) * (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
                  X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2) = 0 :=
              sum_eq_zero fun β hβ => by simp [incE, (mem_filter.mp hβ).2]
            rw [hz, add_zero]
            refine sum_bij (fun β hβ => (⟨β.val, (mem_filter.mp hβ).2⟩ : Etilt))
              (fun _ _ => mem_univ _)
              (fun b1 _ b2 _ he => Subtype.ext (congrArg (fun x : Etilt => x.val) he))
              (fun β _ => ⟨⟨β.val, by
                have h' := mem_triplesTilt_iff.mp β.property
                exact mem_triplesCap_iff.mpr ⟨h'.1, h'.2.1, h'.2.2.1⟩⟩,
                mem_filter.mpr ⟨mem_univ _, β.property⟩, rfl⟩)
              (fun β hβ => by simp [incE, (mem_filter.mp hβ).2])
          constructor
          · rw [LinearMap.mem_ker]; funext α
            dsimp only [gU, incE, LinearMap.coe_mk, AddHom.coe_mk]
            by_cases hU : α.val ∈ Uset
            · rw [dite_eq_left hU]
              by_cases hE : α.val ∈ Etilt
              · rw [dite_eq_left hE]
                have hV : α.val ∈ VlowT := by
                  have h1 := mem_triplesCap_iff.mp α.property
                  have h2 := mem_triplesTilt_iff.mp hE
                  exact mem_triplesTilt_iff.mpr
                    ⟨h1.1, by rw [hMb_eq]; exact h1.2.1, h1.2.2, h2.2.2.2⟩
                simpa [gT, hE] using congrFun (LinearMap.mem_ker.mp hv) ⟨α.val, hV⟩
              · simp [hE]
            · simp [hU]
          · funext α
            dsimp only [incF, fU, LinearMap.coe_mk, AddHom.coe_mk]
            have hsum_eq : (vToU F (∑ β : Uset, C (incE v β) *
                (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
                 X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2))) =
                vToU F (∑ β : Etilt, C (v β) *
                (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
                 X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2)) :=
              congrArg (vToU F) (Finset.sum_bij_ne_zero
                (fun β _ hne => ⟨β.val, by
                  by_contra hn; exact hne (by simp [incE, hn])⟩)
                (fun _ _ _ => mem_univ _)
                (fun b1 _ _ b2 _ _ he => Subtype.ext (congrArg (fun x : Etilt => x.val) he))
                (fun β _ hne => ⟨⟨β.val, by
                  have h' := mem_triplesTilt_iff.mp β.property
                  exact mem_triplesCap_iff.mpr ⟨h'.1, h'.2.1, h'.2.2.1⟩⟩, mem_univ _,
                  by simpa [incE, β.property] using hne, Subtype.ext rfl⟩)
                (fun β _ hne => by
                  have hE : β.val ∈ Etilt := by by_contra hn; exact hne (by simp [incE, hn])
                  simp [incE, hE]))
            rw [hsum_eq]
            by_cases hF : α.val ∈ Ftilt
            · rw [dite_eq_left hF]; rfl
            · rw [dite_eq_right hF]
              symm
              have hsupp := vToU_tilt_bound (F := F) (t := t) (b := b) (c := c) (B := B)
                (p := ∑ β : Etilt, C (v β) *
                  (X 0 ^ (t - β.val.1 - β.val.2.1 - β.val.2.2) *
                   X 1 ^ β.val.1 * X 2 ^ β.val.2.1 * X 3 ^ β.val.2.2)) (fun μ hμ => by
                obtain ⟨β, _, hβ⟩ := mem_biUnion.mp (support_sum hμ)
                rw [monomial4_eq] at hβ; rw [mem_singleton.mp (support_monomial_subset hβ)]
                have hb' := mem_triplesTilt_iff.mp β.property
                simp only [deg4, wt4, tilt4, exp4_apply]
                exact ⟨by omega, hb'.2.1, hb'.2.2.1, hb'.2.2.2⟩)
              by_contra hne
              have hmem := hsupp _ (mem_support_iff.mpr hne)
              simp only [tilt4, exp4_apply] at hmem
              have ha := mem_triplesCap_iff.mp α.property
              exact hF (mem_triplesTilt_iff.mpr
                ⟨ha.1, by simpa [hyb_eq] using ha.2.1, ha.2.2, hmem.2.2.2⟩)
        let S1 := LinearMap.range (fT.domRestrict (LinearMap.ker gT))
        let S2 := LinearMap.range (fU.domRestrict (LinearMap.ker gU))
        have hinc_maps : ∀ w ∈ S1, incF w ∈ S2 := by
          rintro _ ⟨⟨v, hv⟩, rfl⟩
          exact ⟨⟨incE v, (hmap_sub v hv).1⟩, (hmap_sub v hv).2.symm⟩
        let e : ↥S1 →ₗ[F] ↥S2 :=
          { toFun := fun w => ⟨incF w.val, hinc_maps w.val w.property⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        exact LinearMap.finrank_le_finrank_of_injective (f := e) fun a b hab =>
          Subtype.ext (hincF_inj (congrArg Subtype.val hab))
      have hleZ : (Module.finrank F (LinearMap.range (fT.domRestrict (LinearMap.ker gT))) : ℤ) ≤
          (Module.finrank F (LinearMap.range (fU.domRestrict (LinearMap.ker gU))) : ℤ) :=
        Nat.cast_le.mpr hle_U
      have hcap' : (Module.finrank F (LinearMap.range (fU.domRestrict (LinearMap.ker gU))) : ℤ) ≤
          ((triplesCap t yn c).card : ℤ) -
            discardedFn (t : ℤ) (m : ℤ) ((b - (m + yn - t) + yn : ℕ) : ℤ) (c : ℤ) (yn : ℤ) := hcap
      have hBsub : (badSet t m (b - (m + yn - t) + yn) c yn).card ≤ (triplesCap t yn c).card :=
        card_le_card (filter_subset _ _)
      linarith [hleZ, hcap']
    have hcap_yn : ((triplesCap t yn c).card : ℤ) = cappedFn Fz t yn c :=
      (cappedFn_Fz_eq_card t yn c).symm
    have hVlow_yn : (VlowT.card : ℤ) =
        cappedFn Fz t (m + yn - t) c - lossFn (m + yn - t) c B := by
      by_cases h0 : m + yn - t = 0
      · have hle : m + (yn : ℤ) - t ≤ 0 := by omega
        rw [ite_eq_left hle] at hVlow_eq
        have hcap0 : cappedFn Fz (t : ℤ) ((0 : ℕ) : ℤ) (c : ℤ) = 0 := by
          have h := cappedFn_Fz_eq_card t 0 c
          rw [show (triplesCap t 0 c).card = 0 by simp [triplesCap, triples], Nat.cast_zero] at h
          exact h
        have hloss0 : lossFn 0 c (B : ℤ) = 0 := by
          have h := lossFn_eq_card 0 c (B : ℤ)
          simpa using h
        rw [show (m : ℤ) + yn - t = ((m + yn - t : ℕ) : ℤ) by omega, h0, hcap0, hloss0, sub_zero]
        exact hVlow_eq
      · have hposM : ¬ (m + (yn : ℤ) - t ≤ 0) := by omega
        rw [ite_eq_right hposM, show min b M = m + yn - t from hMb_eq] at hVlow_eq
        rwa [show (m : ℤ) + yn - t = ((m + yn - t : ℕ) : ℤ) by omega]
    rw [ite_eq_left (Nat.cast_nonneg yn), Int.toNat_natCast, min_eq_right hyb.le] at hFtilt_eq
    have hdisc' : discardedFn (t : ℤ) (m : ℤ) ((b - (m + yn - t) + yn : ℕ) : ℤ) (c : ℤ) (yn : ℤ) ≤
        ((badSet t m (b - (m + yn - t) + yn) c yn).card : ℤ) :=
      discardedFn_card_le t m (b - (m + yn - t) + yn) c yn hyT
    have hV : (VlowT.card : ℤ) =
        cappedFn Fz (t : ℤ) ((m + yn - t : ℕ) : ℤ) (c : ℤ) - lossFn (m + yn - t) c (B : ℤ) := by
      simpa only [show (m : ℤ) + yn - t = ((m + yn - t : ℕ) : ℤ) by omega] using hVlow_yn
    have hblkZ : (Module.finrank F blockImg : ℤ) ≤
        (Module.finrank F (LinearMap.range (gT.domRestrict (LinearMap.ker fT))) : ℤ) :=
      Nat.cast_le.mpr hblk_le
    linarith [hblkZ, hswapZ, hcap_yn, hV, hFtilt_eq, hf_emb]

/-- Fast kernel-checkable validation of a segment list for `sumLayerSegEM_ge`. -/
def segValid (m W _c B : ℕ) (s : Bool × Bool × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (bConst, fstConst, u, w, a0, p) := s
  let checkR (r : ℕ) : Bool :=
    let kmax := (w - 1 - (u + r)) / 24
    let hb := if bConst then 3 * W ≤ B + u + r else B + w - 1 ≤ 3 * W + 2
    let hfst := if fstConst then u + r + 24 * kmax ≤ m else m ≤ u + r
    let aR := a0 + (p * r) / 24
    let ha0 := 1 ≤ aR
    let hm0 := m + aR > u + r
    let hm1 := m + aR + p * kmax > u + r + 24 * kmax
    let bR := min (W + 1) ((B + (u + r)) / 3 + 1)
    let b1 := min (W + 1) ((B + (u + r + 24 * kmax)) / 3 + 1)
    let hh0 := aR ≤ bR
    let hh1 := aR + p * kmax ≤ b1
    let ht0 := m + aR ≤ bR + (u + r)
    let ht1 := m + aR + p * kmax ≤ b1 + (u + r + 24 * kmax)
    let hTpos := m ≤ bR + (u + r) ∧ m ≤ b1 + (u + r + 24 * kmax)
    hb && hfst && ha0 && hm0 && hm1 && hh0 && hh1 && ht0 && ht1 && hTpos
  (w ≤ u) || ((List.range (min 24 (w - u))).all checkR)

def segsCover : ℕ → ℕ → List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) → Bool
  | cur, stop, [] => decide (cur = stop)
  | cur, stop, s :: rest =>
    decide (s.2.2.1 = cur ∧ cur ≤ s.2.2.2.1) && segsCover s.2.2.2.1 stop rest

def segsValid (m W c B tT tEnd : ℕ) (segs : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (tT = 0 ∨ min (W + 1) ((B + (tT - 1)) / 3 + 1) + (tT - 1) ≤ m + 1) &&
    segsCover tT tEnd segs && segs.all (segValid m W c B)

private lemma layer_rank_le_bound {F : Type*} [Field F] {m W c B t hi : ℕ}
    (_hb_eq : min (W + 1) ((B + t) / 3 + 1) = min (W + 1) ((B + t) / 3 + 1))
    (hch : ringChar F = 0 ∨ 2 * W + t + 1 < ringChar F)
    (hhi_lo : max 1 (if t + 1 ≤ m then 0 else t + 1 - m) ≤ hi)
    (hhi_le_b : hi ≤ min (W + 1) ((B + t) / 3 + 1))
    (hhi_le_T : m + hi ≤ min (W + 1) ((B + t) / 3 + 1) + t)
    (hM_pos : 0 ≤ (m : ℤ) + hi - t)
    (hT_pos : m ≤ min (W + 1) ((B + t) / 3 + 1) + t) :
    let b := min (W + 1) ((B + t) / 3 + 1)
    let layerSpan := ⨆ y ∈ Ico ((t : ℤ) - m + 1) (b : ℤ),
      Submodule.span F
        ((fun x : ℕ × ℕ × ℕ =>
          readout F m (normalizedLocalSubstitution 3 (0 : F) 0
            (monomial (Finsupp.single none ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
              Finsupp.single (some 0) (t - x.1 - x.2.1 - x.2.2) +
              Finsupp.single (some 1) x.1 + Finsupp.single (some 2) x.2.1 +
              Finsupp.single (some 3) x.2.2) (1 : F)))) ''
          (((triplesTilt t b c B).filter fun x =>
            y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)) : Set (ℕ × ℕ × ℕ)))
    (Module.finrank F layerSpan : ℤ) ≤ layerRankBound m W c B t hi := by
  classical
  intro b layerSpan
  let first : ℕ := max 1 (if t + 1 ≤ m then 0 else t + 1 - m)
  let T : ℕ := b + t - m
  let M : ℕ := (m + (hi : ℤ) - t).toNat
  have hb_le : b ≤ (B + t) / 3 + 1 := min_le_right _ _
  have hb_W : b ≤ W + 1 := min_le_left _ _
  have hch_b : ringChar F = 0 ∨ 2 * (b - 1) + t + 1 < ringChar F :=
    hch.imp_right fun hc => by omega
  have hsum_le : (Module.finrank F layerSpan : ℤ) ≤
      ∑ y ∈ Ico ((t : ℤ) - m + 1) (b : ℤ),
        (Module.finrank F (Submodule.span F
          ((fun x : ℕ × ℕ × ℕ =>
            readout F m (normalizedLocalSubstitution 3 (0 : F) 0
              (monomial (Finsupp.single none ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
                Finsupp.single (some 0) (t - x.1 - x.2.1 - x.2.2) +
                Finsupp.single (some 1) x.1 + Finsupp.single (some 2) x.2.1 +
                Finsupp.single (some 3) x.2.2) (1 : F)))) ''
            (((triplesTilt t b c B).filter fun x =>
              y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)) : Set (ℕ × ℕ × ℕ)))) : ℤ) := by
    let gblk (y : ℤ) : Submodule F (LowContactIndex 3 m → F) :=
      Submodule.span F
        ((fun x : ℕ × ℕ × ℕ =>
          readout F m (normalizedLocalSubstitution 3 (0 : F) 0
            (monomial (Finsupp.single none ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
              Finsupp.single (some 0) (t - x.1 - x.2.1 - x.2.2) +
              Finsupp.single (some 1) x.1 + Finsupp.single (some 2) x.2.1 +
              Finsupp.single (some 3) x.2.2) (1 : F)))) ''
          (((triplesTilt t b c B).filter fun x =>
            y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)) : Set (ℕ × ℕ × ℕ)))
    have h := finrank_sup_le_sum (Ico ((t : ℤ) - m + 1) (b : ℤ)) gblk fun _ _ =>
      Module.Finite.span_of_finite F ((Finset.finite_toSet _).image _)
    rw [show layerSpan = (Ico ((t : ℤ) - m + 1) (b : ℤ)).sup gblk by
      dsimp only [layerSpan, gblk]; exact (Finset.sup_eq_iSup _ _).symm]
    exact_mod_cast h
  -- Split `Ico (t - m + 1) b` into `[t - m + 1, first)`, `[first, hi)`, `[hi, b)`.
  let fblk (y : ℤ) : ℤ := Module.finrank F (Submodule.span F
    ((fun x : ℕ × ℕ × ℕ =>
      readout F m (normalizedLocalSubstitution 3 (0 : F) 0
        (monomial (Finsupp.single none ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
          Finsupp.single (some 0) (t - x.1 - x.2.1 - x.2.2) +
          Finsupp.single (some 1) x.1 + Finsupp.single (some 2) x.2.1 +
          Finsupp.single (some 3) x.2.2) (1 : F)))) ''
      (((triplesTilt t b c B).filter fun x =>
        y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)) : Set (ℕ × ℕ × ℕ))))
  have h1_le : (t : ℤ) - m + 1 ≤ (first : ℤ) := by
    dsimp [first]; split_ifs <;> omega
  have h2_le : (first : ℤ) ≤ (hi : ℤ) := by exact_mod_cast hhi_lo
  have h3_le : (hi : ℤ) ≤ (b : ℤ) := by exact_mod_cast hhi_le_b
  have hsplit : ∑ y ∈ Ico ((t : ℤ) - m + 1) (b : ℤ), fblk y =
      ∑ y ∈ Ico ((t : ℤ) - m + 1) (first : ℤ), fblk y +
      ∑ y ∈ Ico (first : ℤ) (hi : ℤ), fblk y +
      ∑ y ∈ Ico (hi : ℤ) (b : ℤ), fblk y := by
    rw [← sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [mem_Ico] at h1 h2; omega)]
    rw [← sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [mem_union, mem_Ico] at h1 h2; omega)]
    congr 1; ext x; simp only [mem_union, mem_Ico]; omega
  have hPz_sum : ∀ a : ℕ, cappedFn Pz t a c = ∑ j ∈ range a, cappedFn Fz t j c := fun a => by
    unfold cappedFn
    have hsplit_s : ∑ j ∈ range a,
        (if (t : ℤ) ≤ c ∨ (j : ℤ) ≤ 3 * (c + 1) then countFn Fz t j
         else countFn Fz t j - countFn Fz ((t : ℤ) - c - 1) ((j : ℤ) - 3 * (c + 1))) =
        (∑ j ∈ range a, countFn Fz t j) -
        ∑ j ∈ range a,
          if (t : ℤ) ≤ c ∨ (j : ℤ) ≤ 3 * (c + 1) then 0
          else countFn Fz ((t : ℤ) - c - 1) ((j : ℤ) - 3 * (c + 1)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsplit_s]
    by_cases hcond : (t : ℤ) ≤ c ∨ (a : ℤ) ≤ 3 * (c + 1)
    · rw [ite_eq_left hcond, countFn_Pz_eq_sum]
      have hz : ∑ j ∈ range a,
          (if (t : ℤ) ≤ c ∨ (j : ℤ) ≤ 3 * (c + 1) then (0 : ℤ)
           else countFn Fz ((t : ℤ) - c - 1) ((j : ℤ) - 3 * (c + 1))) = 0 :=
        sum_eq_zero fun j hj => by
          rw [mem_range] at hj; rw [ite_eq_left (by omega)]
      rw [hz, sub_zero]
    · rw [ite_eq_right hcond, countFn_Pz_eq_sum,
        show (t : ℤ) - c - 1 = ((t - c - 1 : ℕ) : ℤ) by omega,
        show (a : ℤ) - 3 * (c + 1) = ((a - 3 * (c + 1) : ℕ) : ℤ) by omega,
        countFn_Pz_eq_sum]
      congr 1
      rw [← sum_filter_add_sum_filter_not (range a)
            (fun j : ℕ => (t : ℤ) ≤ c ∨ (j : ℤ) ≤ 3 * (c + 1))]
      have hz : ∑ j ∈ (range a).filter (fun j : ℕ => (t : ℤ) ≤ c ∨ (j : ℤ) ≤ 3 * (c + 1)),
          (if (t : ℤ) ≤ c ∨ (j : ℤ) ≤ 3 * (c + 1) then (0 : ℤ)
           else countFn Fz ((t - c - 1 : ℕ) : ℤ) ((j : ℤ) - 3 * (c + 1))) = 0 :=
        sum_eq_zero fun j hj => by rw [ite_eq_left (mem_filter.mp hj).2]
      rw [hz, zero_add]
      rw [sum_congr rfl (fun j hj => ite_eq_right (mem_filter.mp hj).2)]
      have h0_fz : countFn Fz ((t - c - 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = 0 := by
        simp [countFn]
      have hpeel : ∑ w ∈ range (a - 3 * (c + 1)), countFn Fz ((t - c - 1 : ℕ) : ℤ) ↑w =
          ∑ w ∈ Ico 1 (a - 3 * (c + 1)), countFn Fz ((t - c - 1 : ℕ) : ℤ) ↑w := by
        have hpos : 0 < a - 3 * (c + 1) := by omega
        have heq : range (a - 3 * (c + 1)) = insert 0 (Ico 1 (a - 3 * (c + 1))) := by
          ext w; simp only [mem_range, mem_insert, mem_Ico]; omega
        rw [heq, sum_insert (by simp), h0_fz, zero_add]
      rw [hpeel]
      refine (sum_bij (fun j _ => j - 3 * (c + 1))
        (fun j hj => by simp only [mem_filter, mem_Ico, mem_range] at hj ⊢; omega)
        (fun j1 h1 j2 h2 he => by simp only [mem_filter, mem_range] at h1 h2; omega)
        (fun k hk => by
          simp only [mem_Ico] at hk
          exact ⟨k + 3 * (c + 1), mem_filter.mpr
            ⟨mem_range.mpr (by omega), fun h => by
              rcases h with h1 | h2
              · exact hcond (Or.inl h1)
              · omega⟩, by omega⟩)
        (fun j hj => by
          have hnj := (mem_filter.mp hj).2
          rw [show (j : ℤ) - 3 * (c + 1) = ((j - 3 * (c + 1) : ℕ) : ℤ) by omega])).symm
  have hsum_pre : ∑ y ∈ Ico ((t : ℤ) - m + 1) (first : ℤ), fblk y ≤
      ∑ y ∈ Ico ((t : ℤ) - m + 1) (first : ℤ),
        (cappedFn Fz t (m + y - t).toNat c - lossFn (m + y - t).toNat c B) :=
    sum_le_sum fun y hy => by
      simp only [mem_Ico] at hy
      have hbr := (block_rank_bounds (F := F) (t := t) (m := m) (b := b) (c := c) (B := B)
        y hb_le hch_b).2.1
      rw [ite_eq_right (by omega : ¬ m + y - t ≤ 0)] at hbr
      have hle_b : (m + y - t).toNat ≤ b := by omega
      rw [min_eq_right hle_b] at hbr
      exact hbr
  have hsum_mid : ∑ y ∈ Ico (first : ℤ) (hi : ℤ), fblk y ≤
      ∑ y ∈ Ico (first : ℤ) (hi : ℤ),
        ((cappedFn Fz t (m + y - t).toNat c - lossFn (m + y - t).toNat c B) +
          lossFn y.toNat c B - discardedFn t m (T : ℤ) c y.toNat) :=
    sum_le_sum fun y hy => by
      simp only [mem_Ico] at hy
      have h1 : 1 ≤ first := le_max_left _ _
      have h2 : t + 1 - m ≤ first := by dsimp [first]; split_ifs <;> omega
      have hbr := (block_rank_bounds (F := F) (t := t) (m := m) (b := b) (c := c) (B := B)
        y hb_le hch_b).2.2 y.toNat (by omega) (by omega) (by omega) (by omega) (by omega)
      have hTeq : ((b - (m + y.toNat - t) + y.toNat : ℕ) : ℤ) = (T : ℤ) := by
        dsimp [T]; omega
      rw [hTeq, show (m : ℤ) + y.toNat - t = ((m + y.toNat - t : ℕ) : ℤ) by omega] at hbr
      have hmy : (m + y - t).toNat = m + y.toNat - t := by omega
      rw [hmy]
      simpa only [fblk] using hbr
  have hsum_tail : ∑ y ∈ Ico (hi : ℤ) (b : ℤ), fblk y ≤
      ∑ y ∈ Ico (hi : ℤ) (b : ℤ),
        ((cappedFn Fz t b c - lossFn b c B) - (cappedFn Fz t y.toNat c - lossFn y.toNat c B)) :=
    sum_le_sum fun y hy => by
      simp only [mem_Ico] at hy
      have hbr := (block_rank_bounds (F := F) (t := t) (m := m) (b := b) (c := c) (B := B)
        y hb_le hch_b).1
      rw [ite_eq_left (by omega : 0 ≤ y), min_eq_right (by omega : y.toNat ≤ b)] at hbr
      simpa only [fblk] using hbr
  have hpre_mid_cap :
      ∑ y ∈ Ico ((t : ℤ) - m + 1) (hi : ℤ), cappedFn Fz t (m + y - t).toNat c =
        cappedFn Pz t M c := by
    have hbij : ∑ y ∈ Ico ((t : ℤ) - m + 1) (hi : ℤ), cappedFn Fz t (m + y - t).toNat c =
        ∑ j ∈ Ico 1 M, cappedFn Fz t j c := by
      refine sum_bij (fun y _ => (m + y - t).toNat) ?_ ?_ ?_ ?_
      · intro y hy; simp only [mem_Ico] at hy ⊢; omega
      · intro y1 h1 y2 h2 he; simp only [mem_Ico] at h1 h2; omega
      · intro j hj; simp only [mem_Ico] at hj
        exact ⟨(j : ℤ) + t - m, by simp only [mem_Ico]; omega, by omega⟩
      · intro _ _; rfl
    rw [hbij, hPz_sum]
    have h0 : cappedFn Fz t 0 c = 0 := by
      have h := cappedFn_Fz_eq_card t 0 c
      rw [show (triplesCap t 0 c).card = 0 by simp [triplesCap, triples], Nat.cast_zero] at h
      exact h
    have : Ico 0 M = insert 0 (Ico 1 M) := by
      ext j; simp only [mem_Ico, mem_insert]; omega
    rw [show ∑ j ∈ range M, cappedFn Fz t j c = ∑ j ∈ Ico 0 M, cappedFn Fz t j c by
      congr 1; ext j; simp]
    by_cases hM0 : M = 0
    · simp [hM0]
    · have h0' : cappedFn Fz (t : ℤ) ((0 : ℕ) : ℤ) (c : ℤ) = 0 := h0
      rw [this, sum_insert (by simp), h0', zero_add]
  have hpre_mid_loss :
      ∑ y ∈ Ico ((t : ℤ) - m + 1) (hi : ℤ), lossFn (m + y - t).toNat c B = prefixFn M c B := by
    have hbij : ∑ y ∈ Ico ((t : ℤ) - m + 1) (hi : ℤ), lossFn (m + y - t).toNat c B =
        ∑ j ∈ range M, lossFn j c B := by
      have h0 : lossFn 0 c B = 0 := by
        have := lossFn_eq_card 0 c (B : ℤ); simp at this; exact this.symm
      rw [← sum_filter_add_sum_filter_not (range M) (fun j => j = 0)]
      have hz : ∑ j ∈ (range M).filter (fun j => j = 0), lossFn j c B = 0 :=
        sum_eq_zero fun j hj => by rw [(mem_filter.mp hj).2, h0]
      rw [hz, zero_add]
      refine sum_bij (fun y _ => (m + y - t).toNat) ?_ ?_ ?_ ?_
      · intro y hy; simp only [mem_Ico, mem_filter, mem_range] at hy ⊢; omega
      · intro y1 h1 y2 h2 he; simp only [mem_Ico] at h1 h2; omega
      · intro j hj; simp only [mem_filter, mem_range] at hj
        exact ⟨(j : ℤ) + t - m, by simp only [mem_Ico]; omega, by omega⟩
      · intro _ _; rfl
    rw [hbij, prefixFn_eq_sum]
  have hmid_loss :
      ∑ y ∈ Ico (first : ℤ) (hi : ℤ), lossFn y.toNat c B =
        prefixFn hi c B - prefixFn first c B := by
    have hnat : ∑ y ∈ Ico (first : ℤ) (hi : ℤ), lossFn y.toNat c B =
        ∑ j ∈ Ico first hi, lossFn j c B :=
      sum_bij (fun y _ => y.toNat) (fun y hy => by simp only [mem_Ico] at hy ⊢; omega)
        (fun y1 h1 y2 h2 he => by simp only [mem_Ico] at h1 h2; omega)
        (fun j hj => ⟨(j : ℤ), by simp only [mem_Ico] at hj ⊢; omega, by simp⟩)
        (fun _ _ => rfl)
    rw [hnat, prefixFn_eq_sum, prefixFn_eq_sum]
    have hsp : range hi = range first ∪ Ico first hi := by
      ext j; simp only [mem_range, mem_union, mem_Ico]; omega
    rw [hsp, sum_union (Finset.disjoint_left.mpr fun j h1 h2 => by
      simp only [mem_range, mem_Ico] at h1 h2; omega)]; ring
  have hmid_disc :
      discardedSumFn t m (T : ℤ) c first hi ≤
        ∑ y ∈ Ico (first : ℤ) (hi : ℤ), discardedFn t m (T : ℤ) c y.toNat := by
    have hnat : ∑ y ∈ Ico (first : ℤ) (hi : ℤ), discardedFn t m (T : ℤ) c y.toNat =
        ∑ j ∈ Ico first hi, discardedFn t m (T : ℤ) c j :=
      sum_bij (fun y _ => y.toNat) (fun y hy => by simp only [mem_Ico] at hy ⊢; omega)
        (fun y1 h1 y2 h2 he => by simp only [mem_Ico] at h1 h2; omega)
        (fun j hj => ⟨(j : ℤ), by simp only [mem_Ico] at hj ⊢; omega, by simp⟩)
        (fun _ _ => rfl)
    rw [hnat]
    exact discardedSumFn_le_sum t m (T : ℤ) c first hi (by dsimp [T]; omega)
  have htail_eq :
      ∑ y ∈ Ico (hi : ℤ) (b : ℤ),
        ((cappedFn Fz t b c - lossFn b c B) - (cappedFn Fz t y.toNat c - lossFn y.toNat c B)) =
        ((b - hi : ℕ) : ℤ) * (cappedFn Fz t b c - lossFn b c B)
        - (cappedFn Pz t b c - cappedFn Pz t hi c)
        + (prefixFn b c B - prefixFn hi c B) := by
    have hnat : ∀ (g : ℕ → ℤ), ∑ y ∈ Ico (hi : ℤ) (b : ℤ), g y.toNat = ∑ j ∈ Ico hi b, g j :=
      fun g => sum_bij (fun y _ => y.toNat) (fun y hy => by simp only [mem_Ico] at hy ⊢; omega)
        (fun y1 h1 y2 h2 he => by simp only [mem_Ico] at h1 h2; omega)
        (fun j hj => ⟨(j : ℤ), by simp only [mem_Ico] at hj ⊢; omega, by simp⟩)
        (fun _ _ => rfl)
    rw [sum_sub_distrib, sum_const, Int.card_Ico, show ((b : ℤ) - hi).toNat = b - hi by omega,
      nsmul_eq_mul, sum_sub_distrib, hnat (fun j => cappedFn Fz t j c),
      hnat (fun j => lossFn j c B)]
    have hcap_diff : ∑ j ∈ Ico hi b, cappedFn Fz t j c =
        cappedFn Pz t b c - cappedFn Pz t hi c := by
      rw [hPz_sum b, hPz_sum hi]
      have hsp : range b = range hi ∪ Ico hi b := by
        ext j; simp only [mem_range, mem_union, mem_Ico]; omega
      rw [hsp, sum_union (Finset.disjoint_left.mpr fun j h1 h2 => by
        simp only [mem_range, mem_Ico] at h1 h2; omega)]; ring
    have hloss_diff : ∑ j ∈ Ico hi b, lossFn j c B = prefixFn b c B - prefixFn hi c B := by
      rw [prefixFn_eq_sum, prefixFn_eq_sum]
      have hsp : range b = range hi ∪ Ico hi b := by
        ext j; simp only [mem_range, mem_union, mem_Ico]; omega
      rw [hsp, sum_union (Finset.disjoint_left.mpr fun j h1 h2 => by
        simp only [mem_range, mem_Ico] at h1 h2; omega)]; ring
    rw [hcap_diff, hloss_diff]; ring
  calc (Module.finrank F layerSpan : ℤ)
      ≤ _ := hsum_le
    _ = _ := hsplit
    _ ≤ _ := add_le_add (add_le_add hsum_pre hsum_mid) hsum_tail
    _ ≤ layerRankBound m W c B t hi := by
        have hjoin : ∑ y ∈ Ico ((t : ℤ) - m + 1) (first : ℤ),
              (cappedFn Fz t (m + y - t).toNat c - lossFn (m + y - t).toNat c B) +
            ∑ y ∈ Ico (first : ℤ) (hi : ℤ),
              ((cappedFn Fz t (m + y - t).toNat c - lossFn (m + y - t).toNat c B) +
                lossFn y.toNat c B - discardedFn t m (T : ℤ) c y.toNat) =
            (∑ y ∈ Ico ((t : ℤ) - m + 1) (hi : ℤ),
              (cappedFn Fz t (m + y - t).toNat c - lossFn (m + y - t).toNat c B)) +
            ∑ y ∈ Ico (first : ℤ) (hi : ℤ), lossFn y.toNat c B -
            ∑ y ∈ Ico (first : ℤ) (hi : ℤ), discardedFn t m (T : ℤ) c y.toNat := by
          have h1 : ∑ y ∈ Ico (first : ℤ) (hi : ℤ),
              ((cappedFn Fz t (m + y - t).toNat c - lossFn (m + y - t).toNat c B) +
                lossFn y.toNat c B - discardedFn t m (T : ℤ) c y.toNat) =
              ∑ y ∈ Ico (first : ℤ) (hi : ℤ),
                (cappedFn Fz t (m + y - t).toNat c - lossFn (m + y - t).toNat c B) +
              ∑ y ∈ Ico (first : ℤ) (hi : ℤ), lossFn y.toNat c B -
              ∑ y ∈ Ico (first : ℤ) (hi : ℤ), discardedFn t m (T : ℤ) c y.toNat := by
            rw [sum_sub_distrib, sum_add_distrib]
          have hu : Ico ((t : ℤ) - m + 1) (hi : ℤ) =
              Ico ((t : ℤ) - m + 1) (first : ℤ) ∪ Ico (first : ℤ) (hi : ℤ) := by
            ext y; simp only [mem_Ico, mem_union]; omega
          rw [h1, hu, sum_union (Finset.disjoint_left.mpr fun y h1 h2 => by
            simp only [mem_Ico] at h1 h2; omega)]; ring
        rw [hjoin, sum_sub_distrib, hpre_mid_cap, hpre_mid_loss, hmid_loss, htail_eq]
        have hTZ : (T : ℤ) = (b : ℤ) - (m : ℤ) + (t : ℤ) := by dsimp [T]; omega
        rw [hTZ] at hmid_disc
        have hdef : layerRankBound m W c B t hi =
            cappedFn Pz t M c - prefixFn M c B - discardedSumFn t m ((b : ℤ) - m + t) c first hi
              + ((b - hi : ℕ) : ℤ) * (cappedFn Fz t b c - lossFn b c B)
              - cappedFn Pz t b c + prefixFn b c B
              - prefixFn first c B + cappedFn Pz t hi c := rfl
        have hTZ' : (T : ℤ) = (b : ℤ) - (m : ℤ) + (t : ℤ) := by dsimp [T]; omega
        rw [← hTZ'] at hdef hmid_disc
        rw [hdef]; linarith [hmid_disc]


private lemma lin_interp_le {k kmax : ℕ} {x0 y0 dx dy : ℤ}
    (hk : k ≤ kmax) (h0 : x0 ≤ y0) (h1 : x0 + dx * kmax ≤ y0 + dy * kmax) :
    x0 + dx * k ≤ y0 + dy * k := by
  by_cases hkm0 : kmax = 0
  · have : k = 0 := by omega
    rw [this]; simpa using h0
  · have hpos : (0 : ℤ) < kmax := by omega
    have hL : (kmax : ℤ) * (x0 + dx * k) =
        ((kmax : ℤ) - k) * x0 + (k : ℤ) * (x0 + dx * kmax) := by ring
    have hR : (kmax : ℤ) * (y0 + dy * k) =
        ((kmax : ℤ) - k) * y0 + (k : ℤ) * (y0 + dy * kmax) := by ring
    have hle : (kmax : ℤ) * (x0 + dx * k) ≤ (kmax : ℤ) * (y0 + dy * k) := by
      rw [hL, hR]
      exact add_le_add (mul_le_mul_of_nonneg_left h0 (by omega))
        (mul_le_mul_of_nonneg_left h1 (by omega))
    exact le_of_mul_le_mul_left hle hpos

private lemma segValid_unpack {m W c B : ℕ} {bC fC : Bool} {u w a0 p r : ℕ}
    (hs : segValid m W c B (bC, fC, u, w, a0, p) = true)
    (hwu : ¬ w ≤ u) (hr : r < min 24 (w - u)) :
    let kmax := (w - 1 - (u + r)) / 24
    let aR := a0 + (p * r) / 24
    let bR := min (W + 1) ((B + (u + r)) / 3 + 1)
    let b1 := min (W + 1) ((B + (u + r + 24 * kmax)) / 3 + 1)
    (if bC then 3 * W ≤ B + u + r else B + w - 1 ≤ 3 * W + 2) ∧
    (if fC then u + r + 24 * kmax ≤ m else m ≤ u + r) ∧
    1 ≤ aR ∧ u + r < m + aR ∧ u + r + 24 * kmax < m + aR + p * kmax ∧
    aR ≤ bR ∧ aR + p * kmax ≤ b1 ∧
    m + aR ≤ bR + (u + r) ∧ m + aR + p * kmax ≤ b1 + (u + r + 24 * kmax) ∧
    m ≤ bR + (u + r) ∧ m ≤ b1 + (u + r + 24 * kmax) := by
  simp only [segValid, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.and_eq_true] at hs
  have hcr := (hs.resolve_left hwu) r (List.mem_range.mpr hr)
  rcases hcr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, ha⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9, h10⟩
  exact ⟨by cases bC <;> simpa using h1, by cases fC <;> simpa using h2,
    ha, h3, h4, h5, h6, h7, h8, h9, h10⟩

private lemma seg_em_le {m W c B : ℕ} (s : Bool × Bool × ℕ × ℕ × ℕ × ℕ)
    (hs : segValid m W c B s = true) :
    TiltedHilbertEM.D * ∑ t ∈ Ico s.2.2.1 s.2.2.2.1,
      layerRankBound m W c B t (s.2.2.2.2.1 + (s.2.2.2.2.2 * (t - s.2.2.1)) / 24) ≤
    sumLayerSegEM m W c B s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 := by
  rcases s with ⟨bC, fC, u, w, a0, p⟩
  refine sumLayerSegEM_ge m W c B bC fC u w a0 p ?_ ?_ ?_ ?_
  · intro r hr k hk
    simp only [mem_range] at hr hk
    have hwu : ¬ w ≤ u := by omega
    have hb' := (segValid_unpack hs hwu hr).1
    have hkm_div := Nat.div_add_mod (w - 1 - (u + r)) 24
    have hdiv_step : (B + (u + r + 24 * k)) / 3 = (B + u + r) / 3 + 8 * k := by
      rw [show B + (u + r + 24 * k) = (B + u + r) + (8 * k) * 3 by ring,
        Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
    cases bC
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb' ⊢
      rw [show (B + (u + r + 24 * k)) / 3 + 1 = (B + u + r) / 3 + 8 * k + 1 by rw [hdiv_step],
        min_eq_right (by omega : (B + u + r) / 3 + 8 * k + 1 ≤ W + 1)]
      omega
    · simp only [↓reduceIte] at hb' ⊢
      rw [show (B + (u + r + 24 * k)) / 3 + 1 = (B + u + r) / 3 + 8 * k + 1 by rw [hdiv_step]]
      exact (min_eq_left (by omega : W + 1 ≤ (B + u + r) / 3 + 8 * k + 1)).symm
  · intro r hr k hk
    simp only [mem_range] at hr hk
    have hwu : ¬ w ≤ u := by omega
    have hf' := (segValid_unpack hs hwu hr).2.1
    have hkm_div := Nat.div_add_mod (w - 1 - (u + r)) 24
    cases fC
    · simp only [Bool.false_eq_true, ↓reduceIte] at hf' ⊢
      rw [ite_eq_right (by omega : ¬ u + r + 24 * k + 1 ≤ m)]; omega
    · simp only [↓reduceIte] at hf' ⊢
      by_cases hle : u + r + 24 * k + 1 ≤ m
      · rw [ite_eq_left hle]; simp
      · rw [ite_eq_right hle]; omega
  · intro r hr k hk
    simp only [mem_range] at hr hk
    have hwu : ¬ w ≤ u := by omega
    obtain ⟨_, _, _, hm0, hm1, _⟩ := segValid_unpack hs hwu hr
    have hkm_div := Nat.div_add_mod (w - 1 - (u + r)) 24
    set kmax := (w - 1 - (u + r)) / 24
    have hkmax : k ≤ kmax := by omega
    have h1 : (u + r : ℤ) + 24 * kmax ≤ ((m : ℤ) + (a0 + p * r / 24 : ℕ)) + (p : ℤ) * kmax := by
      have hz : ((u + r + 24 * kmax : ℕ) : ℤ) ≤
          ((m + (a0 + p * r / 24) + p * kmax : ℕ) : ℤ) := Nat.cast_le.mpr hm1.le
      have hL : ((u + r + 24 * kmax : ℕ) : ℤ) = (u + r : ℤ) + 24 * kmax := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have hR : ((m + (a0 + p * r / 24) + p * kmax : ℕ) : ℤ) =
          ((m : ℤ) + (a0 + p * r / 24 : ℕ)) + (p : ℤ) * kmax := by
        simp only [Nat.cast_add, Nat.cast_mul]
      linarith
    have hlin := lin_interp_le hkmax (by omega : (u + r : ℤ) ≤ (m : ℤ) + (a0 + p * r / 24 : ℕ)) h1
    have hgoal : (m : ℤ) + (a0 + (p * r) / 24 : ℕ) + (p : ℤ) * k - ((u + r + 24 * k : ℕ) : ℤ) =
        ((m : ℤ) + (a0 + p * r / 24 : ℕ) + (p : ℤ) * k) - ((u + r : ℤ) + 24 * k) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · intro r hr k hk
    simp only [mem_range] at hr hk
    have hwu : ¬ w ≤ u := by omega
    obtain ⟨_, _, _, _, _, hh0, hh1, _⟩ := segValid_unpack hs hwu hr
    have hkm_div := Nat.div_add_mod (w - 1 - (u + r)) 24
    set kmax := (w - 1 - (u + r)) / 24
    have hkmax : k ≤ kmax := by omega
    have hdiv_step : (B + (u + r + 24 * k)) / 3 = (B + u + r) / 3 + 8 * k := by
      rw [show B + (u + r + 24 * k) = (B + u + r) + (8 * k) * 3 by ring,
        Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
    have hd1 : (B + (u + r + 24 * kmax)) / 3 = (B + u + r) / 3 + 8 * kmax := by
      rw [show B + (u + r + 24 * kmax) = (B + u + r) + (8 * kmax) * 3 by ring,
        Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
    by_cases hW : (B + u + r) / 3 + 1 + 8 * k ≤ W + 1
    · rw [show (B + (u + r + 24 * k)) / 3 + 1 = (B + u + r) / 3 + 1 + 8 * k by
        rw [hdiv_step]; ring, min_eq_right hW]
      have h0 : ((a0 + p * r / 24 : ℕ) : ℤ) ≤ (((B + u + r) / 3 + 1 : ℕ) : ℤ) := by
        have := hh0.trans (min_le_right _ _)
        rw [show B + (u + r) = B + u + r by omega] at this
        exact Nat.cast_le.mpr this
      have h1 : ((a0 + p * r / 24 : ℕ) : ℤ) + (p : ℤ) * kmax ≤
          (((B + u + r) / 3 + 1 : ℕ) : ℤ) + 8 * kmax := by
        have h' : a0 + p * r / 24 + p * kmax ≤ (B + u + r) / 3 + 1 + 8 * kmax := by
          have := hh1.trans (min_le_right _ _)
          change a0 + p * r / 24 + p * kmax ≤ (B + (u + r + 24 * kmax)) / 3 + 1 at this
          rw [hd1] at this; omega
        have hz := Nat.cast_le (α := ℤ).mpr h'
        have hL : ((a0 + p * r / 24 + p * kmax : ℕ) : ℤ) =
            ((a0 + p * r / 24 : ℕ) : ℤ) + (p : ℤ) * kmax := by
          simp only [Nat.cast_add, Nat.cast_mul]
        have hR : (((B + u + r) / 3 + 1 + 8 * kmax : ℕ) : ℤ) =
            (((B + u + r) / 3 + 1 : ℕ) : ℤ) + 8 * kmax := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      have hlin := lin_interp_le hkmax h0 h1
      have hL : ((a0 + p * r / 24 + p * k : ℕ) : ℤ) =
          ((a0 + p * r / 24 : ℕ) : ℤ) + (p : ℤ) * k := by
        simp only [Nat.cast_add, Nat.cast_mul]
      have hR : (((B + u + r) / 3 + 1 + 8 * k : ℕ) : ℤ) =
          (((B + u + r) / 3 + 1 : ℕ) : ℤ) + 8 * k := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      exact Nat.cast_le.mp (by rw [hL, hR]; exact hlin)
    · rw [show (B + (u + r + 24 * k)) / 3 + 1 = (B + u + r) / 3 + 1 + 8 * k by
        rw [hdiv_step]; ring, min_eq_left (by omega : W + 1 ≤ _)]
      have h1 : a0 + p * r / 24 + p * kmax ≤ W + 1 := hh1.trans (min_le_left _ _)
      have hp_le := Nat.mul_le_mul_left p hkmax
      omega


private lemma seg_point_bounds {m W c B : ℕ} {bC fC : Bool} {u w a0 p t : ℕ}
    (hs : segValid m W c B (bC, fC, u, w, a0, p) = true) (ht1 : u ≤ t) (ht2 : t < w) :
    let hi := a0 + (p * (t - u)) / 24
    max 1 (if t + 1 ≤ m then 0 else t + 1 - m) ≤ hi ∧
    hi ≤ min (W + 1) ((B + t) / 3 + 1) ∧
    m + hi ≤ min (W + 1) ((B + t) / 3 + 1) + t ∧
    0 ≤ (m : ℤ) + hi - t ∧
    m ≤ min (W + 1) ((B + t) / 3 + 1) + t := by
  have hwu : ¬ w ≤ u := by omega
  let r := (t - u) % 24
  let k := (t - u) / 24
  have hdiv := Nat.div_add_mod (t - u) 24
  have hcr := segValid_unpack hs hwu (by omega : r < min 24 (w - u))
  obtain ⟨_, _, haR, hm0, hm1, hh0, hh1, ht0, ht1', hT0, _⟩ := hcr
  have ht_eq : t = u + r + 24 * k := by omega
  set kmax := (w - 1 - (u + r)) / 24
  have hkm_div := Nat.div_add_mod (w - 1 - (u + r)) 24
  have hkmax : k ≤ kmax := by omega
  have hhi_eq : a0 + (p * (t - u)) / 24 = a0 + (p * r) / 24 + p * k := by
    have hp : p * (t - u) = p * r + (p * k) * 24 := by
      have htu : t - u = r + 24 * k := by omega
      rw [htu]; ring
    rw [hp, Nat.add_mul_div_right _ _ (by decide : 0 < 24)]; omega
  dsimp only
  rw [hhi_eq]
  have ha_eq : p * r / 24 = (p * r) / 24 := rfl
  have hM_gt : t < m + (a0 + (p * r) / 24 + p * k) := by
    have h1 : (u + r + 1 : ℤ) + 24 * kmax ≤
        ((m : ℤ) + (a0 + p * r / 24 : ℕ)) + (p : ℤ) * kmax := by
      have hz := Nat.cast_le (α := ℤ).mpr hm1
      have hL : ((u + r + 24 * kmax + 1 : ℕ) : ℤ) = (u + r + 1 : ℤ) + 24 * kmax := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
      have hR : ((m + (a0 + p * r / 24) + p * kmax : ℕ) : ℤ) =
          ((m : ℤ) + (a0 + p * r / 24 : ℕ)) + (p : ℤ) * kmax := by
        simp only [Nat.cast_add, Nat.cast_mul]
      linarith
    have hlin := lin_interp_le hkmax
      (by omega : (u + r + 1 : ℤ) ≤ (m : ℤ) + (a0 + p * r / 24 : ℕ)) h1
    have htZ : ((t + 1 : ℕ) : ℤ) = (u + r + 1 : ℤ) + 24 * k := by
      have := congrArg (Nat.cast (R := ℤ)) ht_eq
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this ⊢; linarith
    have hmZ : ((m + (a0 + p * r / 24 + p * k) : ℕ) : ℤ) =
        ((m : ℤ) + (a0 + p * r / 24 : ℕ)) + (p : ℤ) * k := by
      simp only [Nat.cast_add, Nat.cast_mul]; ring
    exact Nat.lt_of_succ_le (Nat.cast_le.mp (by rw [htZ, hmZ]; exact hlin))
  have hd0 : (B + t) / 3 = (B + u + r) / 3 + 8 * k := by
    rw [show B + t = (B + u + r) + (8 * k) * 3 by omega,
      Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
  have hd1 : (B + (u + r + 24 * kmax)) / 3 = (B + u + r) / 3 + 8 * kmax := by
    rw [show B + (u + r + 24 * kmax) = (B + u + r) + (8 * kmax) * 3 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
  have hhi_b' : a0 + (p * r) / 24 + p * k ≤ min (W + 1) ((B + t) / 3 + 1) := by
    by_cases hW : (B + u + r) / 3 + 1 + 8 * k ≤ W + 1
    · rw [show (B + t) / 3 + 1 = (B + u + r) / 3 + 1 + 8 * k by rw [hd0]; ring,
        min_eq_right hW]
      have h0 : ((a0 + p * r / 24 : ℕ) : ℤ) ≤ (((B + u + r) / 3 + 1 : ℕ) : ℤ) := by
        have := hh0.trans (min_le_right _ _)
        rw [show B + (u + r) = B + u + r by omega] at this
        exact Nat.cast_le.mpr this
      have h1 : ((a0 + p * r / 24 : ℕ) : ℤ) + (p : ℤ) * kmax ≤
          (((B + u + r) / 3 + 1 : ℕ) : ℤ) + 8 * kmax := by
        have h' : a0 + p * r / 24 + p * kmax ≤ (B + u + r) / 3 + 1 + 8 * kmax := by
          have := hh1.trans (min_le_right _ _)
          change a0 + p * r / 24 + p * kmax ≤ (B + (u + r + 24 * kmax)) / 3 + 1 at this
          rw [hd1] at this; omega
        have hz := Nat.cast_le (α := ℤ).mpr h'
        have hL : ((a0 + p * r / 24 + p * kmax : ℕ) : ℤ) =
            ((a0 + p * r / 24 : ℕ) : ℤ) + (p : ℤ) * kmax := by
          simp only [Nat.cast_add, Nat.cast_mul]
        have hR : (((B + u + r) / 3 + 1 + 8 * kmax : ℕ) : ℤ) =
            (((B + u + r) / 3 + 1 : ℕ) : ℤ) + 8 * kmax := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      have hlin := lin_interp_le hkmax h0 h1
      have hL : ((a0 + p * r / 24 + p * k : ℕ) : ℤ) =
          ((a0 + p * r / 24 : ℕ) : ℤ) + (p : ℤ) * k := by
        simp only [Nat.cast_add, Nat.cast_mul]
      have hR : (((B + u + r) / 3 + 1 + 8 * k : ℕ) : ℤ) =
          (((B + u + r) / 3 + 1 : ℕ) : ℤ) + 8 * k := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      exact Nat.cast_le.mp (by rw [hL, hR]; exact hlin)
    · rw [show (B + t) / 3 + 1 = (B + u + r) / 3 + 1 + 8 * k by rw [hd0]; ring,
        min_eq_left (by omega : W + 1 ≤ _)]
      have h1 : a0 + p * r / 24 + p * kmax ≤ W + 1 := hh1.trans (min_le_left _ _)
      have hp_le := Nat.mul_le_mul_left p hkmax
      omega
  have hhi_T' : m + (a0 + (p * r) / 24 + p * k) ≤ min (W + 1) ((B + t) / 3 + 1) + t := by
    by_cases hW : (B + u + r) / 3 + 1 + 8 * k ≤ W + 1
    · rw [show (B + t) / 3 + 1 = (B + u + r) / 3 + 1 + 8 * k by rw [hd0]; ring,
        min_eq_right hW]
      have h0 : ((m + (a0 + p * r / 24) : ℕ) : ℤ) ≤
          (((B + u + r) / 3 + 1 + (u + r) : ℕ) : ℤ) := by
        have := ht0.trans (Nat.add_le_add_right (min_le_right _ _) _)
        rw [show B + (u + r) = B + u + r by omega] at this
        exact Nat.cast_le.mpr this
      have h1 : ((m + (a0 + p * r / 24) : ℕ) : ℤ) + (p : ℤ) * kmax ≤
          (((B + u + r) / 3 + 1 + (u + r) : ℕ) : ℤ) + 32 * kmax := by
        have h' : m + (a0 + p * r / 24) + p * kmax ≤
            (B + u + r) / 3 + 1 + (u + r) + 32 * kmax := by
          have := ht1'.trans (Nat.add_le_add_right (min_le_right _ _) _)
          change m + (a0 + p * r / 24) + p * kmax ≤
            (B + (u + r + 24 * kmax)) / 3 + 1 + (u + r + 24 * kmax) at this
          rw [hd1] at this; omega
        have hz := Nat.cast_le (α := ℤ).mpr h'
        have hL : ((m + (a0 + p * r / 24) + p * kmax : ℕ) : ℤ) =
            ((m + (a0 + p * r / 24) : ℕ) : ℤ) + (p : ℤ) * kmax := by
          simp only [Nat.cast_add, Nat.cast_mul]
        have hR : (((B + u + r) / 3 + 1 + (u + r) + 32 * kmax : ℕ) : ℤ) =
            (((B + u + r) / 3 + 1 + (u + r) : ℕ) : ℤ) + 32 * kmax := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      have hlin := lin_interp_le hkmax h0 h1
      have hL : ((m + (a0 + p * r / 24 + p * k) : ℕ) : ℤ) =
          ((m + (a0 + p * r / 24) : ℕ) : ℤ) + (p : ℤ) * k := by
        simp only [Nat.cast_add, Nat.cast_mul]; ring
      have hR : (((B + u + r) / 3 + 1 + 8 * k + t : ℕ) : ℤ) =
          (((B + u + r) / 3 + 1 + (u + r) : ℕ) : ℤ) + 32 * k := by
        rw [ht_eq]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
      exact Nat.cast_le.mp (by rw [hL, hR]; exact hlin)
    · rw [show (B + t) / 3 + 1 = (B + u + r) / 3 + 1 + 8 * k by rw [hd0]; ring,
        min_eq_left (by omega : W + 1 ≤ _)]
      have h0 : ((m + (a0 + p * r / 24) : ℕ) : ℤ) ≤ ((W + 1 + (u + r) : ℕ) : ℤ) :=
        Nat.cast_le.mpr (ht0.trans (Nat.add_le_add_right (min_le_left _ _) _))
      have h1 : ((m + (a0 + p * r / 24) : ℕ) : ℤ) + (p : ℤ) * kmax ≤
          ((W + 1 + (u + r) : ℕ) : ℤ) + 24 * kmax := by
        have h' : m + (a0 + p * r / 24) + p * kmax ≤
            W + 1 + (u + r) + 24 * kmax := by
          have := ht1'.trans (Nat.add_le_add_right (min_le_left _ _) _)
          change m + (a0 + p * r / 24) + p * kmax ≤ W + 1 + (u + r + 24 * kmax) at this
          omega
        have hz := Nat.cast_le (α := ℤ).mpr h'
        have hL : ((m + (a0 + p * r / 24) + p * kmax : ℕ) : ℤ) =
            ((m + (a0 + p * r / 24) : ℕ) : ℤ) + (p : ℤ) * kmax := by
          simp only [Nat.cast_add, Nat.cast_mul]
        have hR : ((W + 1 + (u + r) + 24 * kmax : ℕ) : ℤ) =
            ((W + 1 + (u + r) : ℕ) : ℤ) + 24 * kmax := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      have hlin := lin_interp_le hkmax h0 h1
      have hL : ((m + (a0 + p * r / 24 + p * k) : ℕ) : ℤ) =
          ((m + (a0 + p * r / 24) : ℕ) : ℤ) + (p : ℤ) * k := by
        simp only [Nat.cast_add, Nat.cast_mul]; ring
      have hR : ((W + 1 + t : ℕ) : ℤ) = ((W + 1 + (u + r) : ℕ) : ℤ) + 24 * k := by
        rw [ht_eq]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
      exact Nat.cast_le.mp (by rw [hL, hR]; exact hlin)
  refine ⟨max_le (by omega) (by split_ifs <;> omega), hhi_b', hhi_T', by omega, ?_⟩
  have : min (W + 1) ((B + (u + r)) / 3 + 1) ≤ min (W + 1) ((B + t) / 3 + 1) :=
    min_le_min_left _ (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)
  omega

set_option maxHeartbeats 400000 in
/-- **End-to-end tilted interpolant certificate from EM data.** -/
theorem exists_tilted_interpolant_of_EM {F : Type} [Field F]
    {n kD W m c B v L tT tEnd : ℕ} {segs : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ)}
    (hD : 0 < kD) (hm : 0 < m) (hB : B ≤ 3 * W + 3) (hv : kD * v < L)
    (htT : tT ≤ m) (hEnd : min (v + 1) (m + W) ≤ tEnd)
    (hch : ringChar F = 0 ∨ 2 * W + v + 1 < ringChar F)
    (hvalid : segsValid m W c B tT tEnd segs = true)
    (hsurp : (n : ℤ) * (sumPreEM m W c B tT + (segs.map fun s =>
      sumLayerSegEM m W c B s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2).sum) <
      (L : ℤ) * (sumSourceEM W v c B).1 - (kD : ℤ) * (sumSourceEM W v c B).2)
    (dom : Fin n ↪ F) (y : Fin n → F) :
    ∃ Q : DifferentialPolynomial F 3, Q ≠ 0 ∧
      (∀ u ∈ Q.support, TiltedEligible kD W (L : ℝ) c B v u) ∧
      (∀ i : Fin n, ∀ row : LowContactIndex 3 m,
        localConstraintCoordinatesAt m (dom i) (y i) Q row = 0) := by
  classical
  have hD_pos : (0 : ℤ) < TiltedHilbertEM.D := by decide
  simp only [segsValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  obtain ⟨⟨hpre_ok, hcov⟩, hseg_ok⟩ := hvalid
  -- Step 1: Bound `tiltedMatrix` origin rank by `∑_{t ∈ range (min (v+1) (m+W))} rank_layer t`.
  let segsRankBound : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ) → ℤ := fun ss =>
    (ss.map fun s =>
      ∑ t ∈ Ico s.2.2.1 s.2.2.2.1,
        layerRankBound m W c B t (s.2.2.2.2.1 + (s.2.2.2.2.2 * (t - s.2.2.1)) / 24)).sum
  have hseg_em := fun s (hs : s ∈ segs) => seg_em_le s (hseg_ok s hs)
  -- Prove `rank(tiltedMatrix) ≤ preSum + ∑ segs` using `block_rank_bounds` + `layer_rank_le_bound`.
  have hrank : TiltedHilbertEM.D *
      ((tiltedMatrix (F := F) kD W (L : ℝ) m hD c B v (0 : F) 0).rank : ℤ) ≤
      sumPreEM m W c B tT + (segs.map fun s =>
        sumLayerSegEM m W c B s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2).sum := by
    let rankPre : ℤ := ∑ t ∈ range tT,
      (let b := min (W + 1) ((B + t) / 3 + 1); ((m : ℤ) - t) * (cappedFn Fz t b c - lossFn b c B))
    have hpre_em := sumPreEM_ge m W c B tT hB htT
    have hsegs_em : TiltedHilbertEM.D * segsRankBound segs ≤
        (segs.map fun s =>
          sumLayerSegEM m W c B s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2).sum := by
      dsimp only [segsRankBound]
      clear hpre_em hsurp hcov hseg_ok
      induction segs with
      | nil => simp
      | cons s rest ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact add_le_add (hseg_em s (List.mem_cons_self ..))
          (ih fun s' hs' => hseg_em s' (List.mem_cons_of_mem _ hs'))
    have hmat_le : ((tiltedMatrix (F := F) kD W (L : ℝ) m hD c B v (0 : F) 0).rank : ℤ) ≤
        rankPre + segsRankBound segs := by
      rw [Matrix.rank_eq_finrank_span_cols]
      let layerSpan (t : ℕ) : Submodule F (LowContactIndex 3 m → F) :=
        let b := min (W + 1) ((B + t) / 3 + 1)
        (Ico ((t : ℤ) - m + 1) (b : ℤ)).sup fun y =>
          Submodule.span F
            ((fun x : ℕ × ℕ × ℕ =>
              readout F m (normalizedLocalSubstitution 3 (0 : F) 0
                (monomial (Finsupp.single none ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
                  Finsupp.single (some 0) (t - x.1 - x.2.1 - x.2.2) +
                  Finsupp.single (some 1) x.1 + Finsupp.single (some 2) x.2.1 +
                  Finsupp.single (some 3) x.2.2) (1 : F)))) ''
              (((triplesTilt t b c B).filter fun x =>
                y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)) : Set (ℕ × ℕ × ℕ)))
      have hcol_mem : ∀ j : tiltedExponents kD W (L : ℝ) c B v hD,
          localConstraintCoordinatesAt m (0 : F) 0 (SourceColumn.ofExponent j.val).polynomial ∈
            (range (min (v + 1) (m + W))).sup layerSpan := by
        intro j
        set u := j.val
        have hu := mem_tiltedExponents.mp j.property
        set t := totalJetDegree u
        set w := fullDerivativeJetWeight u
        set b := min (W + 1) ((B + t) / 3 + 1)
        set y : ℤ := (w : ℤ) - (u none : ℤ)
        have htv : t ≤ v := hu.1.2.2
        have hwW : w ≤ W := hu.1.1.1
        have hw_eq : w = u (some 1) + 2 * u (some 2) + 3 * u (some 3) :=
          fullDerivativeJetWeight_eq u
        have ht_eq : t = u (some 0) + u (some 1) + u (some 2) + u (some 3) := by
          change totalJetDegree u = _
          rw [totalJetDegree_eq_sum, Fin.sum_univ_four]
        have hB' : 2 * u (some 1) + 5 * u (some 2) + 8 * u (some 3) ≤ B := by
          have := hu.2; rwa [weight_tiltWeight] at this
        have hwb : w < b := by
          have h1 : w ≤ (B + t) / 3 := by omega
          exact lt_min (by omega) (by omega)
        rw [SourceColumn.polynomial, SourceColumn.exponent_ofExponent, ← readout_norm]
        by_cases hkill : y ≤ (t : ℤ) - m
        · -- Every monomial in `normalizedLocalSubstitution 3 0 0 (monomial u 1)` has `T`-deg ≥ m!
          have hdvd : (X (localT 3) : LocalPolynomial F 3) ^ m ∣
              normalizedLocalSubstitution 3 (0 : F) 0 (monomial u 1) := by
            have hu_fac : (monomial u (1 : F) : DifferentialPolynomial F 3) =
                X none ^ u none * (X (some 0) ^ u (some 0) * X (some 1) ^ u (some 1) *
                  X (some 2) ^ u (some 2) * X (some 3) ^ u (some 3)) := by
              rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
                Fintype.prod_option, Fin.prod_univ_four]
            rw [hu_fac, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
              map_pow]
            let Tvar : LocalPolynomial F 3 := X (localT 3)
            let ord (μ : LocalVariable 3 →₀ ℕ) : ℤ :=
              (μ (localT 3) : ℤ) - (μ (localY 1) + 2 * μ (localY 2) + 3 * μ (localE 3) : ℕ)
            have hhom_mul : ∀ (p q : LocalPolynomial F 3) (o1 o2 : ℤ),
                (∀ μ ∈ p.support, o1 ≤ ord μ) → (∀ μ ∈ q.support, o2 ≤ ord μ) →
                ∀ μ ∈ (p * q).support, o1 + o2 ≤ ord μ := by
              intro p q o1 o2 h1 h2 μ hμ
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul p q hμ)
              have a1 := h1 m1 hm1; have a2 := h2 m2 hm2
              dsimp only [ord] at a1 a2 ⊢; simp only [Finsupp.add_apply]; omega
            have hhom_pow : ∀ (p : LocalPolynomial F 3) (o : ℤ) (n : ℕ),
                (∀ μ ∈ p.support, o ≤ ord μ) → ∀ μ ∈ (p ^ n).support, n * o ≤ ord μ := by
              intro p o n hp; induction n with
              | zero =>
                intro μ hμ
                rw [pow_zero, ← map_one (C : F →+* LocalPolynomial F 3)] at hμ
                rw [mem_singleton.mp (support_C_subset hμ)]; simp [ord]
              | succ n ih =>
                rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
                exact hhom_mul _ _ _ _ ih hp
            have hord_T : ∀ μ ∈ (Tvar : LocalPolynomial F 3).support, (1 : ℤ) ≤ ord μ := by
              intro μ hμ; rw [supp_X _ hμ]; simp [ord, localT, localY, localE, localAux]
            have hord_Y0 : ∀ μ ∈ (normalizedLocalSubstitution 3 (0 : F) 0 (X (some 0))).support,
                (1 : ℤ) ≤ ord μ := by
              intro μ hμ
              have hY0 : normalizedLocalSubstitution 3 (0 : F) 0 (X (some 0)) =
                  Tvar * X (localY 0) - Tvar ^ 2 * X (localY 1) +
                    Tvar ^ 3 * X (localY 2) + Tvar ^ 4 * X (localE 3) := by
                rw [normalizedLocalSubstitution_Y_zero]
                norm_num [localCorrection, Fin.sum_univ_three, Tvar]; ring
              rw [hY0] at hμ
              rcases supp_add hμ with h1 | h2
              · rcases supp_add h1 with h3 | h4
                · rcases supp_sub h3 with h5 | h6
                  · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h5)
                    rw [supp_X _ hm1, supp_X _ hm2]; simp [ord, localT, localY, localE, localAux]
                  · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h6)
                    have := hhom_pow _ 1 2 hord_T m1 hm1; rw [supp_X _ hm2] at *
                    dsimp [ord] at this ⊢; simp [localT, localY, localE, localAux] at this ⊢; omega
                · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h4)
                  have := hhom_pow _ 1 3 hord_T m1 hm1; rw [supp_X _ hm2] at *
                  dsimp [ord] at this ⊢; simp [localT, localY, localE, localAux] at this ⊢; omega
              · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h2)
                have := hhom_pow _ 1 4 hord_T m1 hm1; rw [supp_X _ hm2] at *
                dsimp [ord] at this ⊢; simp [localT, localY, localE, localAux] at this ⊢; omega
            have hord_Yi : ∀ (i : Fin 3),
                ∀ μ ∈ (normalizedLocalSubstitution 3 (0 : F) 0 (X (some i.succ))).support,
                  (-(i.val : ℤ)) ≤ ord μ := by
              intro i μ hμ
              have hYi : normalizedLocalSubstitution 3 (0 : F) 0 (X (some i.succ)) =
                  X (localY i) := by
                fin_cases i
                · exact normalizedLocalSubstitution_Y_succ (d := 3) (0 : F) 0 0
                · exact normalizedLocalSubstitution_Y_succ (d := 3) (0 : F) 0 1
                · exact normalizedLocalSubstitution_Y_succ (d := 3) (0 : F) 0 2
              rw [hYi] at hμ; rw [supp_X _ hμ]
              fin_cases i <;> simp [ord, localT, localY, localE, localAux]
            set img := normalizedLocalSubstitution 3 (0 : F) 0 (X none) ^ u none *
              (normalizedLocalSubstitution 3 (0 : F) 0 (X (some 0)) ^ u (some 0) *
               normalizedLocalSubstitution 3 (0 : F) 0 (X (some 1)) ^ u (some 1) *
               normalizedLocalSubstitution 3 (0 : F) 0 (X (some 2)) ^ u (some 2) *
               normalizedLocalSubstitution 3 (0 : F) 0 (X (some 3)) ^ u (some 3))
            have hord_img : ∀ μ ∈ img.support, (t : ℤ) - y ≤ ord μ := by
              have hX : ∀ μ ∈ (normalizedLocalSubstitution 3 (0 : F) 0 (X none)).support,
                  (1 : ℤ) ≤ ord μ := by simpa [Tvar] using hord_T
              have hpX := hhom_pow _ 1 (u none) hX
              have hp0 := hhom_pow _ 1 (u (some 0)) hord_Y0
              have hp1 := hhom_pow _ 0 (u (some 1)) (hord_Yi 0)
              have hp2 := hhom_pow _ (-1) (u (some 2)) (hord_Yi 1)
              have hp3 := hhom_pow _ (-2) (u (some 3)) (hord_Yi 2)
              have hm12 := hhom_mul _ _ _ _ hp0 hp1
              have hm123 := hhom_mul _ _ _ _ hm12 hp2
              have hm1234 := hhom_mul _ _ _ _ hm123 hp3
              have htot := hhom_mul _ _ _ _ hpX hm1234
              intro μ hμ; have := htot μ hμ; dsimp [y, w, t] at *; omega
            refine ⟨∑ μ ∈ img.support, monomial (μ - Finsupp.single (localT 3) m) (img.coeff μ), ?_⟩
            conv_lhs => rw [img.as_sum]
            rw [mul_sum]
            refine sum_congr rfl fun μ hμ => ?_
            have hTm : m ≤ μ (localT 3) := by
              have := hord_img μ hμ; dsimp [ord] at this; omega
            rw [MvPolynomial.X_pow_eq_monomial, monomial_mul_monomial, one_mul]
            exact congrArg (fun e => monomial e (img.coeff μ)) (by
              ext v'; by_cases hv' : v' = localT 3
              · subst hv'; simp; omega
              · simp [Finsupp.single_eq_of_ne hv'])
          rw [readout_kills_pow m _ hdvd]; exact Submodule.zero_mem _
        · push Not at hkill
          have ht_lt : t < min (v + 1) (m + W) := lt_min (by omega) (by omega)
          have hy_mem : y ∈ Ico ((t : ℤ) - m + 1) (b : ℤ) := by
            simp only [mem_Ico]; exact ⟨by omega, by omega⟩
          let x3 : ℕ × ℕ × ℕ := (u (some 1), u (some 2), u (some 3))
          have hx3_mem : x3 ∈ (triplesTilt t b c B).filter
              (fun x => y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)) := by
            refine mem_filter.mpr ⟨mem_triplesTilt_iff.mpr
              ⟨by dsimp only [x3]; omega, by dsimp only [x3]; omega, hu.1.2.1, hB'⟩,
              by dsimp only [x3, y]; omega⟩
          let gblk (y' : ℤ) : Submodule F (LowContactIndex 3 m → F) :=
            Submodule.span F
              ((fun x : ℕ × ℕ × ℕ =>
                readout F m (normalizedLocalSubstitution 3 (0 : F) 0
                  (monomial (Finsupp.single none ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y').toNat +
                    Finsupp.single (some 0) (t - x.1 - x.2.1 - x.2.2) +
                    Finsupp.single (some 1) x.1 + Finsupp.single (some 2) x.2.1 +
                    Finsupp.single (some 3) x.2.2) (1 : F)))) ''
                (((triplesTilt t b c B).filter fun x =>
                  y' ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)) : Set (ℕ × ℕ × ℕ)))
          have hmem_y : readout F m (normalizedLocalSubstitution 3 (0 : F) 0 (monomial u 1)) ∈
              gblk y := by
            refine Submodule.subset_span ⟨x3, hx3_mem, ?_⟩
            refine congrArg (fun e => readout F m
              (normalizedLocalSubstitution 3 (0 : F) 0 (monomial e (1 : F)))) (by
              ext k; cases k with
              | none => simp [x3, y, hw_eq]
              | some i =>
                fin_cases i
                · simp [x3, Finsupp.add_apply, Fin.ext_iff]; omega
                · simp [x3, Finsupp.add_apply, Fin.ext_iff]
                · simp [x3, Finsupp.add_apply, Fin.ext_iff]
                · simp [x3, Finsupp.add_apply, Fin.ext_iff])
          have h1 : gblk y ≤ (Ico ((t : ℤ) - m + 1) (b : ℤ)).sup gblk :=
            Finset.le_sup (f := gblk) hy_mem
          have h2 : layerSpan t ≤ (range (min (v + 1) (m + W))).sup layerSpan :=
            Finset.le_sup (f := layerSpan) (mem_range.mpr ht_lt)
          exact h2 (h1 hmem_y)
      have htot_le : Module.finrank F (Submodule.span F (Set.range (tiltedMatrix (F := F)
            kD W (L : ℝ) m hD c B v (0 : F) 0).col)) ≤
          ∑ t ∈ range (min (v + 1) (m + W)), Module.finrank F (layerSpan t) := by
        let topSub : Submodule F (LowContactIndex 3 m → F) :=
          (range (min (v + 1) (m + W))).sup layerSpan
        have hsub : Submodule.span F (Set.range (tiltedMatrix (F := F)
            kD W (L : ℝ) m hD c B v (0 : F) 0).col) ≤ topSub :=
          Submodule.span_le.mpr fun _ ⟨j, hj⟩ => hj ▸ hcol_mem j
        have htop := finrank_sup_le_sum_aux (range (min (v + 1) (m + W))) layerSpan fun t _ =>
          (finrank_sup_le_sum_aux _ _ fun _ _ =>
            Module.Finite.span_of_finite F ((Finset.finite_toSet _).image _)).1
        have : Module.Finite F topSub := htop.1
        exact (Submodule.finrank_mono hsub).trans htop.2
      -- Bound `∑ t < tT` by `rankPre` and `∑ t ∈ Ico tT (min (v+1) (m+W))` by `segsRankBound`.
      have hpre_bound : ∀ t ∈ range tT,
          (if t ≤ v then (Module.finrank F (layerSpan t) : ℤ) else 0) ≤
            (let b := min (W + 1) ((B + t) / 3 + 1)
             ((m : ℤ) - t) * (cappedFn Fz t b c - lossFn b c B)) := by
        intro t ht
        set b := min (W + 1) ((B + t) / 3 + 1)
        have hb_le : b ≤ (B + t) / 3 + 1 := min_le_right _ _
        have hb_W : b ≤ W + 1 := min_le_left _ _
        have hbt : b + t ≤ m + 1 := by
          rcases hpre_ok with rfl | h0
          · simp at ht
          · have ht_le : t ≤ tT - 1 := by rw [mem_range] at ht; omega
            have h1 : min (W + 1) ((B + t) / 3 + 1) ≤ min (W + 1) ((B + (tT - 1)) / 3 + 1) :=
              min_le_min_left _ (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)
            omega
        by_cases htv : t ≤ v
        swap
        · rw [ite_eq_right htv]
          have hcard := triplesTilt_card_eq (t := t) (c := c) (B := B) hb_le
          dsimp only; rw [← hcard]
          have hmt : (0 : ℤ) ≤ (m : ℤ) - t := by rw [mem_range] at ht; omega
          exact mul_nonneg hmt (Nat.cast_nonneg _)
        rw [ite_eq_left htv]
        have hch_b : ringChar F = 0 ∨ 2 * (b - 1) + t + 1 < ringChar F :=
          hch.imp_right fun hc => by omega
        have hsum_t : (Module.finrank F (layerSpan t) : ℤ) ≤
            ∑ y ∈ Ico ((t : ℤ) - m + 1) (b : ℤ),
              (Module.finrank F (Submodule.span F
                ((fun x : ℕ × ℕ × ℕ =>
                  readout F m (normalizedLocalSubstitution 3 (0 : F) 0
                    (monomial (Finsupp.single none ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
                      Finsupp.single (some 0) (t - x.1 - x.2.1 - x.2.2) +
                      Finsupp.single (some 1) x.1 + Finsupp.single (some 2) x.2.1 +
                      Finsupp.single (some 3) x.2.2) (1 : F)))) ''
                  (((triplesTilt t b c B).filter fun x =>
                    y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)) : Set (ℕ × ℕ × ℕ)))) : ℤ) := by
          let gblk (y : ℤ) : Submodule F (LowContactIndex 3 m → F) :=
            Submodule.span F
              ((fun x : ℕ × ℕ × ℕ =>
                readout F m (normalizedLocalSubstitution 3 (0 : F) 0
                  (monomial (Finsupp.single none ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
                    Finsupp.single (some 0) (t - x.1 - x.2.1 - x.2.2) +
                    Finsupp.single (some 1) x.1 + Finsupp.single (some 2) x.2.1 +
                    Finsupp.single (some 3) x.2.2) (1 : F)))) ''
                (((triplesTilt t b c B).filter fun x =>
                  y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)) : Set (ℕ × ℕ × ℕ)))
          have h := finrank_sup_le_sum (Ico ((t : ℤ) - m + 1) (b : ℤ)) gblk fun _ _ =>
            Module.Finite.span_of_finite F ((Finset.finite_toSet _).image _)
          exact_mod_cast h
        let At : ℤ := cappedFn Fz t b c - lossFn b c B
        have hsp : Ico ((t : ℤ) - m + 1) (b : ℤ) =
            Ico ((t : ℤ) - m + 1) ((t : ℤ) - m + b) ∪
            (Ico ((t : ℤ) - m + b) 1 ∪ Ico (1 : ℤ) (b : ℤ)) := by
          ext y; simp only [mem_Ico, mem_union]; omega
        rw [hsp, sum_union (Finset.disjoint_left.mpr fun y h1 h2 => by
            simp only [mem_Ico, mem_union] at h1 h2; omega),
          sum_union (Finset.disjoint_left.mpr fun y h1 h2 => by
            simp only [mem_Ico] at h1 h2; omega)] at hsum_t
        let gblk (y : ℤ) : Submodule F (LowContactIndex 3 m → F) :=
          Submodule.span F
            ((fun x : ℕ × ℕ × ℕ =>
              readout F m (normalizedLocalSubstitution 3 (0 : F) 0
                (monomial (Finsupp.single none ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
                  Finsupp.single (some 0) (t - x.1 - x.2.1 - x.2.2) +
                  Finsupp.single (some 1) x.1 + Finsupp.single (some 2) x.2.1 +
                  Finsupp.single (some 3) x.2.2) (1 : F)))) ''
              (((triplesTilt t b c B).filter fun x =>
                y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)) : Set (ℕ × ℕ × ℕ)))
        have hs1 : ∑ y ∈ Ico ((t : ℤ) - m + 1) ((t : ℤ) - m + b),
              (Module.finrank F (gblk y) : ℤ) ≤
            ∑ y ∈ Ico ((t : ℤ) - m + 1) ((t : ℤ) - m + b),
              (cappedFn Fz t (m + y - t).toNat c - lossFn (m + y - t).toNat c B) :=
          sum_le_sum fun y hy => by
            simp only [mem_Ico] at hy
            have hbr := (block_rank_bounds (F := F) (t := t) (m := m) (b := b) (c := c) (B := B)
              y hb_le hch_b).2.1
            rw [ite_eq_right (by omega : ¬ m + y - t ≤ 0),
              min_eq_right (by omega : (m + y - t).toNat ≤ b)] at hbr
            exact hbr
        have hs2 : ∑ y ∈ Ico ((t : ℤ) - m + b) 1,
              (Module.finrank F (gblk y) : ℤ) ≤ ((m - t - (b - 1) : ℕ) : ℤ) * At := by
          calc ∑ y ∈ Ico ((t : ℤ) - m + b) 1, (Module.finrank F (gblk y) : ℤ)
              ≤ ∑ _y ∈ Ico ((t : ℤ) - m + b) 1, At := sum_le_sum fun y hy => by
                simp only [mem_Ico] at hy
                have := (block_rank_bounds (F := F) (t := t) (m := m) (b := b) (c := c) (B := B)
                  y hb_le hch_b).1
                by_cases hy0 : y = 0
                · subst hy0
                  have hcap0 : cappedFn Fz (t : ℤ) ((0 : ℕ) : ℤ) (c : ℤ) = 0 := by
                    have h := cappedFn_Fz_eq_card t 0 c
                    rw [show (triplesCap t 0 c).card = 0 by simp [triplesCap, triples],
                      Nat.cast_zero] at h
                    exact h
                  have hloss0 : lossFn 0 c (B : ℤ) = 0 := by
                    simpa using lossFn_eq_card 0 c (B : ℤ)
                  simp only [le_refl, ↓reduceIte, Int.toNat_zero, Nat.min_zero, hcap0, hloss0,
                    sub_zero] at this
                  exact this
                · rw [ite_eq_right (by omega : ¬ 0 ≤ y), sub_zero] at this
                  exact this
            _ = ((m - t - (b - 1) : ℕ) : ℤ) * At := by
                rw [sum_const, Int.card_Ico, nsmul_eq_mul]
                congr 1; omega
        have hs3 : ∑ y ∈ Ico (1 : ℤ) (b : ℤ), (Module.finrank F (gblk y) : ℤ) ≤
            ∑ y ∈ Ico (1 : ℤ) (b : ℤ),
              (At - (cappedFn Fz t y.toNat c - lossFn y.toNat c B)) :=
          sum_le_sum fun y hy => by
            simp only [mem_Ico] at hy
            have := (block_rank_bounds (F := F) (t := t) (m := m) (b := b) (c := c) (B := B)
              y hb_le hch_b).1
            rw [ite_eq_left (by omega : 0 ≤ y), min_eq_right (by omega : y.toNat ≤ b)] at this
            exact this
        have hbij : ∑ y ∈ Ico ((t : ℤ) - m + 1) ((t : ℤ) - m + b),
            (cappedFn Fz t (m + y - t).toNat c - lossFn (m + y - t).toNat c B) =
            ∑ y ∈ Ico (1 : ℤ) (b : ℤ),
              (cappedFn Fz t y.toNat c - lossFn y.toNat c B) :=
          sum_bij (fun y _ => m + y - t)
            (fun y hy => by simp only [mem_Ico] at hy ⊢; omega)
            (fun y1 h1 y2 h2 he => by simp only [mem_Ico] at h1 h2; omega)
            (fun z hz => by simp only [mem_Ico] at hz; exact ⟨z + t - m,
              by simp only [mem_Ico]; omega, by omega⟩)
            (fun _ _ => rfl)
        rw [hbij] at hs1
        rw [sum_sub_distrib, sum_const, Int.card_Ico, nsmul_eq_mul] at hs3
        have hcard1 : (((b : ℤ) - 1).toNat : ℤ) = (b : ℤ) - 1 := by
          have : 1 ≤ b := by dsimp [b]; omega
          omega
        rw [hcard1] at hs3
        have htot_eq : ((m - t - (b - 1) : ℕ) : ℤ) * At + ((b : ℤ) - 1) * At =
            ((m : ℤ) - t) * At := by
          have hb1 : 1 ≤ b := by dsimp [b]; omega
          have hmt : b - 1 ≤ m - t := by omega
          have htm : t ≤ m := by omega
          rw [← add_mul]; congr 1; omega
        linarith
      have hseg_bound : ∀ ss cur stop, segsCover cur stop ss = true →
          (∀ s ∈ ss, segValid m W c B s = true) →
          ∑ t ∈ Ico cur stop,
            (if t ≤ v then (Module.finrank F (layerSpan t) : ℤ) else 0) ≤
            segsRankBound ss := by
        intro ss; induction ss with
        | nil =>
          intro cur stop hcv _
          simp only [segsCover, decide_eq_true_eq] at hcv
          subst hcv; simp [segsRankBound]
        | cons s rest ih =>
          intro cur stop hcv hok
          simp only [segsCover, Bool.and_eq_true, decide_eq_true_eq] at hcv
          rcases hcv with ⟨⟨rfl, hle⟩, hrest⟩
          have hs := hok s (List.mem_cons_self ..)
          have hrest_ok := fun s' hs' => hok s' (List.mem_cons_of_mem _ hs')
          have hstop : s.2.2.2.1 ≤ stop := by
            clear ih hs hrest_ok hle hok hcov hseg_ok hpre_ok
            induction rest generalizing s with
            | nil => simp [segsCover] at hrest; omega
            | cons s2 r2 ihr =>
              simp only [segsCover, Bool.and_eq_true, decide_eq_true_eq] at hrest
              exact hrest.1.2.trans (ihr s2 hrest.2)
          have hsp : Ico s.2.2.1 stop = Ico s.2.2.1 s.2.2.2.1 ∪ Ico s.2.2.2.1 stop := by
            ext t; simp only [mem_Ico, mem_union]; omega
          rw [hsp, sum_union (Finset.disjoint_left.mpr fun t h1 h2 => by
            simp only [mem_Ico] at h1 h2; omega)]
          dsimp only [segsRankBound]; simp only [List.map_cons, List.sum_cons]
          refine add_le_add (sum_le_sum fun t ht => ?_) (ih s.2.2.2.1 stop hrest hrest_ok)
          rcases s with ⟨bC, fC, u, w, a0, p⟩
          simp only [mem_Ico] at ht
          obtain ⟨hhi_lo', hhi_b', hhi_T', hM_pos', hT_pos'⟩ :=
            seg_point_bounds hs ht.1 ht.2
          by_cases htv : t ≤ v
          · rw [ite_eq_left htv]
            have hb := layer_rank_le_bound (F := F) (m := m) (W := W) (c := c) (B := B) (t := t)
              (hi := a0 + (p * (t - u)) / 24) rfl (hch.imp_right fun hc => by omega)
              hhi_lo' hhi_b' hhi_T' hM_pos' hT_pos'
            have hsup : layerSpan t = ⨆ y ∈ Ico ((t : ℤ) - m + 1)
                ((min (W + 1) ((B + t) / 3 + 1) : ℕ) : ℤ),
                Submodule.span F
                  ((fun x : ℕ × ℕ × ℕ =>
                    readout F m (normalizedLocalSubstitution 3 (0 : F) 0
                      (monomial (Finsupp.single none ((x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ) - y).toNat +
                        Finsupp.single (some 0) (t - x.1 - x.2.1 - x.2.2) +
                        Finsupp.single (some 1) x.1 + Finsupp.single (some 2) x.2.1 +
                        Finsupp.single (some 3) x.2.2) (1 : F)))) ''
                    (((triplesTilt t (min (W + 1) ((B + t) / 3 + 1)) c B).filter fun x =>
                      y ≤ (x.1 + 2 * x.2.1 + 3 * x.2.2 : ℕ)) : Set (ℕ × ℕ × ℕ))) := by
              dsimp only [layerSpan]; exact Finset.sup_eq_iSup _ _
            rw [hsup]; exact hb
          · rw [ite_eq_right htv]
            have hnn := layer_rank_le_bound (F := ℚ) (m := m) (W := W) (c := c) (B := B) (t := t)
              (hi := a0 + (p * (t - u)) / 24) rfl (Or.inl ringChar.eq_zero)
              hhi_lo' hhi_b' hhi_T' hM_pos' hT_pos'
            exact (Nat.cast_nonneg _).trans hnn
      have htot_Z : ((Module.finrank F (Submodule.span F (Set.range (tiltedMatrix (F := F)
            kD W (L : ℝ) m hD c B v (0 : F) 0).col)) : ℕ) : ℤ) ≤
          ∑ t ∈ range (min (v + 1) (m + W)), (Module.finrank F (layerSpan t) : ℤ) := by
        exact_mod_cast htot_le
      have hsplit_t : ∑ t ∈ range (min (v + 1) (m + W)), (Module.finrank F (layerSpan t) : ℤ) ≤
          ∑ t ∈ range tT, (if t ≤ v then (Module.finrank F (layerSpan t) : ℤ) else 0) +
          ∑ t ∈ Ico tT tEnd,
            (if t ≤ v then (Module.finrank F (layerSpan t) : ℤ) else 0) := by
        have heq_l : ∑ t ∈ range (min (v + 1) (m + W)), (Module.finrank F (layerSpan t) : ℤ) =
            ∑ t ∈ range (min (v + 1) (m + W)),
              (if t ≤ v then (Module.finrank F (layerSpan t) : ℤ) else 0) :=
          sum_congr rfl fun t ht => by
            rw [mem_range] at ht; rw [ite_eq_left (by omega)]
        rw [heq_l]
        have hsub : range (min (v + 1) (m + W)) ⊆ range tT ∪ Ico tT tEnd := by
          intro t ht; simp only [mem_range, mem_union, mem_Ico] at ht ⊢; omega
        calc _ ≤ ∑ t ∈ range tT ∪ Ico tT tEnd,
                (if t ≤ v then (Module.finrank F (layerSpan t) : ℤ) else 0) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity
          _ = ∑ t ∈ range tT, (if t ≤ v then (Module.finrank F (layerSpan t) : ℤ) else 0) +
              ∑ t ∈ Ico tT tEnd, (if t ≤ v then (Module.finrank F (layerSpan t) : ℤ) else 0) :=
              sum_union (Finset.disjoint_left.mpr fun t h1 h2 => by
                simp only [mem_range, mem_Ico] at h1 h2; omega)
      have hpre_tot : ∑ t ∈ range tT,
          (if t ≤ v then (Module.finrank F (layerSpan t) : ℤ) else 0) ≤ rankPre :=
        sum_le_sum hpre_bound
      exact htot_Z.trans (hsplit_t.trans
        (add_le_add hpre_tot (hseg_bound segs tT tEnd hcov hseg_ok)))
    nlinarith
  have hsrc := sourceEM_le_tiltedExponents (kD := kD) (W := W) (L := L) (c := c) (B := B) (v := v)
    hD hB hv
  have hns : n * (tiltedMatrix (F := F) kD W (L : ℝ) m hD c B v (0 : F) 0).rank <
      (tiltedExponents kD W (L : ℝ) c B v hD).card := by
    have : TiltedHilbertEM.D *
        ((n * (tiltedMatrix (F := F) kD W (L : ℝ) m hD c B v (0 : F) 0).rank : ℕ) : ℤ) <
        TiltedHilbertEM.D * ((tiltedExponents kD W (L : ℝ) c B v hD).card : ℤ) := by
      push_cast; nlinarith
    have hlt : ((n * (tiltedMatrix (F := F) kD W (L : ℝ) m hD c B v (0 : F) 0).rank : ℕ) : ℤ) <
        ((tiltedExponents kD W (L : ℝ) c B v hD).card : ℤ) := lt_of_mul_lt_mul_left this hD_pos.le
    exact_mod_cast hlt
  exact exists_tilted_interpolant hD dom y le_rfl hns

end
end ProximityGap.TiltedHilbertAssembly
