/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ExtendedTaylorChart
import ArkLib.Data.Polynomial.Differential.TaylorResidual
import ArkLib.Data.Polynomial.Differential.TaylorChartBaseChange
import ArkLib.Data.Polynomial.Differential.TaylorChartGeometry
import ArkLib.Data.Polynomial.Differential.RationalTaylor
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedTaylor
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedTests
import ArkLib.Research.ProximityGap.Frontier.FiniteFibreIncidence
import ArkLib.Research.ProximityGap.Frontier.ShiftedPowerLift
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! # Extended Taylor chart list-size bound (`extended-taylor-chart.md`, `pinned-incidence.md`)

For a nonzero order-3 differential polynomial `g` of affine jet weight `≤ Jr`
(with `w_i = u + i * b`, `u ≤ b`, `w₃ = u + 3 * b ≤ Jr`, `δ = Jr - w₃`, `e = max u (b + δ)`),
the number of degree-`< k` polynomials solving `g = 0` with nonvanishing separant at `ξ`
and at least `A` agreements on `dom` satisfies
`(∏_i w_i) * |S| ≤ Jr * ((k * e)^3 + 3 * k * (Jr + b) * (k * e)^2) * (n / A)^3`.
Uses the single fixed embedding `bidegreeMap (Fin 4) F 1 e` with a `FractionRing` kernel
prime ideal `Q_p`, avoiding saturation boilerplate entirely.
-/
set_option autoImplicit false
universe u_univ
namespace ProximityGap.ExtendedTaylorList
open MvPolynomial PolynomialDifferential Finset
open ProximityGap.ExtendedTaylorChart ProximityGap.WeightedPinnedTaylor
open ProximityGap.ShiftedPowerLift

noncomputable section

/-- Factor any monomial of bidegree `≤ (r, r * e)` into `r` monomials in
`bidegreeExponents (Fin 4) 1 e` (lifting bidegree `(r, r * e)` to total degree `≤ r`). -/
theorem exists_bidegreeLift_of_le {F : Type*} [Field F] {r e : ℕ}
    (_ha : 0 < r) (_he : 0 < e) {p : MvPolynomial (Option (Fin 4)) F}
    (hp : p ∈ restrictBidegree (Fin 4) F r (r * e)) :
    ∃ q : MvPolynomial (bidegreeExponents (Fin 4) 1 e) F,
      bidegreeMap (Fin 4) F 1 e q = p ∧ q.totalDegree ≤ r := by
  classical
  have hmono : ∀ (r' : ℕ) (m : Option (Fin 4) →₀ ℕ),
      m none ≤ r' → (∑ i : Fin 4, m (some i)) ≤ r' * e →
      ∃ q : MvPolynomial (bidegreeExponents (Fin 4) 1 e) F,
        bidegreeMap (Fin 4) F 1 e q = monomial m 1 ∧ q.totalDegree ≤ r' := by
    intro r'
    induction r' with
    | zero =>
      intro m hm0 hm1
      have h0 : m = 0 := by
        ext x; cases x with
        | none => change m none = 0; omega
        | some i =>
          have : m (some i) ≤ ∑ j : Fin 4, m (some j) :=
            Finset.single_le_sum (f := fun j : Fin 4 => m (some j))
              (fun _ _ => Nat.zero_le _) (mem_univ i)
          change m (some i) = 0; omega
      subst h0; exact ⟨1, by simp, by simp⟩
    | succ r' ih =>
      intro m hm0 hm1
      have hsplit : ∀ (s : Fin 4 → ℕ) (cap : ℕ),
          ∃ s1 s2 : Fin 4 → ℕ, (∀ i, s i = s1 i + s2 i) ∧
            (∑ i : Fin 4, s1 i) ≤ cap ∧
            (∑ i : Fin 4, s2 i) ≤ (∑ i : Fin 4, s i) - cap := by
        intro s cap
        induction cap generalizing s with
        | zero => exact ⟨fun _ => 0, s, fun _ => by simp, by simp, by simp⟩
        | succ cap ihc =>
          by_cases h0 : ∀ i : Fin 4, s i = 0
          · exact ⟨fun _ => 0, s, fun _ => by simp, by simp, by simp [h0]⟩
          · push Not at h0; obtain ⟨i0, hi0⟩ := h0
            let s' : Fin 4 → ℕ := fun i => if i = i0 then s i - 1 else s i
            obtain ⟨t1, t2, hsum, ht1, ht2⟩ := ihc s'
            refine ⟨fun i => if i = i0 then t1 i + 1 else t1 i, t2, fun i => ?_, ?_, ?_⟩
            · by_cases hi : i = i0
              · subst hi; have := hsum i; simp [s'] at this ⊢; omega
              · simpa [s', hi] using hsum i
            · have : ∑ i : Fin 4, (if i = i0 then t1 i + 1 else t1 i) =
                  (∑ i : Fin 4, t1 i) + 1 := by
                have h1 := Finset.add_sum_erase univ
                  (fun i => if i = i0 then t1 i + 1 else t1 i) (mem_univ i0)
                have h2 := Finset.add_sum_erase univ t1 (mem_univ i0)
                rw [← h1, ← h2]
                have heq : ∑ x ∈ univ.erase i0, (if x = i0 then t1 x + 1 else t1 x) =
                    ∑ x ∈ univ.erase i0, t1 x :=
                  sum_congr rfl fun x hx => ite_eq_right (mem_erase.mp hx).1
                rw [heq]; simp; omega
              dsimp only at this ⊢; omega
            · have hss : ∑ i : Fin 4, s' i = (∑ i : Fin 4, s i) - 1 := by
                have h1 := Finset.add_sum_erase univ s' (mem_univ i0)
                have h2 := Finset.add_sum_erase univ s (mem_univ i0)
                rw [← h1, ← h2]
                have heq : ∑ x ∈ univ.erase i0, s' x = ∑ x ∈ univ.erase i0, s x :=
                  sum_congr rfl fun x hx => ite_eq_right (mem_erase.mp hx).1
                rw [heq]; simp [s']; omega
              omega
      obtain ⟨s1, s2, hsp, hs1, hs2⟩ := hsplit (fun i => m (some i)) e
      let m1 : Option (Fin 4) →₀ ℕ :=
        Finsupp.single none (min 1 (m none)) + ∑ i : Fin 4, Finsupp.single (some i) (s1 i)
      let m2 : Option (Fin 4) →₀ ℕ :=
        Finsupp.single none (m none - min 1 (m none)) + ∑ i : Fin 4, Finsupp.single (some i) (s2 i)
      have hfsum_app : ∀ (s : Finset (Fin 4)) (f : Fin 4 → (Option (Fin 4) →₀ ℕ))
          (x : Option (Fin 4)), (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
        intro s f x
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Finsupp.add_apply, ih]
      have hm_eq : m = m1 + m2 := by
        ext x; cases x with
        | none => simp [m1, m2]
        | some i =>
          simp only [m1, m2, Finsupp.add_apply, Finsupp.single_apply,
            hfsum_app, Option.some.injEq, reduceCtorEq, ↓reduceIte, zero_add]
          rw [sum_eq_single i (fun j _ hne => ite_eq_right (by exact_mod_cast hne))
            (fun h => absurd (mem_univ i) h)]
          rw [sum_eq_single i (fun j _ hne => ite_eq_right (by exact_mod_cast hne))
            (fun h => absurd (mem_univ i) h)]
          simp [hsp i]
      have hdeg_some : ∀ f : Option (Fin 4) →₀ ℕ, f.some.degree = ∑ i : Fin 4, f (some i) := by
        intro f
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
        simp [Finsupp.some_apply]
      have hm1_mem : m1 ∈ bidegreeExponents (Fin 4) 1 e := by
        rw [mem_bidegreeExponents]
        refine ⟨by simp [m1], ?_⟩
        rw [hdeg_some]
        have : ∑ i : Fin 4, m1 (some i) = ∑ i : Fin 4, s1 i :=
          sum_congr rfl fun i _ => by
            simp only [m1, Finsupp.add_apply, Finsupp.single_apply,
              hfsum_app, Option.some.injEq, reduceCtorEq, ↓reduceIte, zero_add]
            rw [sum_eq_single i (fun j _ hne => ite_eq_right (by exact_mod_cast hne))
              (fun h => absurd (mem_univ i) h)]
            simp
        simpa [this] using hs1
      have hm2_0 : m2 none ≤ r' := by simp [m2]; omega
      have hm2_1 : ∑ i : Fin 4, m2 (some i) ≤ r' * e := by
        have : ∑ i : Fin 4, m2 (some i) = ∑ i : Fin 4, s2 i :=
          sum_congr rfl fun i _ => by
            simp only [m2, Finsupp.add_apply, Finsupp.single_apply,
              hfsum_app, Option.some.injEq, reduceCtorEq, ↓reduceIte, zero_add]
            rw [sum_eq_single i (fun j _ hne => ite_eq_right (by exact_mod_cast hne))
              (fun h => absurd (mem_univ i) h)]
            simp
        rw [this]; rw [Nat.succ_mul] at hm1; omega
      obtain ⟨q2, hq2_map, hq2_deg⟩ := ih m2 hm2_0 hm2_1
      refine ⟨X ⟨m1, hm1_mem⟩ * q2, ?_, ?_⟩
      · rw [map_mul, hq2_map, bidegreeMap_X, monomial_mul_monomial, one_mul, hm_eq]
      · exact (totalDegree_mul _ _).trans (by
          have h1 : (X (⟨m1, hm1_mem⟩ : bidegreeExponents (Fin 4) 1 e) :
              MvPolynomial _ F).totalDegree ≤ 1 := (totalDegree_X _).le
          omega)
  rw [p.as_sum]
  have hterm : ∀ m ∈ p.support, ∃ q : MvPolynomial (bidegreeExponents (Fin 4) 1 e) F,
      bidegreeMap (Fin 4) F 1 e q = monomial m (p.coeff m) ∧ q.totalDegree ≤ r := by
    intro m hm
    have ⟨h0, h1⟩ := (mem_restrictBidegree.mp hp) m hm
    have hdeg_some : m.some.degree = ∑ i : Fin 4, m (some i) := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp [Finsupp.some_apply]
    obtain ⟨q, hq_map, hq_deg⟩ := hmono r m h0 (hdeg_some ▸ h1)
    refine ⟨C (p.coeff m) * q, ?_, ?_⟩
    · rw [map_mul, hq_map, show bidegreeMap (Fin 4) F 1 e (C (p.coeff m)) = C (p.coeff m) from
        AlgHom.commutes _ _, C_mul_monomial, mul_one]
    · exact (totalDegree_mul _ _).trans (by simp [hq_deg])
  choose qf hqf using hterm
  refine ⟨p.support.attach.sum fun m => qf m.val m.property, ?_, ?_⟩
  · rw [map_sum]
    conv_rhs => rw [← Finset.sum_attach p.support (fun m => monomial m (p.coeff m))]
    exact sum_congr rfl fun m _ => (hqf m.val m.property).1
  · refine Finset.induction_on p.support.attach (by simp) fun m s hm ih => ?_
    rw [Finset.sum_insert hm]
    exact (totalDegree_add _ _).trans (max_le (hqf m.val m.property).2 ih)

private lemma support_C_sub {R σ : Type*} [CommSemiring R] {a : R} :
    (C a : MvPolynomial σ R).support ⊆ {0} := by
  classical
  intro m hm; exact support_monomial_subset hm

private lemma opt_ren_some {R σ : Type*} [CommSemiring R] (q : MvPolynomial σ R) :
    optionEquivLeft R σ (rename some q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add a c ha hc => simp [map_add, ha, hc]
  | mul_X a i ha =>
    rw [map_mul, rename_X, map_mul, ha, optionEquivLeft_X_some, map_mul]

private lemma wtd_X_le {F : Type*} [Field F] {σ : Type*} (w : σ → ℕ) (i : σ) :
    (X i : MvPolynomial σ F).weightedTotalDegree w ≤ w i := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have h0 : m = Finsupp.single i 1 := mem_singleton.mp (support_monomial_subset hm)
  subst h0; simp [Finsupp.weight_single]

private lemma wtd_rename_le {F : Type*} [Field F] {σ τ : Type*}
    (f : σ → τ) (w1 : σ → ℕ) (w2 : τ → ℕ) (h : ∀ i, w2 (f i) ≤ w1 i)
    (p : MvPolynomial σ F) :
    (rename f p).weightedTotalDegree w2 ≤ p.weightedTotalDegree w1 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine AddMonoidAlgebra.supDegree_sum_le.trans (Finset.sup_le fun m hm => ?_)
  rw [rename_monomial]
  refine (Finset.sup_le fun μ hμ => ?_)
  have h0 : μ = Finsupp.mapDomain f m := mem_singleton.mp (support_monomial_subset hμ)
  subst h0
  have hw : Finsupp.weight w2 (Finsupp.mapDomain f m) ≤ Finsupp.weight w1 m := by
    change (Finsupp.mapDomain f m).sum (fun i k => k * w2 i) ≤ m.sum (fun i k => k * w1 i)
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)
  exact hw.trans (le_weightedTotalDegree w1 hm)

private lemma wtd_pbOpt_le {F : Type*} [Field F] (w : Fin 4 → ℕ) (γ : Fin 4 → F)
    (p : MvPolynomial (Option (Fin 4)) F) :
    let wy : Option (Fin 4) → ℕ := fun o => o.elim 0 w
    let wt : Option (Fin 4) → ℕ := fun o => o.elim 0 (fun _ => 1)
    let pb := aeval (fun o : Option (Fin 4) => match o with
      | none => X none | some i => X (some i) ^ w i + C (γ i)) p
    pb.weightedTotalDegree wt ≤ p.weightedTotalDegree wy := by
  intro wy wt pb
  refine weightedTotalDegree_aeval_le_of_le _ _ _ _ fun o => ?_
  cases o with
  | none => exact (wtd_X_le wt none).trans (by simp [wt, wy])
  | some i =>
    refine (AddMonoidAlgebra.supDegree_add_le.trans (max_le ?_ ?_))
    · refine (weightedTotalDegree_pow_le _ _ _).trans ?_
      have h1 := wtd_X_le (F := F) wt (some i)
      simpa [wt, wy] using Nat.mul_le_mul_left (w i) h1
    · exact (weightedTotalDegree_C _ _).trans_le (Nat.zero_le _)

private lemma wtd_pbOpt_z_le {F : Type*} [Field F] (w : Fin 4 → ℕ) (γ : Fin 4 → F)
    (p : MvPolynomial (Option (Fin 4)) F) :
    let wz : Option (Fin 4) → ℕ := fun o => o.elim 1 (fun _ => 0)
    let pb := aeval (fun o : Option (Fin 4) => match o with
      | none => X none | some i => X (some i) ^ w i + C (γ i)) p
    pb.weightedTotalDegree wz ≤ p.weightedTotalDegree wz := by
  intro wz pb
  refine weightedTotalDegree_aeval_le_of_le _ _ _ _ fun o => ?_
  cases o with
  | none => exact wtd_X_le wz none
  | some i =>
    refine AddMonoidAlgebra.supDegree_add_le.trans (max_le ?_ ?_)
    · refine (weightedTotalDegree_pow_le wz (X (some i)) (w i)).trans ?_
      have h1 : (X (some i) : MvPolynomial (Option (Fin 4)) F).weightedTotalDegree wz ≤ 0 :=
        wtd_X_le wz (some i)
      calc w i * (X (some i) : MvPolynomial (Option (Fin 4)) F).weightedTotalDegree wz
          ≤ w i * 0 := Nat.mul_le_mul_left (w i) h1
        _ = 0 := Nat.mul_zero _
    · exact (weightedTotalDegree_C _ _).trans_le (Nat.zero_le _)

private lemma wtd_le_mem_bidegree {F : Type*} [Field F] {r s : ℕ}
    {p : MvPolynomial (Option (Fin 4)) F}
    (hz : p.weightedTotalDegree (fun o => o.elim 1 (fun _ => 0)) ≤ r)
    (hy : p.weightedTotalDegree (fun o => o.elim 0 (fun _ => 1)) ≤ s) :
    p ∈ restrictBidegree (Fin 4) F r s := by
  classical
  let wz : Option (Fin 4) → ℕ := fun o => o.elim 1 (fun _ => 0)
  let wy : Option (Fin 4) → ℕ := fun o => o.elim 0 (fun _ => 1)
  change p.weightedTotalDegree wz ≤ r at hz
  change p.weightedTotalDegree wy ≤ s at hy
  rw [mem_restrictBidegree]
  intro m hm
  have h1 : Finsupp.weight wz m ≤ r := (le_weightedTotalDegree wz hm).trans hz
  have h2 : Finsupp.weight wy m ≤ s := (le_weightedTotalDegree wy hm).trans hy
  have h1e : Finsupp.weight wz m = m none := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
    simp [wz]
  have h2e : Finsupp.weight wy m = ∑ i : Fin 4, m (some i) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
    simp [wy]
  have hds : m.some.degree = ∑ i : Fin 4, m (some i) := by
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [Finsupp.some_apply]
  exact ⟨by rw [← h1e]; exact h1, by rw [hds, ← h2e]; exact h2⟩

/-- Auxiliary predicate: every monomial `m` in `p` satisfies `wt(m) ≤ d + b * m none`. -/
private def JetBound {F : Type*} [Field F] {K : ℕ} (u b d : ℕ)
    (p : MvPolynomial (Option (Fin K)) F) : Prop :=
  ∀ m ∈ p.support, (∑ i : Fin K, (u + b * i.val) * m (some i)) ≤ d + b * m none

private lemma jetBound_mul {F : Type*} [Field F] {K u b d1 d2 : ℕ}
    {p q : MvPolynomial (Option (Fin K)) F}
    (hp : JetBound u b d1 p) (hq : JetBound u b d2 q) : JetBound u b (d1 + d2) (p * q) := by
  classical
  intro m hm
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul p q hm)
  have h1 := hp m1 hm1; have h2 := hq m2 hm2
  have hs : ∑ i : Fin K, (u + b * i.val) * (m1 + m2) (some i) =
      (∑ i : Fin K, (u + b * i.val) * m1 (some i)) +
      (∑ i : Fin K, (u + b * i.val) * m2 (some i)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp [Finsupp.add_apply, mul_add]
  rw [hs, Finsupp.add_apply, mul_add]; omega

private lemma jetBound_pow {F : Type*} [Field F] {K u b d : ℕ}
    {p : MvPolynomial (Option (Fin K)) F} (hp : JetBound u b d p) (n : ℕ) :
    JetBound u b (n * d) (p ^ n) := by
  induction n with
  | zero =>
    intro m hm
    have hm0 : m = 0 := mem_singleton.mp (by
      rw [pow_zero] at hm; exact support_C_sub (a := (1 : F)) (by rwa [map_one]))
    subst hm0; simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact jetBound_mul ih hp

private lemma jetBound_add {F : Type*} [Field F] {K u b d : ℕ}
    {p q : MvPolynomial (Option (Fin K)) F}
    (hp : JetBound u b d p) (hq : JetBound u b d q) : JetBound u b d (p + q) := by
  classical
  intro m hm
  rcases mem_union.mp (support_add hm) with h1 | h2
  · exact hp m h1
  · exact hq m h2

private lemma jetBound_sum {F ι : Type*} [Field F] {K u b d : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Option (Fin K)) F)
    (hf : ∀ i ∈ s, JetBound u b d (f i)) : JetBound u b d (∑ i ∈ s, f i) := by
  classical
  intro m hm
  obtain ⟨i, hi, hmi⟩ := mem_biUnion.mp (support_sum hm)
  exact hf i hi m hmi

/-- Weighted degree of every monomial in the coefficient of `ξ^h` of `universalTaylorResidual`
under `weight u b` is at most `Jr + h * b` when `g` has `jetWeight u b ≤ Jr`. -/
theorem weight_le_of_mem_residual_coeff {F : Type*} [Field F] {K h u b Jr : ℕ}
    (ξ : F) (g : DifferentialPolynomial F 3)
    (hwt : g.weightedTotalDegree (jetWeight u b) ≤ Jr)
    (m : Fin K →₀ ℕ)
    (hm : m ∈ ((optionEquivLeft F (Fin K) (universalTaylorResidual K ξ g)).coeff h).support) :
    Finsupp.weight (weight u b) m ≤ Jr + h * b := by
  classical
  have hjet : ∀ j : Fin 4, JetBound u b (u + b * j.val) (universalTaylorJet (F := F) K j.val) := by
    intro j
    unfold universalTaylorJet
    refine jetBound_sum _ _ fun l hl μ hμ => ?_
    have hj : j.val ≤ l.val := (mem_filter.mp hl).2
    let e0 : Option (Fin K) →₀ ℕ := Finsupp.single (some l) 1 + Finsupp.single none (l.val - j.val)
    have hμ_eq : μ = e0 := mem_singleton.mp (support_monomial_subset hμ)
    subst hμ_eq
    have hsum : ∑ i : Fin K, (u + b * i.val) * e0 (some i) = u + b * l.val := by
      rw [sum_eq_single l]
      · simp [e0]
      · intro i _ hne
        simp [e0, hne.symm]
      · intro hc; exact absurd (mem_univ l) hc
    have hnone : e0 none = l.val - j.val := by simp [e0]
    rw [hsum, hnone]
    have : b * l.val = b * j.val + b * (l.val - j.val) := by
      rw [← mul_add, Nat.add_sub_of_le hj]
    omega
  have hx : JetBound u b 0 (C ξ + X none : MvPolynomial (Option (Fin K)) F) := by
    refine jetBound_add ?_ ?_
    · intro μ hμ; rw [mem_singleton.mp (support_C_sub hμ)]; simp
    · intro μ hμ; rw [mem_singleton.mp (support_monomial_subset hμ)]; simp
  have hres : JetBound u b Jr (universalTaylorResidual K ξ g) := by
    rw [g.as_sum, universalTaylorResidual, map_sum]
    refine jetBound_sum _ _ fun e he => ?_
    have he_le : Finsupp.weight (jetWeight u b) e ≤ Jr :=
      (le_weightedTotalDegree (jetWeight u b) he).trans hwt
    rw [aeval_monomial]
    have hC : JetBound u b 0 (algebraMap F (MvPolynomial (Option (Fin K)) F) (g.coeff e)) := by
      intro μ hμ; rw [mem_singleton.mp (support_C_sub hμ)]; simp
    have hprod : JetBound u b (Finsupp.weight (jetWeight u b) e)
        (e.prod fun i k =>
          (i.elim (C ξ + X none) (fun j => universalTaylorJet (F := F) K j.val)) ^ k) := by
      have hsub : ∀ s : Finset (JetVariable 3),
          JetBound u b (∑ i ∈ s, e i * jetWeight u b i)
            (∏ i ∈ s, (i.elim (C ξ + X none)
              (fun j => universalTaylorJet (F := F) K j.val)) ^ e i) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro μ hμ
          have h0 : μ = 0 := mem_singleton.mp (support_C_sub (a := (1 : F)) (by rwa [map_one]))
          subst h0; simp
        | insert a s ha ih =>
          rw [sum_insert ha, prod_insert ha]
          refine jetBound_mul ?_ ih
          cases a with
          | none =>
            have hj0 : jetWeight (r := 3) u b (none : JetVariable 3) = 0 := by
              simp [jetWeight, jetDegreeWeight, indexWeight]
            rw [hj0, mul_zero]
            simpa using jetBound_pow hx (e none)
          | some j =>
            have hjw : jetWeight u b (some j) = u + b * j.val := by
              simp [jetWeight, jetDegreeWeight, indexWeight]
            rw [hjw]
            exact jetBound_pow (hjet j) (e (some j))
      have heq : Finsupp.weight (jetWeight u b) e = ∑ i ∈ e.support, e i * jetWeight u b i := by
        simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      rw [heq]; exact hsub e.support
    have htot := jetBound_mul hC hprod
    rw [zero_add] at htot
    intro μ hμ
    have := htot μ hμ; omega
  let mopt : Option (Fin K) →₀ ℕ := Finsupp.single none h + m.mapDomain some
  have hmap_some : ∀ i : Fin K, (m.mapDomain some) (some i) = m i := fun i => by
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [Finsupp.single_apply]
  have hmopt : mopt ∈ (universalTaylorResidual K ξ g).support := by
    rw [mem_support_iff] at hm ⊢
    intro h0
    apply hm
    have hcoeff : ((optionEquivLeft F (Fin K) (universalTaylorResidual K ξ g)).coeff h).coeff m =
        (universalTaylorResidual K ξ g).coeff mopt := by
      have hp := (universalTaylorResidual K ξ g).as_sum
      conv_lhs => rw [hp]
      rw [map_sum, ← Polynomial.lcoeff_apply, map_sum, coeff_sum]
      have hsome_eq : mopt.some = m := by
        ext i; simp only [Finsupp.some_apply, mopt, Finsupp.add_apply, hmap_some]
        rw [Finsupp.single_eq_of_ne (Option.some_ne_none i), zero_add]
      rw [sum_eq_single mopt]
      · rw [Polynomial.lcoeff_apply, optionEquivLeft_monomial]
        have hnone : mopt none = h := by
          simp [mopt, Finsupp.mapDomain_of_notMem_range]
        rw [hnone]
        change ((Finsupp.single h (monomial mopt.some
          ((universalTaylorResidual K ξ g).coeff mopt)) :
            ℕ →₀ MvPolynomial (Fin K) F) h).coeff m = _
        rw [Finsupp.single_eq_same, hsome_eq, coeff_monomial, ite_eq_left rfl]
      · intro e _ hne
        rw [Polynomial.lcoeff_apply, optionEquivLeft_monomial]
        by_cases h1 : e none = h
        · rw [h1]
          change ((Finsupp.single h (monomial e.some
            ((universalTaylorResidual K ξ g).coeff e)) :
              ℕ →₀ MvPolynomial (Fin K) F) h).coeff m = 0
          rw [Finsupp.single_eq_same, coeff_monomial, ite_eq_right]
          intro he
          apply hne; ext x; cases x with
          | none => simp [mopt, h1, Finsupp.mapDomain_of_notMem_range]
          | some i =>
            have h' := congrArg (fun f : Fin K →₀ ℕ => f i) he
            simpa [mopt, hmap_some, Finsupp.some_apply] using h'
        · change ((Finsupp.single (e none) (monomial e.some
            ((universalTaylorResidual K ξ g).coeff e)) :
              ℕ →₀ MvPolynomial (Fin K) F) h).coeff m = 0
          rw [Finsupp.single_eq_of_ne (Ne.symm h1)]; rfl
      · intro hc; simp [notMem_support_iff.mp hc]
    exact hcoeff.trans h0
  have hbnd := hres mopt hmopt
  have h1 : Finsupp.weight (weight u b) m =
      ∑ i : Fin K, (u + b * i.val) * mopt (some i) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    refine sum_congr rfl fun i _ => ?_
    have hm' : mopt (some i) = m i := by
      rw [show mopt (some i) = (Finsupp.single none h : Option (Fin K) →₀ ℕ) (some i) +
          (m.mapDomain some) (some i) from rfl,
        Finsupp.single_eq_of_ne (Option.some_ne_none i), zero_add]
      exact hmap_some i
    rw [hm', weight, smul_eq_mul, mul_comm]
  have h2 : mopt none = h := by
    simp [mopt, Finsupp.mapDomain_of_notMem_range]
  rw [h1]
  have hbm : b * mopt none = h * b := by rw [h2, mul_comm]
  rw [hbm] at hbnd; exact hbnd

/-- Denominator exponent of `c_l` in the extended Taylor chart: `0` for `l ≤ 4`, `l - 4` else. -/
def extDen (l : ℕ) : ℕ := if l ≤ 4 then 0 else l - 4

/-- Extended Taylor numerator `N_h(y, z)` for `c_{3+h} = N_h(y, z) / S^{h-1}`. -/
def extNum {F : Type*} [Field F] (ξ : F) (g : DifferentialPolynomial F 3) :
    ℕ → MvPolynomial (Option (Fin 4)) F
  | 0 => X (some 0)
  | 1 => X (some 1)
  | 2 => X (some 2)
  | 3 => X (some 3)
  | 4 => X none
  | l + 5 =>
    let S : MvPolynomial (Option (Fin 4)) F := rename some (initialJetSeparant ξ g)
    let coeffH := (optionEquivLeft F (Fin (l + 5)) (universalTaylorResidual (l + 5) ξ g)).coeff
      (l + 2)
    C (-((l + 5).choose 3 : F)⁻¹) *
      clearedSubstitution C S (fun i : Fin (l + 5) => extNum ξ g i.val)
        (fun i => extDen i.val) l coeffH

/-- Key combinatorial denominator budget: in `coeff_{l+2}` of `universalTaylorResidual (l+5) ξ g`,
`∑ extDen(i) * m i ≤ l` (saving 2 copies of `S`!). -/
private lemma extDen_budget {l : ℕ} {m : Fin (l + 5) →₀ ℕ}
    (hm : Finsupp.weight (fun i : Fin (l + 5) => i.val - 3) m ≤ l + 2) :
    Finsupp.weight (fun i : Fin (l + 5) => extDen i.val) m ≤ l := by
  classical
  have hsum_w : ∑ i ∈ m.support, (i.val - 3) * m i ≤ l + 2 := by
    simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm] using hm
  have hsum_d : Finsupp.weight (fun i : Fin (l + 5) => extDen i.val) m =
      ∑ i ∈ m.support, extDen i.val * m i := by
    simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm]
  rw [hsum_d]
  let big := m.support.filter fun i : Fin (l + 5) => 5 ≤ i.val
  have heq : ∑ i ∈ m.support, extDen i.val * m i = ∑ i ∈ big, (i.val - 4) * m i := by
    rw [← sum_filter_add_sum_filter_not m.support (fun i : Fin (l + 5) => 5 ≤ i.val)]
    have hz : ∑ i ∈ m.support.filter (fun i : Fin (l + 5) => ¬ 5 ≤ i.val),
        extDen i.val * m i = 0 := sum_eq_zero fun i hi => by
      have hlt := (mem_filter.mp hi).2; simp [extDen, show i.val ≤ 4 by omega]
    rw [hz, add_zero]
    exact sum_congr rfl fun i hi => by
      have hge := (mem_filter.mp hi).2; simp [extDen, show ¬ i.val ≤ 4 by omega]
  rw [heq]
  have hcnt_le : ∑ i ∈ big, (i.val - 3) * m i ≤ l + 2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _).trans hsum_w
  let tot := ∑ i ∈ big, m i
  by_cases h0 : tot = 0
  · have hzero : ∀ i ∈ big, m i = 0 := fun i hi => by
      have := single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hi; omega
    have hsum0 : ∑ i ∈ big, (i.val - 4) * m i = 0 :=
      sum_eq_zero fun i hi => by rw [hzero i hi, mul_zero]
    omega
  · by_cases h1 : tot = 1
    · have hex : ∃ i0 ∈ big, m i0 = 1 ∧ ∀ j ∈ big, j ≠ i0 → m j = 0 := by
        have hne : big.Nonempty := by
          by_contra hc; rw [not_nonempty_iff_eq_empty] at hc; simp [tot, hc] at h1
        obtain ⟨i0, hi0⟩ := hne
        have hpos : 0 < m i0 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (mem_filter.mp hi0).1)
        have hle1 : m i0 ≤ tot := single_le_sum (fun _ _ => Nat.zero_le _) hi0
        have hm1 : m i0 = 1 := by omega
        refine ⟨i0, hi0, hm1, fun j hj hne' => ?_⟩
        have hpair : m i0 + m j ≤ tot := by
          have := sum_le_sum_of_subset_of_nonneg (f := fun i => m i)
            (show ({i0, j} : Finset _) ⊆ big by
              intro x hx; rcases mem_insert.mp hx with rfl | hx'
              · exact hi0
              · exact mem_singleton.mp hx' ▸ hj) (fun _ _ _ => Nat.zero_le _)
          simpa [sum_pair hne'.symm] using this
        omega
      obtain ⟨i0, hi0, hm1, hrest⟩ := hex
      rw [sum_eq_single i0 (fun j hj hne => by rw [hrest j hj hne, mul_zero])
        (fun hc => absurd hi0 hc), hm1, mul_one]
      have := i0.isLt; omega
    · have h2 : 2 ≤ tot := by omega
      have hdiff : ∑ i ∈ big, (i.val - 4) * m i + tot = ∑ i ∈ big, (i.val - 3) * m i := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i hi => by
          have hge := (mem_filter.mp hi).2
          rw [← add_one_mul, show i.val - 4 + 1 = i.val - 3 by omega]
      omega

/-- Exact bidegree bound for `extNum`: `deg_z ≤ max 0 (l - 3)` and
`wt_y ≤ u + l * b + extDen l * δ`. -/
theorem extNum_bidegree_le {F : Type*} [Field F] {u b Jr : ℕ}
    (hw : u + 3 * b ≤ Jr) (ξ : F) (g : DifferentialPolynomial F 3)
    (hwt : g.weightedTotalDegree (jetWeight u b) ≤ Jr) (l : ℕ) :
    let δ := Jr - (u + 3 * b)
    (∀ m ∈ (extNum ξ g l).support,
      m none ≤ (if l ≤ 3 then 0 else l - 3) ∧
      (∑ i : Fin 4, (u + b * i.val) * m (some i)) ≤ u + l * b + extDen l * δ) := by
  classical
  intro δ
  let wz : Option (Fin 4) → ℕ := fun x => x.elim 1 (fun _ => 0)
  let wy : Option (Fin 4) → ℕ := fun x => x.elim 0 (fun i => u + b * i.val)
  let Sopt : MvPolynomial (Option (Fin 4)) F := rename some (initialJetSeparant ξ g)
  have hS_z : Sopt.weightedTotalDegree wz ≤ 0 :=
    (wtd_rename_le some (fun _ => 0) wz (fun _ => le_rfl) _).trans
      (Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => by simp [Finsupp.weight_apply])).le
  have hS_y : Sopt.weightedTotalDegree wy ≤ δ := by
    have hsep := weightedTotalDegree_pderiv_le_sub (jetWeight u b) (some (Fin.last 3)) g
    have hj3 : jetWeight u b (some (Fin.last 3)) = u + 3 * b := by
      simp [jetWeight, jetDegreeWeight, indexWeight]; ring
    have hinit : (initialJetSeparant ξ g).weightedTotalDegree (weight u b) ≤ δ := by
      have h1 : (initialJetSeparant ξ g).weightedTotalDegree (weight u b) ≤
          (separant g (Fin.last 3)).weightedTotalDegree (jetWeight u b) :=
        initial ξ (separant g (Fin.last 3)) u b
      rw [hj3] at hsep
      exact h1.trans (hsep.trans (Nat.sub_le_sub_right hwt _))
    exact (wtd_rename_le some (weight u b) wy (fun _ => le_rfl) _).trans hinit
  have hmain : ∀ l : ℕ,
      (extNum ξ g l).weightedTotalDegree wz ≤ (if l ≤ 3 then 0 else l - 3) ∧
      (extNum ξ g l).weightedTotalDegree wy ≤ u + l * b + extDen l * δ := by
    intro l
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      match l with
      | 0 =>
        simp only [extNum, show (0 : ℕ) ≤ 3 by omega, show (0 : ℕ) ≤ 4 by omega,
          ↓reduceIte, extDen, zero_mul, add_zero]
        exact ⟨(wtd_X_le wz (some 0)).trans (by simp [wz]),
          (wtd_X_le wy (some 0)).trans (by simp [wy])⟩
      | 1 =>
        simp only [extNum, show (1 : ℕ) ≤ 3 by omega, show (1 : ℕ) ≤ 4 by omega,
          ↓reduceIte, extDen, zero_mul, add_zero, one_mul]
        exact ⟨(wtd_X_le wz (some 1)).trans (by simp [wz]),
          (wtd_X_le wy (some 1)).trans (by simp [wy])⟩
      | 2 =>
        simp only [extNum, show (2 : ℕ) ≤ 3 by omega, show (2 : ℕ) ≤ 4 by omega,
          ↓reduceIte, extDen, zero_mul, add_zero]
        exact ⟨(wtd_X_le wz (some 2)).trans (by simp [wz]),
          (wtd_X_le wy (some 2)).trans (by
            change u + b * 2 ≤ u + 2 * b; rw [mul_comm])⟩
      | 3 =>
        simp only [extNum, show (3 : ℕ) ≤ 3 by omega, show (3 : ℕ) ≤ 4 by omega,
          ↓reduceIte, extDen, zero_mul, add_zero]
        exact ⟨(wtd_X_le wz (some 3)).trans (by simp [wz]),
          (wtd_X_le wy (some 3)).trans (by
            change u + b * 3 ≤ u + 3 * b; rw [mul_comm])⟩
      | 4 =>
        simp only [extNum, show ¬ (4 : ℕ) ≤ 3 by omega, show (4 : ℕ) ≤ 4 by omega,
          ↓reduceIte, extDen, zero_mul, add_zero]
        exact ⟨(wtd_X_le wz none).trans (by simp [wz]),
          (wtd_X_le wy none).trans (by simp [wy])⟩
      | l + 5 =>
        unfold extNum
        let coeffH := (optionEquivLeft F (Fin (l + 5))
          (universalTaylorResidual (l + 5) ξ g)).coeff (l + 2)
        have hden_ok : ∀ m ∈ coeffH.support,
            Finsupp.weight (fun i : Fin (l + 5) => extDen i.val) m ≤ l := fun m hm =>
          extDen_budget (weight_le_of_mem_universalTaylorResidual_coeff (l + 5) ξ g (l + 2) m hm)
        constructor
        · refine (weightedTotalDegree_mul_le _ _ _).trans ?_
          rw [weightedTotalDegree_C, zero_add]
          have hcz := weightedTotalDegree_clearedSubstitution_le_of_coeff C Sopt
            (fun i : Fin (l + 5) => extNum ξ g i.val) (fun i => extDen i.val)
            (fun i => if i.val ≤ 3 then 0 else i.val - 3) wz l 0 (l + 2) coeffH
            hS_z (fun i => by rw [mul_zero, zero_add]; exact (ih i.val i.isLt).1) hden_ok
            (fun m hm => by
              rw [weightedTotalDegree_C, zero_add]
              have hw' := weight_le_of_mem_universalTaylorResidual_coeff (l + 5) ξ g (l + 2) m hm
              have hle : Finsupp.weight (fun i : Fin (l + 5) =>
                  if i.val ≤ 3 then 0 else i.val - 3) m ≤
                  Finsupp.weight (fun i : Fin (l + 5) => i.val - 3) m := by
                simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
                exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by split_ifs <;> omega)
              exact hle.trans hw')
          simpa using hcz
        · refine (weightedTotalDegree_mul_le _ _ _).trans ?_
          rw [weightedTotalDegree_C, zero_add]
          have hcy := weightedTotalDegree_clearedSubstitution_le_of_coeff C Sopt
            (fun i : Fin (l + 5) => extNum ξ g i.val) (fun i => extDen i.val)
            (fun i => u + b * i.val) wy l δ (Jr + (l + 2) * b) coeffH
            hS_y (fun i => by
              have hprev := (ih i.val i.isLt).2
              have hcomm : u + i.val * b + extDen i.val * δ =
                  extDen i.val * δ + (u + b * i.val) := by ring
              rwa [hcomm] at hprev) hden_ok
            (fun m hm => by
              rw [weightedTotalDegree_C, zero_add]
              exact weight_le_of_mem_residual_coeff ξ g hwt m hm)
          refine hcy.trans ?_
          simp only [extDen, show ¬ l + 5 ≤ 4 by omega, ↓reduceIte,
            show l + 5 - 4 = l + 1 by omega]
          have hJr : Jr = u + 3 * b + δ := by dsimp [δ]; omega
          rw [hJr]; linarith
  intro m hm
  obtain ⟨h1, h2⟩ := hmain l
  refine ⟨?_, ?_⟩
  · have hle1 := (le_weightedTotalDegree wz hm).trans h1
    have hle2 : m none ≤ Finsupp.weight wz m := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]; simp [wz]
    exact hle2.trans hle1
  · have hle1 := (le_weightedTotalDegree wy hm).trans h2
    have heq : ∑ i : Fin 4, (u + b * i.val) * m (some i) = Finsupp.weight wy m := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
      simp [wy, smul_eq_mul, mul_comm]
    rw [heq]; exact hle1

/-- The linear equation `h(y, z) = R_1(y) + 4 * S(y) * z` in `Option (Fin 4)` (`none = z`).
By `solution_taylorCoefficient_residual` at `l = 4`, it vanishes on every solution of `g = 0`! -/
def extLinearEq {F : Type*} [Field F] (ξ : F) (g : DifferentialPolynomial F 3) :
    MvPolynomial (Option (Fin 4)) F :=
  rename some ((optionEquivLeft F (Fin 4) (universalTaylorResidual 4 ξ g)).coeff 1) +
    C (4 : F) * rename some (initialJetSeparant ξ g) * X none

private lemma extLinearEq_bidegree_le {F : Type*} [Field F] {u b Jr : ℕ}
    (hw : u + 3 * b ≤ Jr) (ξ : F) (g : DifferentialPolynomial F 3)
    (hwt : g.weightedTotalDegree (jetWeight u b) ≤ Jr) :
    (extLinearEq ξ g).weightedTotalDegree (fun o => o.elim 1 (fun _ => 0)) ≤ 1 ∧
    (extLinearEq ξ g).weightedTotalDegree (fun o => o.elim 0 (fun i => u + b * i.val)) ≤
      Jr + b := by
  classical
  let wz : Option (Fin 4) → ℕ := fun o => o.elim 1 (fun _ => 0)
  let wy : Option (Fin 4) → ℕ := fun o => o.elim 0 (fun i => u + b * i.val)
  let r4 := (optionEquivLeft F (Fin 4) (universalTaylorResidual 4 ξ g)).coeff 1
  have hr4_y : r4.weightedTotalDegree (weight u b) ≤ Jr + b :=
    Finset.sup_le fun m hm => by
      simpa using weight_le_of_mem_residual_coeff (K := 4) (h := 1) ξ g hwt m hm
  have hS_y : (initialJetSeparant ξ g).weightedTotalDegree (weight u b) ≤ Jr - (u + 3 * b) := by
    have hsep := weightedTotalDegree_pderiv_le_sub (jetWeight u b) (some (Fin.last 3)) g
    have hj3 : jetWeight u b (some (Fin.last 3)) = u + 3 * b := by
      simp [jetWeight, jetDegreeWeight, indexWeight]; ring
    rw [hj3] at hsep
    exact (initial ξ (separant g (Fin.last 3)) u b).trans (hsep.trans (Nat.sub_le_sub_right hwt _))
  unfold extLinearEq
  constructor
  · refine AddMonoidAlgebra.supDegree_add_le.trans (max_le ?_ ?_)
    · refine (wtd_rename_le some (fun _ => 0) wz (fun _ => le_rfl) r4).trans ?_
      exact (Finset.sup_le fun _ _ => by simp [Finsupp.weight_apply])
    · refine (weightedTotalDegree_mul_le _ _ _).trans ?_
      have h1 : (C (4 : F) * rename some (initialJetSeparant ξ g) :
          MvPolynomial (Option (Fin 4)) F).weightedTotalDegree wz ≤ 0 := by
        refine (weightedTotalDegree_mul_le _ _ _).trans ?_
        rw [weightedTotalDegree_C, zero_add]
        exact (wtd_rename_le some (fun _ => 0) wz (fun _ => le_rfl) _).trans
          (Finset.sup_le fun _ _ => by simp [Finsupp.weight_apply])
      have h2 : (X none : MvPolynomial (Option (Fin 4)) F).weightedTotalDegree wz ≤ 1 :=
        wtd_X_le wz none
      exact (Nat.add_le_add h1 h2).trans (by norm_num)
  · refine AddMonoidAlgebra.supDegree_add_le.trans (max_le ?_ ?_)
    · exact (wtd_rename_le some (weight u b) wy (fun _ => le_rfl) r4).trans hr4_y
    · refine (weightedTotalDegree_mul_le _ _ _).trans ?_
      have h1 : (C (4 : F) * rename some (initialJetSeparant ξ g) :
          MvPolynomial (Option (Fin 4)) F).weightedTotalDegree wy ≤ Jr - (u + 3 * b) := by
        refine (weightedTotalDegree_mul_le _ _ _).trans ?_
        rw [weightedTotalDegree_C, zero_add]
        exact (wtd_rename_le some (weight u b) wy (fun _ => le_rfl) _).trans hS_y
      have h2 : (X none : MvPolynomial (Option (Fin 4)) F).weightedTotalDegree wy ≤ 0 :=
        wtd_X_le wy none
      exact (Nat.add_le_add h1 h2).trans (by omega)

/-- Clearing the Taylor evaluation identity for any degree-`< k` solution of `g = 0`
with `S(y) ≠ 0`: `S(y)^(extDen l) * c_l = extNum ξ g l (y, z)`. -/
theorem eval_extNum {F : Type*} [Field F] {k : ℕ}
    (hbin : ∀ i : ℕ, 3 < i → i < k → (i.choose 3 : F) ≠ 0)
    (ξ : F) (g : DifferentialPolynomial F 3) (P : Polynomial F)
    (hsol : differentialSpecialization g P = 0)
    (hsep : jetEvaluation (separant g (Fin.last 3)) ξ (polynomialJet ξ P) ≠ 0)
    (l : ℕ) (hl : l < k) :
    let y : Fin 4 → F := polynomialJet (d := 3) ξ P
    let z : F := (Polynomial.taylor ξ P).coeff 4
    let ev : Option (Fin 4) → F := fun o => o.elim z y
    eval y (initialJetSeparant ξ g) ^ extDen l * (Polynomial.taylor ξ P).coeff l =
      eval ev (extNum ξ g l) := by
  intro y z ev
  have hS : eval y (initialJetSeparant ξ g) ≠ 0 := by
    rwa [← aeval_eq_eval, aeval_initialJetSeparant]
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 =>
      simp only [extDen, show (0 : ℕ) ≤ 4 by omega, ↓reduceIte, pow_zero, one_mul, extNum,
        eval_X, ev, Option.elim_some, y]
      exact Polynomial.taylor_coeff ξ P 0
    | 1 =>
      simp only [extDen, show (1 : ℕ) ≤ 4 by omega, ↓reduceIte, pow_zero, one_mul, extNum,
        eval_X, ev, Option.elim_some, y]
      exact Polynomial.taylor_coeff ξ P 1
    | 2 =>
      simp only [extDen, show (2 : ℕ) ≤ 4 by omega, ↓reduceIte, pow_zero, one_mul, extNum,
        eval_X, ev, Option.elim_some, y]
      exact Polynomial.taylor_coeff ξ P 2
    | 3 =>
      simp only [extDen, show (3 : ℕ) ≤ 4 by omega, ↓reduceIte, pow_zero, one_mul, extNum,
        eval_X, ev, Option.elim_some, y]
      exact Polynomial.taylor_coeff ξ P 3
    | 4 =>
      simp only [extDen, show (4 : ℕ) ≤ 4 by omega, ↓reduceIte, pow_zero, one_mul, extNum,
        eval_X, ev, Option.elim_none, z]
    | l + 5 =>
      have hden_ok : ∀ m ∈ ((optionEquivLeft F (Fin (l + 5))
          (universalTaylorResidual (l + 5) ξ g)).coeff (l + 2)).support,
          Finsupp.weight (fun i : Fin (l + 5) => extDen i.val) m ≤ l := fun m hm =>
        extDen_budget (weight_le_of_mem_universalTaylorResidual_coeff (l + 5) ξ g (l + 2) m hm)
      have hcl : ((l + 5).choose 3 : F) ≠ 0 := hbin (l + 5) (by omega) hl
      have hres := solution_taylorCoefficient_residual ξ g P hsol (l + 5) (by omega)
      rw [show l + 5 - 3 = l + 2 by omega] at hres
      have hS_eq : eval ev (rename some (initialJetSeparant ξ g)) =
          eval y (initialJetSeparant ξ g) := by
        rw [eval_rename]; rfl
      have hmap := map_clearedSubstitution (C : F →+* MvPolynomial (Option (Fin 4)) F)
        (eval ev) (rename some (initialJetSeparant ξ g)) (hS_eq ▸ hS)
        (fun i : Fin (l + 5) => extNum ξ g i.val) (fun i => extDen i.val) l
        ((optionEquivLeft F (Fin (l + 5)) (universalTaylorResidual (l + 5) ξ g)).coeff (l + 2))
        hden_ok
      have harg : (fun i : Fin (l + 5) =>
            eval ev (extNum ξ g i.val) /
              eval ev (rename some (initialJetSeparant ξ g)) ^ extDen i.val) =
          (fun i : Fin (l + 5) => (Polynomial.taylor ξ P).coeff i.val) := by
        funext i
        have hi := ih i.val i.isLt (by omega)
        rw [hS_eq]
        exact (div_eq_iff (pow_ne_zero _ hS)).mpr (by rw [← hi, mul_comm])
      have hcomp : eval₂ ((eval ev).comp C)
            (fun i : Fin (l + 5) => (Polynomial.taylor ξ P).coeff i.val)
            ((optionEquivLeft F (Fin (l + 5))
              (universalTaylorResidual (l + 5) ξ g)).coeff (l + 2)) =
          aeval (fun i : Fin (l + 5) => (Polynomial.taylor ξ P).coeff i.val)
            ((optionEquivLeft F (Fin (l + 5))
              (universalTaylorResidual (l + 5) ξ g)).coeff (l + 2)) := by
        have h1 : (eval ev).comp (C : F →+* MvPolynomial (Option (Fin 4)) F) = algebraMap F F := by
          ext a; simp
        rw [h1, aeval_eq_eval₂Hom]; rfl
      conv_rhs => unfold extNum
      rw [map_mul, eval_C, hmap, harg, hcomp, hS_eq]
      have hlin : aeval (fun i : Fin (l + 5) => (Polynomial.taylor ξ P).coeff i.val)
            ((optionEquivLeft F (Fin (l + 5))
              (universalTaylorResidual (l + 5) ξ g)).coeff (l + 2)) =
          -(((l + 5).choose 3 : F) * (Polynomial.taylor ξ P).coeff (l + 5) *
            eval y (initialJetSeparant ξ g)) := by
        have : jetEvaluation (separant g (Fin.last 3)) ξ (polynomialJet ξ P) =
            eval y (initialJetSeparant ξ g) := by
          rw [← aeval_eq_eval, aeval_initialJetSeparant]
        rw [this] at hres
        exact eq_neg_of_add_eq_zero_left hres
      rw [hlin, show extDen (l + 5) = l + 1 by simp [extDen], pow_succ]
      field_simp [hcl]

/-- Helper: `totalDegree` of a product with a nonzero unit over a field is unchanged. -/
private lemma totalDegree_mul_unit {K : Type*} [Field K] {σ : Type*}
    {a : MvPolynomial σ K} {u : (MvPolynomial σ K)ˣ} (ha : a ≠ 0) :
    (a * u.val).totalDegree = a.totalDegree := by
  have hu : u.val ≠ 0 := u.ne_zero
  have hu0 : u.val.totalDegree = 0 := by
    have hinv_ne : (u⁻¹ : (MvPolynomial σ K)ˣ).val ≠ 0 := (u⁻¹).ne_zero
    have hmul : (u.val * (u⁻¹ : (MvPolynomial σ K)ˣ).val).totalDegree = 0 := by
      have : u.val * (u⁻¹ : (MvPolynomial σ K)ˣ).val = 1 := u.mul_inv
      rw [this]; simp
    rw [totalDegree_mul_of_isDomain hu hinv_ne] at hmul
    omega
  rw [totalDegree_mul_of_isDomain ha hu, hu0, add_zero]

/-- Helper: `p` prime in `K[Fin 4]`, `¬ p ∣ S`, `4 ≠ 0` implies `rename some p` and
`C 4 * rename some S * X none + rename some r` are coprime in `K[Option (Fin 4)]`. -/
private lemma coprime_rename_linear {K : Type*} [Field K]
    {p S r : MvPolynomial (Fin 4) K} (hp : Prime p) (hndvd : ¬ p ∣ S) (h4 : (4 : K) ≠ 0) :
    ∀ u v : MvPolynomial (Option (Fin 4)) K,
      rename some p * u + (C (4 : K) * rename some S * X none + rename some r) * v = 0 →
      rename some p ∣ v := by
  let hlin := C (4 : K) * rename some S * X none + rename some r
  have hdvd_eq : ∀ u v, rename some p * u + hlin * v = 0 → rename some p ∣ hlin * v :=
    fun u v huv => ⟨-u, by linear_combination huv⟩
  have hmain : ∀ (d : ℕ) (v : MvPolynomial (Option (Fin 4)) K),
      (optionEquivLeft K (Fin 4) v).natDegree ≤ d →
      Polynomial.C p ∣ (Polynomial.C (C (4 : K) * S) * Polynomial.X + Polynomial.C r) *
        optionEquivLeft K (Fin 4) v →
      Polynomial.C p ∣ optionEquivLeft K (Fin 4) v := by
    intro d
    induction d with
    | zero =>
      intro v hd ⟨w, hw⟩
      set vp := optionEquivLeft K (Fin 4) v
      have hv0 : vp = Polynomial.C (vp.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hc1 := congrArg (fun f : Polynomial _ => f.coeff 1) hw
      rw [hv0] at hc1 ⊢
      have hl : ((Polynomial.C (C (4 : K) * S) * Polynomial.X + Polynomial.C r) *
          Polynomial.C (vp.coeff 0)).coeff 1 = C (4 : K) * S * vp.coeff 0 := by
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_eq_left rfl,
          ite_eq_right one_ne_zero, zero_mul, add_zero]
      rw [hl, Polynomial.coeff_C_mul] at hc1
      have hdvd_c : p ∣ C (4 : K) * S * vp.coeff 0 := ⟨w.coeff 1, hc1⟩
      have hdvd_S : ¬ p ∣ C (4 : K) * S := by
        rintro ⟨q, hq⟩
        apply hndvd
        exact ⟨C (4 : K)⁻¹ * q, by
          have : C (4 : K)⁻¹ * (C (4 : K) * S) = S := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h4, map_one, one_mul]
          rw [← this, hq]; ring⟩
      have hdvd_v0 : p ∣ vp.coeff 0 := (hp.dvd_or_dvd hdvd_c).resolve_left hdvd_S
      obtain ⟨q, hq⟩ := hdvd_v0
      exact ⟨Polynomial.C q, by rw [hq, map_mul]⟩
    | succ d ih =>
      intro v hd ⟨w, hw⟩
      set vp := optionEquivLeft K (Fin 4) v
      by_cases hlt : vp.natDegree ≤ d
      · exact ih v hlt ⟨w, hw⟩
      have hdeg : vp.natDegree = d + 1 := by omega
      have htop := congrArg (fun f : Polynomial _ => f.coeff (d + 2)) hw
      have hlhs :
          ((Polynomial.C (C (4 : K) * S) * Polynomial.X + Polynomial.C r) * vp).coeff (d + 2) =
          C (4 : K) * S * vp.coeff (d + 1) := by
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          show Polynomial.C (C (4 : K) * S) * Polynomial.X * vp =
            Polynomial.C (C (4 : K) * S) * (vp * Polynomial.X) by ring,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : vp.natDegree < d + 2),
          mul_zero, add_zero]
      rw [hlhs, Polynomial.coeff_C_mul] at htop
      have hdvd_S : ¬ p ∣ C (4 : K) * S := by
        rintro ⟨q, hq⟩
        apply hndvd
        exact ⟨C (4 : K)⁻¹ * q, by
          have : C (4 : K)⁻¹ * (C (4 : K) * S) = S := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h4, map_one, one_mul]
          rw [← this, hq]; ring⟩
      obtain ⟨qtop, hqtop⟩ := (hp.dvd_or_dvd ⟨w.coeff (d + 2), htop⟩).resolve_left hdvd_S
      let v'p : Polynomial (MvPolynomial (Fin 4) K) :=
        vp - Polynomial.monomial (d + 1) (vp.coeff (d + 1))
      let v' := (optionEquivLeft K (Fin 4)).symm v'p
      have hv'_eq : optionEquivLeft K (Fin 4) v' = v'p :=
        (optionEquivLeft K (Fin 4)).apply_symm_apply _
      have hv'_deg : v'p.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        simp only [v'p, Polynomial.coeff_sub, Polynomial.coeff_monomial]
        by_cases hme : m = d + 1
        · subst hme; simp
        · rw [Finsupp.single_eq_of_ne hme, sub_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hv'_dvd : Polynomial.C p ∣
          (Polynomial.C (C (4 : K) * S) * Polynomial.X + Polynomial.C r) * v'p := by
        refine ⟨w - (Polynomial.C (C (4 : K) * S) * Polynomial.X + Polynomial.C r) *
            Polynomial.monomial (d + 1) qtop, ?_⟩
        rw [show v'p = vp - Polynomial.monomial (d + 1) (vp.coeff (d + 1)) from rfl,
          mul_sub, hw, hqtop, show Polynomial.monomial (d + 1) (p * qtop) =
            Polynomial.C p * Polynomial.monomial (d + 1) qtop by
              rw [Polynomial.C_mul_monomial]]
        ring
      obtain ⟨q', hq'⟩ := ih v' (by rwa [hv'_eq]) (by rwa [hv'_eq])
      rw [hv'_eq] at hq'
      refine ⟨q' + Polynomial.monomial (d + 1) qtop, ?_⟩
      have hv_split : vp = v'p + Polynomial.monomial (d + 1) (vp.coeff (d + 1)) := by
        dsimp [v'p]; ring
      rw [hv_split, hq', hqtop, mul_add, Polynomial.C_mul_monomial]
  intro u v huv
  have h1 := hdvd_eq u v huv
  obtain ⟨w, hw⟩ := h1
  have hmap := congrArg (optionEquivLeft K (Fin 4)) hw
  rw [map_mul, map_mul, opt_ren_some] at hmap
  have hLopt : optionEquivLeft K (Fin 4) hlin =
      Polynomial.C (C (4 : K) * S) * Polynomial.X + Polynomial.C r := by
    dsimp only [hlin]
    rw [map_add, map_mul, map_mul, opt_ren_some, opt_ren_some, optionEquivLeft_X_none,
      optionEquivLeft_C, ← map_mul]
  rw [hLopt] at hmap
  have hvd := hmain (optionEquivLeft K (Fin 4) v).natDegree v le_rfl
    ⟨optionEquivLeft K (Fin 4) w, hmap⟩
  obtain ⟨q, hq⟩ := hvd
  refine ⟨(optionEquivLeft K (Fin 4)).symm q, (optionEquivLeft K (Fin 4)).injective ?_⟩
  rw [map_mul, (optionEquivLeft K (Fin 4)).apply_symm_apply, hq, opt_ren_some]

/-- Helper: if `(x, z)` lies on the prime component `p ∤ S` and satisfies `4 * S(x) * z + r(x) = 0`,
then `eval (o.elim z x)` kills the kernel of the generic-point map
`Option (Fin 4) → Frac(K[y]/⟨p⟩)`. -/
private lemma eval_eq_zero_of_graph_ker {K : Type u_univ} [Field K]
    {p S r : MvPolynomial (Fin 4) K} (hp : Prime p) (hndvd : ¬ p ∣ S) (h4 : (4 : K) ≠ 0)
    (x : Fin 4 → K) (z : K) (hpx0 : eval x p = 0) (hSx : eval x S ≠ 0)
    (hz_eq : 4 * eval x S * z + eval x r = 0)
    (q : MvPolynomial (Option (Fin 4)) K)
    (hq :
      let _ : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
      let _ : IsDomain (MvPolynomial (Fin 4) K ⧸ Ideal.span {p}) :=
        Ideal.Quotient.isDomain (Ideal.span {p})
      let Ap := MvPolynomial (Fin 4) K ⧸ Ideal.span {p}
      let Kp := FractionRing Ap
      let φp : MvPolynomial (Option (Fin 4)) K →ₐ[K] Kp :=
        aeval fun o => o.elim
          (-(algebraMap Ap Kp (Ideal.Quotient.mk _ r)) /
            algebraMap Ap Kp (Ideal.Quotient.mk _ (C (4 : K) * S)))
          (fun i => algebraMap Ap Kp (Ideal.Quotient.mk _ (X i)))
      φp q = 0) :
    eval (fun o : Option (Fin 4) => o.elim z x) q = 0 := by
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have : IsDomain (MvPolynomial (Fin 4) K ⧸ Ideal.span {p}) :=
    Ideal.Quotient.isDomain (Ideal.span {p})
  let Ap := MvPolynomial (Fin 4) K ⧸ Ideal.span {p}
  let Kp := FractionRing Ap
  let denom : Ap := Ideal.Quotient.mk _ (C (4 : K) * S)
  have hdenom_ne : denom ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    apply hndvd
    exact ⟨C (4 : K)⁻¹ * w, by
      have : C (4 : K)⁻¹ * (C (4 : K) * S) = S := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h4, map_one, one_mul]
      rw [← this, hw]; ring⟩
  let evAp : Ap →+* K := Ideal.Quotient.lift (Ideal.span {p}) (eval x) fun a ha => by
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp ha; simp [hpx0]
  have hevAp_mk : ∀ a : MvPolynomial (Fin 4) K, evAp (Ideal.Quotient.mk _ a) = eval x a :=
    fun _ => rfl
  have hev_denom : evAp denom ≠ 0 := by
    change eval x (C (4 : K) * S) ≠ 0; simp [h4, hSx]
  let Lp := Localization.Away denom
  let evLp : Lp →+* K := IsLocalization.Away.lift denom (IsUnit.mk0 _ hev_denom)
  let toKp : Lp →+* Kp := IsLocalization.Away.lift denom
    (IsUnit.mk0 _ fun h0 => hdenom_ne (IsFractionRing.injective Ap Kp (h0.trans (map_zero _).symm)))
  have htoKp_inj : Function.Injective toKp := by
    intro a b hab
    obtain ⟨⟨a1, ⟨_, n1, rfl⟩⟩, ha1⟩ := IsLocalization.surj (Submonoid.powers denom) a
    obtain ⟨⟨b1, ⟨_, n2, rfl⟩⟩, hb1⟩ := IsLocalization.surj (Submonoid.powers denom) b
    have ha' : toKp a * algebraMap Ap Kp (denom ^ n1) = algebraMap Ap Kp a1 := by
      simpa [toKp, IsLocalization.Away.lift_eq] using congrArg toKp ha1
    have hb' : toKp b * algebraMap Ap Kp (denom ^ n2) = algebraMap Ap Kp b1 := by
      simpa [toKp, IsLocalization.Away.lift_eq] using congrArg toKp hb1
    have hmul : algebraMap Ap Kp (a1 * denom ^ n2) = algebraMap Ap Kp (b1 * denom ^ n1) := by
      rw [map_mul, map_mul, ← ha', ← hb', hab]; ring
    have heq_Ap : a1 * denom ^ n2 = b1 * denom ^ n1 := IsFractionRing.injective Ap Kp hmul
    have hunit : IsUnit (algebraMap Ap Lp (denom ^ (n1 + n2))) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := Lp) denom).pow (n1 + n2)
    refine hunit.mul_right_cancel ?_
    have h1 : a * algebraMap Ap Lp (denom ^ (n1 + n2)) = algebraMap Ap Lp (a1 * denom ^ n2) := by
      rw [pow_add, map_mul, ← mul_assoc, ha1, map_mul]
    have h2 : b * algebraMap Ap Lp (denom ^ (n1 + n2)) = algebraMap Ap Lp (b1 * denom ^ n1) := by
      rw [Nat.add_comm, pow_add, map_mul, ← mul_assoc, hb1, map_mul]
    rw [h1, h2, heq_Ap]
  let φp : MvPolynomial (Option (Fin 4)) K →ₐ[K] Kp :=
    aeval fun o => o.elim
      (-(algebraMap Ap Kp (Ideal.Quotient.mk _ r)) / algebraMap Ap Kp denom)
      (fun i => algebraMap Ap Kp (Ideal.Quotient.mk _ (X i)))
  let ψ : MvPolynomial (Option (Fin 4)) K →+* Lp :=
    eval₂Hom ((algebraMap Ap Lp).comp ((Ideal.Quotient.mk _).comp C))
      fun o => o.elim
        (-(algebraMap Ap Lp (Ideal.Quotient.mk _ r)) * IsLocalization.Away.invSelf (S := Lp) denom)
        (fun i => algebraMap Ap Lp (Ideal.Quotient.mk _ (X i)))
  have hto : toKp (ψ q) = φp q := by
    have h1 : toKp.comp ψ = φp.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [toKp, ψ, φp]; rfl
      · intro o; cases o with
        | none =>
          simp only [RingHom.comp_apply, ψ, eval₂Hom_X', Option.elim_none, map_mul, map_neg,
            toKp, IsLocalization.Away.lift_eq, φp, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            aeval_X, div_eq_mul_inv]
          congr 1
          have hinv := congrArg toKp (IsLocalization.Away.mul_invSelf (S := Lp) denom)
          simp only [map_mul, map_one, toKp, IsLocalization.Away.lift_eq] at hinv
          exact eq_inv_of_mul_eq_one_right hinv
        | some i => simp [toKp, ψ, φp]
    exact congrFun (congrArg DFunLike.coe h1) q
  have hψ0 : ψ q = 0 := htoKp_inj (by rw [hto, hq, map_zero])
  have hev : evLp (ψ q) = eval (fun o : Option (Fin 4) => o.elim z x) q := by
    have h1 : evLp.comp ψ = eval (fun o : Option (Fin 4) => o.elim z x) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, ψ, eval₂Hom_C]
        rw [show evLp (algebraMap Ap Lp (Ideal.Quotient.mk _ (C a))) =
            evAp (Ideal.Quotient.mk _ (C a)) from IsLocalization.Away.lift_eq denom _ _,
          hevAp_mk, eval_C, eval_C]
      · intro o; cases o with
        | none =>
          simp only [RingHom.comp_apply, ψ, eval₂Hom_X', Option.elim_none, map_mul, map_neg,
            eval_X]
          have hinv := congrArg evLp (IsLocalization.Away.mul_invSelf (S := Lp) denom)
          rw [map_mul, map_one] at hinv
          have hld : evLp (algebraMap Ap Lp denom) = 4 * eval x S := by
            rw [show evLp (algebraMap Ap Lp denom) = evAp denom from
              IsLocalization.Away.lift_eq denom _ denom]
            change eval x (C (4 : K) * S) = 4 * eval x S
            simp
          rw [hld] at hinv
          have hd_ne : 4 * eval x S ≠ 0 := mul_ne_zero h4 hSx
          have hz_val : z = -(eval x r) * (4 * eval x S)⁻¹ := by
            rw [eq_mul_inv_iff_mul_eq₀ hd_ne]; linear_combination hz_eq
          have hinv_eq : evLp (IsLocalization.Away.invSelf denom) = (4 * eval x S)⁻¹ :=
            eq_inv_of_mul_eq_one_right hinv
          have hlr : evLp (algebraMap Ap Lp (Ideal.Quotient.mk _ r)) = eval x r := by
            rw [show evLp (algebraMap Ap Lp (Ideal.Quotient.mk _ r)) =
              evAp (Ideal.Quotient.mk _ r) from IsLocalization.Away.lift_eq denom _ _, hevAp_mk]
          rw [hlr, hinv_eq, hz_val]
        | some i =>
          simp only [RingHom.comp_apply, ψ, eval₂Hom_X', Option.elim_some, eval_X]
          rw [show evLp (algebraMap Ap Lp (Ideal.Quotient.mk _ (X i))) =
            evAp (Ideal.Quotient.mk _ (X i)) from IsLocalization.Away.lift_eq denom _ _,
            hevAp_mk, eval_X]
    exact congrFun (congrArg DFunLike.coe h1) q
  rw [← hev, hψ0, map_zero]

/-- Extended regular-pair incidence bound over an algebraically closed field. -/
private theorem extended_regular_card_le_closed {K : Type u_univ} [Field K] [DecidableEq K]
    [IsAlgClosed K] {k n A u b Jr : ℕ}
    (hk : 5 ≤ k) (hkA : k ≤ A) (hAn : A ≤ n) (hu : 0 < u) (_hub : u ≤ b)
    (hw : u + 3 * b ≤ Jr) (hMk : (∏ i : Fin 4, (u + b * i.val)) ≤ k)
    (hchar : ∀ i : Fin 4, ((u + b * i.val : ℕ) : K) ≠ 0)
    (hbin : ∀ i : ℕ, 3 < i → i < k → (i.choose 3 : K) ≠ 0)
    (ξ : K) (dom : Fin n ↪ K) (y : Fin n → K) (hoff : ∀ i, dom i ≠ ξ)
    (g : DifferentialPolynomial K 3) (_hg : g ≠ 0)
    (hwt : g.weightedTotalDegree (jetWeight u b) ≤ Jr)
    (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P.degree < k ∧
      differentialSpecialization g P = 0 ∧
      jetEvaluation (separant g (Fin.last 3)) ξ (polynomialJet ξ P) ≠ 0 ∧
      A ≤ (univ.filter fun i => P.eval (dom i) = y i).card) :
    let w3 := u + 3 * b
    let δ := Jr - w3
    let e := max u (b + δ)
    let M := ∏ i : Fin 4, (u + b * i.val)
    (M : ℚ) * (S.card : ℚ) ≤
      (Jr : ℚ) * (((k * e) ^ 3 + 3 * k * (Jr + b) * (k * e) ^ 2 : ℕ) : ℚ) *
        ((n : ℚ) / A) ^ 3 := by
  classical
  intro w3 δ e M
  by_cases hne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, mul_zero]; positivity
  let w : Fin 4 → ℕ := weight u b
  have hwpos : ∀ i : Fin 4, 0 < w i := fun i => Nat.add_pos_left hu _
  let J := S.image (polynomialJet (d := 3) ξ)
  have hJ_card : J.card = S.card :=
    PolynomialDifferential.card_image_polynomialJet ξ g k hbin S
      (fun P hP => (hS P hP).1) (fun P hP => (hS P hP).2.1) (fun P hP => (hS P hP).2.2.1)
  obtain ⟨γ, U, _, hU_card, hU_mem, hU_fib⟩ := exists_finite_lift w hwpos hchar J
  let g0 := initialJetEquation ξ g
  let S0 := initialJetSeparant ξ g
  let g0L := pullback w γ g0
  let S0L := pullback w γ S0
  have hdeg_g0 : g0L.totalDegree ≤ Jr :=
    (totalDegree_pullback_le w γ g0).trans ((initial ξ g u b).trans hwt)
  have hg0L_ne : g0L ≠ 0 := by
    intro h0
    have h1 := pullback_injective w hwpos γ (h0.trans (map_zero _).symm)
    obtain ⟨P0, hP0⟩ := hne
    exact initialJetEquation_ne_zero_of_initialJetSeparant_ne_zero ξ g
      (fun hs0 => (hS P0 hP0).2.2.1 (by rw [← aeval_initialJetSeparant, hs0, map_zero])) h1
  have hex : ∀ x ∈ U, ∃ P ∈ S, polynomialJet (d := 3) ξ P = powerMap w γ x :=
    fun x hx => mem_image.mp ((hU_mem x).mp hx)
  choose! px hpx_mem hpx_jet using hex
  let pbOpt : MvPolynomial (Option (Fin 4)) K →ₐ[K] MvPolynomial (Option (Fin 4)) K :=
    aeval fun o => match o with | none => X none | some i => X (some i) ^ w i + C (γ i)
  have hpb_eval : ∀ x z (q : MvPolynomial (Option (Fin 4)) K),
      eval (fun o : Option (Fin 4) => o.elim z x) (pbOpt q) =
      eval (fun o : Option (Fin 4) => o.elim z (powerMap w γ x)) q := by
    intro x z q
    induction q using MvPolynomial.induction_on with
    | C a => simp [pbOpt]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p o hp =>
      cases o with
      | none => rw [map_mul, map_mul, hp]; simp [pbOpt]
      | some i => rw [map_mul, map_mul, hp]; simp [pbOpt, powerMap]
  have hpb_rename : ∀ q : MvPolynomial (Fin 4) K,
      pbOpt (rename some q) = rename some (pullback w γ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [pbOpt, pullback]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, map_mul]; simp [pbOpt, pullback]
  let r4 : MvPolynomial (Fin 4) K :=
    (optionEquivLeft K (Fin 4) (universalTaylorResidual 4 ξ g)).coeff 1
  let r4L := pullback w γ r4
  let hL := C (4 : K) * rename some S0L * X none + rename some r4L
  have hL_eq : pbOpt (extLinearEq ξ g) = hL := by
    unfold extLinearEq
    simp only [map_add, map_mul, aeval_C, aeval_X, pbOpt, hpb_rename]
    change rename some r4L + C (4 : K) * rename some S0L * X none = hL
    dsimp [hL]; ring
  have hL_bid : hL ∈ restrictBidegree (Fin 4) K 1 (Jr + b) := by
    rw [← hL_eq]
    obtain ⟨hz1, hy1⟩ := extLinearEq_bidegree_le hw ξ g hwt
    exact wtd_le_mem_bidegree ((wtd_pbOpt_z_le w γ _).trans hz1)
      ((wtd_pbOpt_le w γ _).trans hy1)
  have h4_ne : (4 : K) ≠ 0 := by simpa using hbin 4 (by omega) hk
  have he_pos : 0 < e := lt_of_lt_of_le hu (le_max_left _ _)
  let embPt : (Fin 4 → K) → K → (bidegreeExponents (Fin 4) 1 e → K) :=
    fun x z m => eval (fun o : Option (Fin 4) => o.elim z x) (monomial m.val 1)
  have hemb_eval : ∀ x z q, aeval (embPt x z) q =
      eval (fun o : Option (Fin 4) => o.elim z x) (bidegreeMap (Fin 4) K 1 e q) := by
    intro x z q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p m hp =>
      rw [map_mul, map_mul, hp, aeval_X, bidegreeMap_X, eval_mul]
  let zVal : (Fin 4 → K) → K := fun x => (Polynomial.taylor ξ (px x)).coeff 4
  let Uemb : Finset (bidegreeExponents (Fin 4) 1 e → K) := U.image fun x => embPt x (zVal x)
  have hemb_inj : Set.InjOn (fun x => embPt x (zVal x)) (U : Set (Fin 4 → K)) := by
    intro x1 _ x2 _ he
    funext i
    have hm : Finsupp.single (some i) (1 : ℕ) ∈ bidegreeExponents (Fin 4) 1 e := by
      rw [mem_bidegreeExponents]
      refine ⟨by simp, ?_⟩
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simpa [Finsupp.some_apply] using Nat.succ_le_of_lt he_pos
    have hval := congrFun he ⟨Finsupp.single (some i) 1, hm⟩
    have hev : ∀ x : Fin 4 → K, embPt x (zVal x) ⟨Finsupp.single (some i) 1, hm⟩ = x i := by
      intro x
      simp [embPt, eval_monomial]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj])
        (fun h => absurd (mem_univ i) h)]
      simp
    dsimp only at hval
    rw [hev x1, hev x2] at hval; exact hval
  have hUemb_card : Uemb.card = U.card := card_image_of_injOn hemb_inj
  -- Map each embedded point back to its source `x ∈ U`.
  let srcOf : (bidegreeExponents (Fin 4) 1 e → K) → (Fin 4 → K) :=
    Function.invFunOn (fun x => embPt x (zVal x)) U
  have hsrc_mem : ∀ pt ∈ Uemb, srcOf pt ∈ U := fun pt hpt =>
    Function.invFunOn_mem (mem_image.mp hpt)
  have hsrc_eq : ∀ pt ∈ Uemb, embPt (srcOf pt) (zVal (srcOf pt)) = pt := fun pt hpt =>
    Function.invFunOn_eq (mem_image.mp hpt)
  have hsrc_emb : ∀ x ∈ U, srcOf (embPt x (zVal x)) = x := fun x hx =>
    hemb_inj (hsrc_mem _ (mem_image_of_mem _ hx)) hx (hsrc_eq _ (mem_image_of_mem _ hx))
  obtain ⟨nf, hnf_prime, hnf_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors g0L hg0L_ne
  let fac : Finset (MvPolynomial (Fin 4) K) := nf.toFinset.filter (fun p => ¬ p ∣ S0L)
  have hfac_deg : (∑ p ∈ fac, p.totalDegree) ≤ Jr := by
    refine le_trans ?_ hdeg_g0
    have hdeg_prod : nf.prod.totalDegree = g0L.totalDegree := by
      obtain ⟨u0, hu0⟩ := hnf_assoc
      have hne_p : nf.prod ≠ 0 := fun h0 => hg0L_ne (by rw [← hu0, h0, zero_mul])
      rw [← hu0, totalDegree_mul_unit hne_p]
    have hsum_nf : ∀ (s : Multiset (MvPolynomial (Fin 4) K)),
        (∀ a ∈ s, a ≠ 0) → (s.map totalDegree).sum = s.prod.totalDegree := by
      intro s; induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
        have hs0 : ∀ b ∈ s, b ≠ 0 := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
        have hsp : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => hs0 0 h0 rfl
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
          totalDegree_mul_of_isDomain ha hsp, ih hs0]
    rw [← hdeg_prod, ← hsum_nf nf (fun a ha => (hnf_prime a ha).ne_zero)]
    have h1 : ∑ p ∈ fac, p.totalDegree ≤ ∑ p ∈ nf.toFinset, p.totalDegree :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h2 : (nf.toFinset.val.map totalDegree).sum ≤ (nf.map totalDegree).sum := by
      obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le nf)
      change (nf.dedup.map totalDegree).sum ≤ (nf.map totalDegree).sum
      conv_rhs => rw [ht]
      rw [Multiset.map_add, Multiset.sum_add]
      exact Nat.le_add_right _ _
    exact h1.trans h2
  let Rrat : ℚ := rate n A k 1
  have hR_ge1 : 1 ≤ Rrat := rate_one_le (by omega) hkA hAn one_pos
  have hM_le_R : (M : ℚ) ≤ Rrat := by
    dsimp [Rrat, rate]
    have hApos : (0 : ℚ) < A := by exact_mod_cast (show 0 < A by omega)
    rw [le_div_iff₀ hApos]
    have hMA : M * A ≤ k * n * 1 := by
      calc M * A ≤ k * A := Nat.mul_le_mul_right A hMk
        _ ≤ k * n := Nat.mul_le_mul_left k hAn
        _ = k * n * 1 := (mul_one _).symm
    exact_mod_cast hMA
  -- Prime ideal `Q_p` for each prime factor `p ∈ fac`.
  let mkQp : ∀ (p : MvPolynomial (Fin 4) K), Prime p →
      Ideal (MvPolynomial (bidegreeExponents (Fin 4) 1 e) K) :=
    fun p hp =>
      letI : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
      letI : IsDomain (MvPolynomial (Fin 4) K ⧸ Ideal.span {p}) :=
        Ideal.Quotient.isDomain (Ideal.span {p})
      let Ap := MvPolynomial (Fin 4) K ⧸ Ideal.span {p}
      let Kp := FractionRing Ap
      let φp : MvPolynomial (Option (Fin 4)) K →ₐ[K] Kp :=
        aeval fun o => o.elim
          (-(algebraMap Ap Kp (Ideal.Quotient.mk _ r4L)) /
            (algebraMap Ap Kp (Ideal.Quotient.mk _ (C (4 : K) * S0L))))
          (fun i => algebraMap Ap Kp (Ideal.Quotient.mk _ (X i)))
      (RingHom.ker φp.toRingHom).comap (bidegreeMap (Fin 4) K 1 e)
  have hfac_bound : ∀ p (hp : p ∈ fac),
      ((Uemb.filter (· ∈ zeroLocus K (mkQp p (hnf_prime p
        (Multiset.mem_toFinset.mp (mem_filter.mp hp).1))))).card : ℚ) ≤
      (p.totalDegree : ℚ) * (((k * e) ^ 3 + 3 * k * (Jr + b) * (k * e) ^ 2 : ℕ) : ℚ) *
        ((n : ℚ) / A) ^ 3 := by
    intro p hp
    have hmem_nf := Multiset.mem_toFinset.mp (mem_filter.mp hp).1
    have hndvd : ¬ p ∣ S0L := (mem_filter.mp hp).2
    have hprime_p : Prime p := hnf_prime p hmem_nf
    have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hprime_p.ne_zero).mpr hprime_p
    have : IsDomain (MvPolynomial (Fin 4) K ⧸ Ideal.span {p}) :=
      Ideal.Quotient.isDomain (Ideal.span {p})
    let Ap := MvPolynomial (Fin 4) K ⧸ Ideal.span {p}
    let Kp := FractionRing Ap
    let denom : Ap := Ideal.Quotient.mk _ (C (4 : K) * S0L)
    have hdenom_ne : denom ≠ 0 := by
      intro h0
      have hmem : C (4 : K) * S0L ∈ Ideal.span {p} := Ideal.Quotient.eq_zero_iff_mem.mp h0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      apply hndvd
      exact ⟨C (4 : K)⁻¹ * q, by
        have : C (4 : K)⁻¹ * (C (4 : K) * S0L) = S0L := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h4_ne, map_one, one_mul]
        rw [← this, hq]; ring⟩
    let φp : MvPolynomial (Option (Fin 4)) K →ₐ[K] Kp :=
      aeval fun o => o.elim
        (-(algebraMap Ap Kp (Ideal.Quotient.mk _ r4L)) / algebraMap Ap Kp denom)
        (fun i => algebraMap Ap Kp (Ideal.Quotient.mk _ (X i)))
    let Ip := RingHom.ker φp.toRingHom
    let Qp : Ideal (MvPolynomial (bidegreeExponents (Fin 4) 1 e) K) := mkQp p hprime_p
    have : Ip.IsPrime := RingHom.ker_isPrime _
    have : Qp.IsPrime := Ideal.IsPrime.comap _
    have hφ_ren : ∀ f : MvPolynomial (Fin 4) K,
        φp (rename some f) = algebraMap Ap Kp (Ideal.Quotient.mk _ f) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp [φp]; rfl
      | add f1 f2 h1 h2 => simp [map_add, h1, h2]
      | mul_X f1 i h1 => simp [map_mul, h1, φp]
    have hle_span :
        Ideal.span ({rename some p, hL} : Set (MvPolynomial (Option (Fin 4)) K)) ≤ Ip := by
      rw [Ideal.span_le]
      rintro q (rfl | rfl)
      · change φp (rename some p) = 0
        rw [hφ_ren, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
      · change φp hL = 0
        have hden_Kp : algebraMap Ap Kp denom ≠ 0 := fun h0 =>
          hdenom_ne (IsFractionRing.injective Ap Kp (h0.trans (map_zero _).symm))
        have hterm1 : φp (C (4 : K) * rename some S0L) = algebraMap Ap Kp denom := by
          rw [show C (4 : K) * rename some S0L = rename some (C (4 : K) * S0L) by simp, hφ_ren]
        simp only [hL, map_add, map_mul, hterm1, hφ_ren]
        simp only [φp, aeval_X, Option.elim_none]
        change algebraMap Ap Kp denom *
          (-(algebraMap Ap Kp (Ideal.Quotient.mk _ r4L)) / algebraMap Ap Kp denom) +
          algebraMap Ap Kp (Ideal.Quotient.mk _ r4L) = 0
        rw [mul_div_cancel₀ _ hden_Kp]; ring
    have hcomap_le : (Ideal.span {rename some p, hL}).comap (bidegreeMap (Fin 4) K 1 e) ≤ Qp :=
      Ideal.comap_mono hle_span
    have hcop := coprime_rename_linear (r := r4L) hprime_p hndvd h4_ne
    have hdim_p : (affineHilbertPolynomial (Ideal.span {p})).natDegree = 3 := by
      have hne_top : Ideal.span {p} ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
      have h := natDegree_affineHilbertPolynomial_span_singleton_add_one hprime_p.ne_zero hne_top
      rw [Nat.card_fin] at h; omega
    have hdim_Ip_ge : 3 ≤ (affineHilbertPolynomial Ip).natDegree := by
      have hle_hf : ∀ N : ℕ, affineHilbertFunction (Ideal.span {p}) N ≤
          affineHilbertFunction Ip N := by
        intro N
        let f : (MvPolynomial (Fin 4) K ⧸ Ideal.span {p}) →ₐ[K]
            (MvPolynomial (Option (Fin 4)) K ⧸ Ip) :=
          Ideal.Quotient.liftₐ (Ideal.span {p})
            ((Ideal.Quotient.mkₐ K Ip).comp (rename some)) fun a ha => by
              rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
                Ideal.Quotient.eq_zero_iff_mem]
              change φp (rename some a) = 0
              rw [hφ_ren, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        have hf_inj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          intro a ha
          obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
          have : rename some q ∈ Ip := Ideal.Quotient.eq_zero_iff_mem.mp ha
          change φp (rename some q) = 0 at this
          rw [hφ_ren] at this
          exact IsFractionRing.injective Ap Kp (this.trans (map_zero _).symm)
        let L := f.toLinearMap.domRestrict (quotientDegreeLE (Ideal.span {p}) N)
        have hL_range : ∀ x : quotientDegreeLE (Ideal.span {p}) N,
            L x ∈ quotientDegreeLE Ip N := by
          intro x
          obtain ⟨q, hq, hqx⟩ := mem_quotientDegreeLE.mp x.2
          rw [LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply, ← hqx]
          refine mem_quotientDegreeLE.mpr ⟨rename some q, ?_, rfl⟩
          exact (totalDegree_rename_le some q).trans hq
        let L' := L.codRestrict (quotientDegreeLE Ip N) hL_range
        exact LinearMap.finrank_le_finrank_of_injective (f := L') fun x y hxy =>
          Subtype.ext (hf_inj (congrArg Subtype.val hxy))
      by_contra hlt; push Not at hlt
      have hev := (eventually_eval_affineHilbertPolynomial (Ideal.span {p})).and
        (eventually_eval_affineHilbertPolynomial Ip)
      have hpos := leadingCoeff_affineHilbertPolynomial_pos (I := Ideal.span {p})
        (Ideal.IsPrime.ne_top inferInstance)
      have hdiff_deg : (affineHilbertPolynomial (Ideal.span {p}) -
          affineHilbertPolynomial Ip).natDegree = 3 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdim_p]
      have hdiff_lc : 0 < (affineHilbertPolynomial (Ideal.span {p}) -
          affineHilbertPolynomial Ip).leadingCoeff := by
        rw [Polynomial.leadingCoeff_sub_of_degree_lt
          (Polynomial.degree_lt_degree (by omega))]
        exact hpos
      have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
        (P := affineHilbertPolynomial (Ideal.span {p}) - affineHilbertPolynomial Ip)
        (by
          rw [Polynomial.degree_eq_natDegree (fun h0 => by
            rw [h0, Polynomial.natDegree_zero] at hdiff_deg; omega), hdiff_deg]
          decide) hdiff_lc.le
      obtain ⟨N, hN1, hN2⟩ := (hev.and
        ((htend.comp tendsto_natCast_atTop_atTop).eventually
          (Filter.eventually_gt_atTop (0 : ℚ)))).exists
      have hleN : (affineHilbertFunction (Ideal.span {p}) N : ℚ) ≤
          (affineHilbertFunction Ip N : ℚ) := by exact_mod_cast hle_hf N
      rw [← hN1.1, ← hN1.2] at hleN
      simp only [Function.comp_apply, Polynomial.eval_sub] at hN2
      linarith
    have hdim_eq_Ip : (affineHilbertPolynomial Qp).natDegree =
        (affineHilbertPolynomial Ip).natDegree :=
      natDegree_affineHilbertPolynomial_comap_bidegreeMap one_pos he_pos Ip
    have hhf_ub : ∀ᶠ N : ℕ in Filter.atTop,
        (affineHilbertFunction Qp N : ℚ) ≤
          (pairHilbertPoly 1 e p.totalDegree (Jr + b)).eval (N : ℚ) := by
      filter_upwards [Filter.eventually_ge_atTop (max 1 (p.totalDegree + (Jr + b)))] with N hN
      have h1 : 1 ≤ N := (le_max_left _ _).trans hN
      have hv : p.totalDegree + (Jr + b) ≤ e * N :=
        ((le_max_right _ _).trans hN).trans (Nat.le_mul_of_pos_left N he_pos)
      rw [eval_pairHilbertPoly_natCast 1 e p.totalDegree (Jr + b) N hv, Nat.cast_le]
      have hm1 : affineHilbertFunction Qp N ≤
          affineHilbertFunction ((Ideal.span {rename some p, hL}).comap
            (bidegreeMap (Fin 4) K 1 e)) N := by
        let qmap : (MvPolynomial (bidegreeExponents (Fin 4) 1 e) K ⧸
            (Ideal.span {rename some p, hL}).comap (bidegreeMap (Fin 4) K 1 e)) →ₐ[K]
            (MvPolynomial (bidegreeExponents (Fin 4) 1 e) K ⧸ Qp) :=
          Ideal.Quotient.liftₐ _ (Ideal.Quotient.mkₐ K Qp) fun a ha => by
            rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
            exact hcomap_le ha
        let L := (qmap.toLinearMap.domRestrict
          (quotientDegreeLE ((Ideal.span {rename some p, hL}).comap
            (bidegreeMap (Fin 4) K 1 e)) N)).codRestrict
          (quotientDegreeLE Qp N) (fun x => by
            obtain ⟨q, hq, hqx⟩ := mem_quotientDegreeLE.mp x.2
            rw [LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply, ← hqx]
            exact mem_quotientDegreeLE.mpr ⟨q, hq, rfl⟩)
        exact LinearMap.finrank_le_finrank_of_surjective (f := L) fun y => by
          obtain ⟨q, hq, hqy⟩ := mem_quotientDegreeLE.mp y.2
          refine ⟨⟨Ideal.Quotient.mk _ q, mem_quotientDegreeLE.mpr ⟨q, hq, rfl⟩⟩,
            Subtype.ext hqy⟩
      have hm2 := (affineHilbertFunction_comap_bidegreeMap_le
        (Ideal.span {rename some p, hL}) 1 e N).trans
        (finrank_quotientBidegreeLE_pair_le hprime_p.ne_zero hcop hL_bid (by omega) hv)
      exact hm1.trans (by simpa [Nat.card_fin] using hm2)
    have hdim_le : (affineHilbertPolynomial Qp).natDegree ≤ 3 := by
      by_contra hgt; push Not at hgt
      set d := (affineHilbertPolynomial Qp).natDegree
      have hpos := leadingCoeff_affineHilbertPolynomial_pos (I := Qp)
        (by
          intro htop
          change 3 < (affineHilbertPolynomial Qp).natDegree at hgt
          rw [htop, affineHilbertPolynomial_top, Polynomial.natDegree_zero] at hgt; omega)
      have hdR : (pairHilbertPoly 1 e p.totalDegree (Jr + b)).natDegree < d :=
        (natDegree_pairHilbertPoly_le 1 e p.totalDegree (Jr + b)).trans_lt hgt
      have hdiff_lc : 0 < (affineHilbertPolynomial Qp -
          pairHilbertPoly 1 e p.totalDegree (Jr + b)).leadingCoeff := by
        rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hdR)]
        exact hpos
      have hdiff_deg : 0 < (affineHilbertPolynomial Qp -
          pairHilbertPoly 1 e p.totalDegree (Jr + b)).natDegree := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdR]; omega
      have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
        (P := affineHilbertPolynomial Qp - pairHilbertPoly 1 e p.totalDegree (Jr + b))
        (by
          rw [Polynomial.degree_eq_natDegree (fun h0 => by
            rw [h0, Polynomial.natDegree_zero] at hdiff_deg; omega)]
          exact_mod_cast hdiff_deg) hdiff_lc.le
      obtain ⟨N, ⟨hN1, hN2⟩, hN3⟩ :=
        (((eventually_eval_affineHilbertPolynomial Qp).and hhf_ub).and
          ((htend.comp tendsto_natCast_atTop_atTop).eventually
            (Filter.eventually_gt_atTop (0 : ℚ)))).exists
      rw [← hN1] at hN2; simp only [Function.comp_apply, Polynomial.eval_sub] at hN3; linarith
    have hdim_Qp : (affineHilbertPolynomial Qp).natDegree = 3 := by omega
    have hdeg_Qp : affineDegree Qp ≤
        ((p.totalDegree * (e ^ 3 + 3 * (Jr + b) * e ^ 2) : ℕ) : ℚ) := by
      refine (affineDegree_le_of_eventually_affineHilbertFunction_le hdim_Qp
        (natDegree_pairHilbertPoly_le 1 e p.totalDegree (Jr + b)) hhf_ub).trans_eq ?_
      rw [coeff_pairHilbertPoly_three]; norm_num; ring
    -- Apply `LocalIncidence.card_le_of_large` to `Sp := Uemb.filter (· ∈ zeroLocus K Qp)`.
    let Sp := Uemb.filter (· ∈ zeroLocus K Qp)
    let rel := fun (pt : bidegreeExponents (Fin 4) 1 e → K) (i : Fin n) =>
      (px (srcOf pt)).eval (dom i) = y i
    have ht : ∀ T ⊆ Sp, Rrat < (T.card : ℚ) → LocalIncidence.LocalCuts rel A Rrat T := by
      intro T hT hTcard
      have hM_lt : M < T.card := by exact_mod_cast hM_le_R.trans_lt hTcard
      have htwo : ∃ a ∈ T, ∃ c' ∈ T,
          polynomialJet (d := 3) ξ (px (srcOf a)) ≠ polynomialJet (d := 3) ξ (px (srcOf c')) := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        refine ⟨a, ha, ?_⟩
        by_contra! he
        have hsub : T.image srcOf ⊆
            U.filter (fun x => powerMap w γ x = polynomialJet (d := 3) ξ (px (srcOf a))) := by
          intro z hz
          obtain ⟨pt, hpt, rfl⟩ := mem_image.mp hz
          have hptU : pt ∈ Uemb := (mem_filter.mp (hT hpt)).1
          refine mem_filter.mpr ⟨hsrc_mem pt hptU, ?_⟩
          rw [← hpx_jet (srcOf pt) (hsrc_mem pt hptU), he pt hpt]
        have hinj : Set.InjOn srcOf (T : Set _) := fun x hx z hz hxz => by
          have hxU := (mem_filter.mp (hT hx)).1
          have hzU := (mem_filter.mp (hT hz)).1
          rw [← hsrc_eq x hxU, ← hsrc_eq z hzU, hxz]
        have hfib_eq := hU_fib (powerMap w γ (srcOf a))
          ((hU_mem (srcOf a)).mp (hsrc_mem a (mem_filter.mp (hT ha)).1))
        have hcard_eq : (U.filter fun x =>
            powerMap w γ x = polynomialJet (d := 3) ξ (px (srcOf a))).card ≤ ∏ i, w i := by
          rw [← hfib_eq]
          refine Finset.card_le_card_of_injOn id (fun x hx => ?_) (fun _ _ _ _ h => h)
          simp only [mem_coe, mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans (hpx_jet (srcOf a) (hsrc_mem a (mem_filter.mp (hT ha)).1))⟩
        have hle : T.card ≤ ∏ i, w i :=
          (card_image_of_injOn hinj).symm.trans_le ((card_le_card hsub).trans hcard_eq)
        have hM_eq : (∏ i, w i) = M := rfl
        omega
      let pins := univ.filter fun i : Fin n => ∀ pt ∈ T, rel pt i
      have hpin : ∀ pt ∈ T, ∀ i ∈ pins, (px (srcOf pt)).eval (dom i) = y i :=
        fun pt hpt i hi => (mem_filter.mp hi).2 pt hpt
      have hpins_lt : pins.card < k := by
        obtain ⟨a, ha, c', hc', hne'⟩ := htwo
        by_contra! hge
        have haU := (mem_filter.mp (hT ha)).1
        have hcU := (mem_filter.mp (hT hc')).1
        have heq := Polynomial.eq_of_degree_sub_lt_of_eval_index_eq
          pins dom.injective.injOn ((Polynomial.degree_sub_le _ _).trans_lt
            ((max_lt (hS _ (hpx_mem _ (hsrc_mem a haU))).1
              (hS _ (hpx_mem _ (hsrc_mem c' hcU))).1).trans_le (Nat.cast_le.mpr hge)))
          (fun i hi => (hpin a ha i hi).trans (hpin c' hc' i hi).symm)
        exact hne' (congrArg (polynomialJet (d := 3) ξ) heq)
      let s := pins.image dom
      have hs : s.card = pins.card := card_image_of_injective pins dom.injective
      have hout : ξ ∉ s := by
        rintro h; obtain ⟨i, _, hi⟩ := mem_image.mp h; exact hoff i hi
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      let vals : s → K := fun z => y (Function.invFun dom z.val)
      have hval : ∀ pt ∈ T, ∀ z : s, (px (srcOf pt)).eval z.val = vals z := by
        intro pt hpt z
        obtain ⟨i, hi, he⟩ := mem_image.mp z.property
        dsimp [vals]; rw [← he, Function.leftInverse_invFun dom.injective i]
        exact hpin pt hpt i hi
      let l := k - s.card
      have hl_pos : 0 < l := by omega
      have hl_le : l ≤ k := Nat.sub_le k s.card
      choose ac cc happ using fun i => PinnedTaylor.eval_affine k hout (dom i) vals
      let Hden := extDen (l - 1)
      let cutOpt : Fin n → MvPolynomial (Option (Fin 4)) K := fun i =>
        pbOpt ((∑ j : Fin l, C (ac i j) * extNum ξ g j.val *
            rename some (initialJetSeparant ξ g) ^ (Hden - extDen j.val)) +
          C (cc i - y i) * rename some (initialJetSeparant ξ g) ^ Hden)
      have hcut_bid : ∀ i, cutOpt i ∈ restrictBidegree (Fin 4) K l (l * e) := by
        intro i
        let wz : Option (Fin 4) → ℕ := fun o => o.elim 1 (fun _ => 0)
        let wy : Option (Fin 4) → ℕ := fun o => o.elim 0 (fun j => u + b * j.val)
        have hS_z : (rename some (initialJetSeparant ξ g) :
            MvPolynomial (Option (Fin 4)) K).weightedTotalDegree wz ≤ 0 :=
          (wtd_rename_le some (fun _ => 0) wz (fun _ => le_rfl) _).trans
            (Finset.sup_le fun _ _ => by simp [Finsupp.weight_apply])
        have hS_y : (rename some (initialJetSeparant ξ g) :
            MvPolynomial (Option (Fin 4)) K).weightedTotalDegree wy ≤ δ := by
          have hsep := weightedTotalDegree_pderiv_le_sub (jetWeight u b) (some (Fin.last 3)) g
          have hj3 : jetWeight u b (some (Fin.last 3)) = u + 3 * b := by
            simp [jetWeight, jetDegreeWeight, indexWeight]; ring
          rw [hj3] at hsep
          exact (wtd_rename_le some (weight u b) wy (fun _ => le_rfl) _).trans
            ((initial ξ (separant g (Fin.last 3)) u b).trans
              (hsep.trans (Nat.sub_le_sub_right hwt _)))
        let sumPoly : MvPolynomial (Option (Fin 4)) K :=
          (∑ j : Fin l, C (ac i j) * extNum ξ g j.val *
              rename some (initialJetSeparant ξ g) ^ (Hden - extDen j.val)) +
            C (cc i - y i) * rename some (initialJetSeparant ξ g) ^ Hden
        have hz_sum : sumPoly.weightedTotalDegree wz ≤ l := by
          refine AddMonoidAlgebra.supDegree_add_le.trans (max_le ?_ ?_)
          · refine AddMonoidAlgebra.supDegree_sum_le.trans (Finset.sup_le fun j _ => ?_)
            refine (weightedTotalDegree_mul_le _ _ _).trans ?_
            have h1 : (C (ac i j) * extNum ξ g j.val).weightedTotalDegree wz ≤ l := by
              refine (weightedTotalDegree_mul_le _ _ _).trans ?_
              rw [weightedTotalDegree_C, zero_add]
              exact Finset.sup_le fun m hm => by
                have hb := (extNum_bidegree_le hw ξ g hwt j.val m hm).1
                have heq : Finsupp.weight wz m = m none := by
                  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
                  simp [wz]
                rw [heq]; have := j.isLt; split_ifs at hb <;> omega
            have h2 : (rename some (initialJetSeparant ξ g) ^
                (Hden - extDen j.val)).weightedTotalDegree wz ≤ 0 :=
              (weightedTotalDegree_pow_le wz (rename some (initialJetSeparant ξ g))
                (Hden - extDen j.val)).trans (by simpa using Nat.mul_le_mul_left _ hS_z)
            exact (Nat.add_le_add h1 h2).trans (by rw [add_zero])
          · refine (weightedTotalDegree_mul_le _ _ _).trans ?_
            rw [weightedTotalDegree_C, zero_add]
            have h2 : (rename some (initialJetSeparant ξ g) ^ Hden).weightedTotalDegree wz ≤ 0 :=
              (weightedTotalDegree_pow_le wz (rename some (initialJetSeparant ξ g))
                Hden).trans (by simpa using Nat.mul_le_mul_left _ hS_z)
            exact h2.trans (Nat.zero_le l)
        have hue : u ≤ e := le_max_left _ _
        have hbe : b + δ ≤ e := le_max_right _ _
        have hH_le : Hden ≤ l - 1 := by
          dsimp [Hden, extDen]; split_ifs <;> omega
        have hule : u + (l - 1) * b + Hden * δ ≤ l * e := by
          have h1 : (l - 1) * b + Hden * δ ≤ (l - 1) * (b + δ) := by
            rw [mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right δ hH_le) _
          have h2 : (l - 1) * (b + δ) ≤ (l - 1) * e := Nat.mul_le_mul_left _ hbe
          calc u + (l - 1) * b + Hden * δ
              = u + ((l - 1) * b + Hden * δ) := by rw [add_assoc]
            _ ≤ e + (l - 1) * e := Nat.add_le_add hue (h1.trans h2)
            _ = l * e := by
                have : 1 + (l - 1) = l := by omega
                calc e + (l - 1) * e = (1 + (l - 1)) * e := by rw [add_mul, one_mul]
                  _ = l * e := by rw [this]
        have hy_sum : sumPoly.weightedTotalDegree wy ≤ l * e := by
          refine AddMonoidAlgebra.supDegree_add_le.trans (max_le ?_ ?_)
          · refine AddMonoidAlgebra.supDegree_sum_le.trans (Finset.sup_le fun j _ => ?_)
            refine (weightedTotalDegree_mul_le _ _ _).trans ?_
            have h1 : (C (ac i j) * extNum ξ g j.val).weightedTotalDegree wy ≤
                u + j.val * b + extDen j.val * δ := by
              refine (weightedTotalDegree_mul_le _ _ _).trans ?_
              rw [weightedTotalDegree_C, zero_add]
              exact Finset.sup_le fun m hm => by
                have hb := (extNum_bidegree_le hw ξ g hwt j.val m hm).2
                have heq : Finsupp.weight wy m = ∑ t : Fin 4, (u + b * t.val) * m (some t) := by
                  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
                  simp [wy, smul_eq_mul, mul_comm]
                rw [heq]; exact hb
            have h2 : (rename some (initialJetSeparant ξ g) ^
                (Hden - extDen j.val)).weightedTotalDegree wy ≤ (Hden - extDen j.val) * δ :=
              (weightedTotalDegree_pow_le wy (rename some (initialJetSeparant ξ g))
                (Hden - extDen j.val)).trans (Nat.mul_le_mul_left _ hS_y)
            have hden_j : extDen j.val ≤ Hden := by
              have := j.isLt; dsimp [Hden, extDen]; split_ifs <;> omega
            have hsum_d : extDen j.val * δ + (Hden - extDen j.val) * δ = Hden * δ := by
              rw [← add_mul, Nat.add_sub_cancel' hden_j]
            have hjl : j.val ≤ l - 1 := by have := j.isLt; omega
            calc (C (ac i j) * extNum ξ g j.val).weightedTotalDegree wy +
                    (rename some (initialJetSeparant ξ g) ^
                      (Hden - extDen j.val)).weightedTotalDegree wy
                ≤ (u + j.val * b + extDen j.val * δ) + (Hden - extDen j.val) * δ :=
                    Nat.add_le_add h1 h2
              _ = u + j.val * b + (extDen j.val * δ + (Hden - extDen j.val) * δ) := by
                    rw [add_assoc]
              _ = u + j.val * b + Hden * δ := by rw [hsum_d]
              _ ≤ u + (l - 1) * b + Hden * δ :=
                    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right b hjl) u) _
              _ ≤ l * e := hule
          · refine (weightedTotalDegree_mul_le _ _ _).trans ?_
            rw [weightedTotalDegree_C, zero_add]
            have h2 : (rename some (initialJetSeparant ξ g) ^ Hden).weightedTotalDegree wy ≤
                Hden * δ :=
              (weightedTotalDegree_pow_le wy (rename some (initialJetSeparant ξ g))
                Hden).trans (Nat.mul_le_mul_left _ hS_y)
            exact h2.trans ((Nat.le_add_left _ (u + (l - 1) * b)).trans hule)
        exact wtd_le_mem_bidegree ((wtd_pbOpt_z_le w γ sumPoly).trans hz_sum)
          ((wtd_pbOpt_le w γ sumPoly).trans hy_sum)
      choose cutLift hcutLift_map hcutLift_deg using fun i =>
        exists_bidegreeLift_of_le hl_pos he_pos (hcut_bid i)
      refine ⟨pins, l, cutLift, hpins_lt.trans_le hkA, ?_, ?_⟩
      · rw [Fintype.card_fin, ← hs]
        have hsp := short_price (C := 1) hpins_lt hkA hAn
        rw [← hs] at hsp; simpa [l, Rrat] using hsp
      · intro i hi
        refine ⟨hcutLift_deg i, ?_, ?_⟩
        · by_contra! hall; exact hi (mem_filter.mpr ⟨mem_univ _, hall⟩)
        · intro pt hpt
          have hptU := (mem_filter.mp (hT hpt)).1
          let x := srcOf pt
          have hxU : x ∈ U := hsrc_mem pt hptU
          have hPx := hpx_mem x hxU
          have hsolP := (hS _ hPx).2.1
          have hsepP := (hS _ hPx).2.2.1
          have hdegP := (hS _ hPx).1
          have hjetP := hpx_jet x hxU
          have hS_ne : eval (polynomialJet (d := 3) ξ (px x)) (initialJetSeparant ξ g) ≠ 0 := by
            rw [← aeval_eq_eval, aeval_initialJetSeparant]; exact hsepP
          have hpt_eq : aeval pt (cutLift i) =
              eval (fun o : Option (Fin 4) => o.elim (zVal x) (powerMap w γ x))
                ((∑ j : Fin l, C (ac i j) * extNum ξ g j.val *
                    rename some (initialJetSeparant ξ g) ^ (Hden - extDen j.val)) +
                  C (cc i - y i) * rename some (initialJetSeparant ξ g) ^ Hden) := by
            rw [← hsrc_eq pt hptU, hemb_eval, hcutLift_map, hpb_eval]
          rw [hpt_eq, ← hjetP]
          have heval_sum :
              eval (fun o : Option (Fin 4) => o.elim (zVal x) (polynomialJet (d := 3) ξ (px x)))
                ((∑ j : Fin l, C (ac i j) * extNum ξ g j.val *
                    rename some (initialJetSeparant ξ g) ^ (Hden - extDen j.val)) +
                  C (cc i - y i) * rename some (initialJetSeparant ξ g) ^ Hden) =
              eval (polynomialJet (d := 3) ξ (px x)) (initialJetSeparant ξ g) ^ Hden *
                ((∑ j : Fin l, ac i j * (Polynomial.taylor ξ (px x)).coeff j.val) +
                  (cc i - y i)) := by
            simp only [map_add, map_sum, map_mul, eval_C, map_pow, eval_rename]
            have hcs : ((fun o : Option (Fin 4) =>
                o.elim (zVal x) (polynomialJet (d := 3) ξ (px x))) ∘ some) =
                polynomialJet (d := 3) ξ (px x) := rfl
            rw [hcs, mul_add, Finset.mul_sum]; congr 1
            · refine sum_congr rfl fun j _ => ?_
              have hden_j : extDen j.val ≤ Hden := by
                have := j.isLt; dsimp [Hden, extDen]; split_ifs <;> omega
              have hnum := eval_extNum hbin ξ g (px x) hsolP hsepP j.val (by omega)
              dsimp only at hnum
              rw [← hnum]
              have hpow :
                  eval (polynomialJet (d := 3) ξ (px x)) (initialJetSeparant ξ g) ^ extDen j.val *
                  eval (polynomialJet (d := 3) ξ (px x)) (initialJetSeparant ξ g) ^
                    (Hden - extDen j.val) =
                  eval (polynomialJet (d := 3) ξ (px x)) (initialJetSeparant ξ g) ^ Hden := by
                rw [← pow_add, Nat.add_sub_cancel' hden_j]
              rw [show ac i j *
                    (eval (polynomialJet (d := 3) ξ (px x)) (initialJetSeparant ξ g) ^
                      extDen j.val *
                    (Polynomial.taylor ξ (px x)).coeff j.val) *
                    eval (polynomialJet (d := 3) ξ (px x)) (initialJetSeparant ξ g) ^
                      (Hden - extDen j.val) =
                  (eval (polynomialJet (d := 3) ξ (px x)) (initialJetSeparant ξ g) ^
                    extDen j.val *
                  eval (polynomialJet (d := 3) ξ (px x)) (initialJetSeparant ξ g) ^
                    (Hden - extDen j.val)) *
                  (ac i j * (Polynomial.taylor ξ (px x)).coeff j.val) by ring, hpow]
            · ring
          rw [heval_sum, mul_eq_zero, or_iff_right (pow_ne_zero _ hS_ne)]
          have happ_i :=
            happ i (px x) (by simpa [Polynomial.natDegree_lt_iff_degree_lt] using hdegP)
            (hval pt hpt)
          change (px x).eval (dom i) = y i ↔ _
          rw [happ_i]
          constructor
          · intro he; linear_combination he
          · intro hz; linear_combination hz
    have hcard_le := LocalIncidence.card_le_of_large (P := Qp) rel hR_ge1 Sp
      (fun pt hpt => (mem_filter.mp hpt).2)
      (fun pt hpt => by
        have hptU := (mem_filter.mp hpt).1
        have hA' := (hS _ (hpx_mem (srcOf pt) (hsrc_mem pt hptU))).2.2.2
        rwa [← Set.ncard_coe_finset, show (↑(univ.filter fun i =>
            (px (srcOf pt)).eval (dom i) = y i) : Set (Fin n)) =
            {i | rel pt i} by ext; simp [rel]] at hA')
      ht
    rw [hdim_Qp] at hcard_le
    refine hcard_le.trans ?_
    calc affineDegree Qp * Rrat ^ 3
        ≤ ((p.totalDegree * (e ^ 3 + 3 * (Jr + b) * e ^ 2) : ℕ) : ℚ) * Rrat ^ 3 :=
          mul_le_mul_of_nonneg_right hdeg_Qp (by positivity)
      _ = (p.totalDegree : ℚ) * (((k * e) ^ 3 + 3 * k * (Jr + b) * (k * e) ^ 2 : ℕ) : ℚ) *
            ((n : ℚ) / A) ^ 3 := by
          dsimp [Rrat, rate]; push_cast; ring
  -- Cover `Uemb` by `fac`.
  have hcover : Uemb.card ≤ ∑ p ∈ fac.attach,
      (Uemb.filter (· ∈ zeroLocus K (mkQp p.val (hnf_prime p.val
        (Multiset.mem_toFinset.mp (mem_filter.mp p.property).1))))).card := by
    refine le_trans (card_le_card (s := Uemb) (t := fac.attach.biUnion fun p =>
      Uemb.filter (· ∈ zeroLocus K (mkQp p.val (hnf_prime p.val
        (Multiset.mem_toFinset.mp (mem_filter.mp p.property).1))))) ?_) card_biUnion_le
    intro pt hpt
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hpt
    have hg0x : eval x g0L = 0 := by
      rw [eval_pullback w γ x g0, ← aeval_eq_eval, ← hpx_jet x hx]
      exact aeval_initialJetEquation_polynomialJet ξ g (px x) (hS _ (hpx_mem x hx)).2.1
    have hS0x : eval x S0L ≠ 0 := by
      intro hz
      have h1 : aeval (powerMap w γ x) S0 = 0 := by
        rw [aeval_eq_eval, ← eval_pullback w γ x S0]; exact hz
      rw [← hpx_jet x hx, aeval_initialJetSeparant] at h1
      exact (hS _ (hpx_mem x hx)).2.2.1 h1
    have hpx_fac : ∃ p ∈ fac, eval x p = 0 := by
      obtain ⟨u0, hu0⟩ := hnf_assoc
      have h0 : eval x nf.prod = 0 := by
        have hmul := congrArg (eval x) hu0
        rw [map_mul, hg0x] at hmul
        have hu0_ne : eval x (u0 : MvPolynomial (Fin 4) K) ≠ 0 := by
          intro hz
          have h1 : eval x (u0.val * (u0⁻¹ : (MvPolynomial (Fin 4) K)ˣ).val) = 0 := by
            rw [map_mul, hz, zero_mul]
          rw [show u0.val * (u0⁻¹ : (MvPolynomial (Fin 4) K)ˣ).val = 1 from u0.mul_inv,
            map_one] at h1
          exact one_ne_zero h1
        exact (mul_eq_zero.mp hmul).resolve_right hu0_ne
      have hzero_mem : ∀ s : Multiset (MvPolynomial (Fin 4) K),
          eval x s.prod = 0 → ∃ p ∈ s, eval x p = 0 := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro hs0; simp at hs0
        | cons a s ih =>
          intro hs0
          rw [Multiset.prod_cons, map_mul] at hs0
          rcases mul_eq_zero.mp hs0 with ha | hs
          · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
          · obtain ⟨p, hp, hpx0⟩ := ih hs
            exact ⟨p, Multiset.mem_cons_of_mem hp, hpx0⟩
      obtain ⟨p, hp_mem, hpx0⟩ := hzero_mem nf h0
      refine ⟨p, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hp_mem, ?_⟩, hpx0⟩
      rintro ⟨q, hq⟩; rw [hq, map_mul, hpx0, zero_mul] at hS0x; exact hS0x rfl
    obtain ⟨p, hp, hpx0⟩ := hpx_fac
    refine mem_biUnion.mpr ⟨⟨p, hp⟩, mem_univ _, mem_filter.mpr ⟨hpt, ?_⟩⟩
    -- Prove `embPt x (zVal x) ∈ zeroLocus K (mkQp p _)` via `eval_eq_zero_of_graph_ker`.
    have hprime_p : Prime p := hnf_prime p (Multiset.mem_toFinset.mp (mem_filter.mp hp).1)
    have hz_eq : 4 * eval x S0L * zVal x + eval x r4L = 0 := by
      have hres4 := solution_taylorCoefficient_residual ξ g (px x) (hS _ (hpx_mem x hx)).2.1 4
        (by omega)
      have hl4 : eval (fun o : Option (Fin 4) => o.elim (zVal x) (powerMap w γ x))
          (extLinearEq ξ g) = 0 := by
        unfold extLinearEq
        simp only [map_add, map_mul, eval_C, eval_X, eval_rename, Option.elim_none]
        rw [show (fun o => o.elim (zVal x) (powerMap w γ x)) ∘ some =
              polynomialJet (d := 3) ξ (px x) by funext i; exact (hpx_jet x hx).symm ▸ rfl]
        have hjt : (fun i : Fin 4 => (Polynomial.taylor ξ (px x)).coeff i.val) =
            polynomialJet (d := 3) ξ (px x) := by
          funext i; exact Polynomial.taylor_coeff ξ (px x) i.val
        have hs' : eval (polynomialJet (d := 3) ξ (px x)) (initialJetSeparant ξ g) =
            jetEvaluation (separant g (Fin.last 3)) ξ (polynomialJet ξ (px x)) := by
          rw [← aeval_eq_eval, aeval_initialJetSeparant]
        rw [show (4 - 3 : ℕ) = 1 by omega, hjt, ← hs'] at hres4
        change aeval _ r4 + (4 * zVal x) * eval _ (initialJetSeparant ξ g) = 0 at hres4
        change eval _ r4 + 4 * eval _ (initialJetSeparant ξ g) * zVal x = 0
        rw [show (eval (polynomialJet (d := 3) ξ (px x))) r4 =
              aeval (polynomialJet (d := 3) ξ (px x)) r4 from rfl]
        linear_combination hres4
      rw [← hpb_eval, hL_eq] at hl4
      simp only [hL, map_add, map_mul, eval_C, eval_X, eval_rename, Option.elim_none] at hl4
      have hcomp : ((fun o : Option (Fin 4) => o.elim (zVal x) x) ∘ some) = x := rfl
      rw [hcomp] at hl4
      linear_combination hl4
    intro f hf
    rw [show aeval (embPt x (zVal x)) f =
        eval (fun o : Option (Fin 4) => o.elim (zVal x) x) (bidegreeMap (Fin 4) K 1 e f) from
          hemb_eval x (zVal x) f]
    exact eval_eq_zero_of_graph_ker hprime_p (mem_filter.mp hp).2 h4_ne x (zVal x)
      hpx0 hS0x hz_eq (bidegreeMap (Fin 4) K 1 e f) hf
  calc (M : ℚ) * (S.card : ℚ)
      = (Uemb.card : ℚ) := by
        rw [hUemb_card, hU_card, hJ_card, Nat.cast_mul, mul_comm]; rfl
    _ ≤ ∑ p ∈ fac.attach, ((Uemb.filter (· ∈ zeroLocus K (mkQp p.val (hnf_prime p.val
          (Multiset.mem_toFinset.mp (mem_filter.mp p.property).1))))).card : ℚ) := by
        exact_mod_cast hcover
    _ ≤ ∑ p ∈ fac.attach, (p.val.totalDegree : ℚ) *
          (((k * e) ^ 3 + 3 * k * (Jr + b) * (k * e) ^ 2 : ℕ) : ℚ) * ((n : ℚ) / A) ^ 3 :=
        sum_le_sum fun p _ => hfac_bound p.val p.property
    _ = ((∑ p ∈ fac, p.totalDegree : ℕ) : ℚ) *
          (((k * e) ^ 3 + 3 * k * (Jr + b) * (k * e) ^ 2 : ℕ) : ℚ) * ((n : ℚ) / A) ^ 3 := by
        rw [← sum_mul, ← sum_mul, Finset.sum_attach fac (fun p => (p.totalDegree : ℚ)),
          Nat.cast_sum]
    _ ≤ (Jr : ℚ) * (((k * e) ^ 3 + 3 * k * (Jr + b) * (k * e) ^ 2 : ℕ) : ℚ) *
          ((n : ℚ) / A) ^ 3 := by
        gcongr

/-- Main extended regular-pair incidence bound (`pinned-incidence.md`, `extended-taylor-chart.md`):
given a nonzero order-3 `g` with `jetWeight u b ≤ Jr` (`u ≤ b`, `u + 3 * b ≤ Jr`),
the number of degree-`< k` regular solutions of `g = 0` hitting at least `A` sites satisfies
`M * |S| ≤ Jr * ((k * e)^3 + 3 * k * (Jr + b) * (k * e)^2) * (n / A)^3`. -/
theorem extended_regular_card_le {F : Type u_univ} [Field F] [DecidableEq F] {k n A u b Jr : ℕ}
    (hk : 5 ≤ k) (hkA : k ≤ A) (hAn : A ≤ n) (hu : 0 < u) (hub : u ≤ b)
    (hw : u + 3 * b ≤ Jr) (hMk : (∏ i : Fin 4, (u + b * i.val)) ≤ k)
    (hchar : ∀ i : Fin 4, ((u + b * i.val : ℕ) : F) ≠ 0)
    (hbin : ∀ i : ℕ, 3 < i → i < k → (i.choose 3 : F) ≠ 0)
    (ξ : F) (dom : Fin n ↪ F) (y : Fin n → F) (hoff : ∀ i, dom i ≠ ξ)
    (g : DifferentialPolynomial F 3) (hg : g ≠ 0)
    (hwt : g.weightedTotalDegree (jetWeight u b) ≤ Jr)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P.degree < k ∧
      differentialSpecialization g P = 0 ∧
      jetEvaluation (separant g (Fin.last 3)) ξ (polynomialJet ξ P) ≠ 0 ∧
      A ≤ (univ.filter fun i => P.eval (dom i) = y i).card) :
    let w3 := u + 3 * b
    let δ := Jr - w3
    let e := max u (b + δ)
    let M := ∏ i : Fin 4, (u + b * i.val)
    (M : ℚ) * (S.card : ℚ) ≤
      (Jr : ℚ) * (((k * e) ^ 3 + 3 * k * (Jr + b) * (k * e) ^ 2 : ℕ) : ℚ) *
        ((n : ℚ) / A) ^ 3 := by
  classical
  let E := AlgebraicClosure F
  let φ : F →+* E := algebraMap F E
  let T := S.image (Polynomial.map φ)
  have hS_inj : T.card = S.card :=
    card_image_of_injective S (Polynomial.map_injective φ φ.injective)
  have hchE : ∀ i : Fin 4, ((u + b * i.val : ℕ) : E) ≠ 0 := fun i h0 =>
    hchar i (φ.injective (by simpa using h0))
  have hbinE : ∀ i : ℕ, 3 < i → i < k → (i.choose 3 : E) ≠ 0 := fun i h1 h2 h0 =>
    hbin i h1 h2 (φ.injective (by simpa using h0))
  have hgE : MvPolynomial.map φ g ≠ 0 := fun h0 =>
    hg (MvPolynomial.map_injective φ φ.injective (h0.trans (map_zero _).symm))
  have hwtE : (MvPolynomial.map φ g).weightedTotalDegree (jetWeight u b) ≤ Jr := by
    unfold weightedTotalDegree
    rw [support_map_of_injective g φ.injective]
    exact hwt
  rw [← hS_inj]
  refine extended_regular_card_le_closed hk hkA hAn hu hub hw hMk hchE hbinE
    (φ ξ) (dom.trans ⟨φ, φ.injective⟩) (fun i => φ (y i))
    (fun i he => hoff i (φ.injective he)) (MvPolynomial.map φ g) hgE hwtE T ?_
  intro P' hP'
  obtain ⟨P, hP, rfl⟩ := mem_image.mp hP'
  obtain ⟨hdP, hsolP, hsepP, hAP⟩ := hS P hP
  refine ⟨Polynomial.degree_map_le.trans_lt hdP, ?_, ?_, ?_⟩
  · have hds : ∀ f : DifferentialPolynomial F 3,
        differentialSpecialization (MvPolynomial.map φ f) (P.map φ) =
        (differentialSpecialization f P).map φ := by
      intro f
      unfold differentialSpecialization differentialSpecializationHom
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        simp only [map_add, Polynomial.map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, Polynomial.map_mul, hp]
        cases i <;> simp [Polynomial.hasseDeriv_map]
    rw [hds g, hsolP, Polynomial.map_zero]
  · have hjet_eq : polynomialJet (d := 3) (φ ξ) (P.map φ) =
        fun i => φ (polynomialJet (d := 3) ξ P i) := by
      funext i
      change (Polynomial.hasseDeriv i.val (P.map φ)).eval (φ ξ) =
        φ ((Polynomial.hasseDeriv i.val P).eval ξ)
      rw [Polynomial.hasseDeriv_map, Polynomial.eval_map_apply]
    have hsep_map : separant (MvPolynomial.map φ g) (Fin.last 3) =
        MvPolynomial.map φ (separant g (Fin.last 3)) := by
      simp [separant, pderiv_map]
    have hjev : ∀ f : DifferentialPolynomial F 3,
        jetEvaluation (MvPolynomial.map φ f) (φ ξ)
          (fun i => φ (polynomialJet (d := 3) ξ P i)) =
        φ (jetEvaluation f ξ (polynomialJet (d := 3) ξ P)) := by
      intro f
      unfold jetEvaluation
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp]
        cases i <;> simp
    rw [hsep_map, hjet_eq, hjev (separant g (Fin.last 3))]
    exact fun hz => hsepP (φ.injective (by simpa using hz))
  · refine hAP.trans (card_le_card fun i hi => ?_)
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    change (P.map φ).eval (φ (dom i)) = φ (y i)
    rw [Polynomial.eval_map_apply, hi]

end
end ProximityGap.ExtendedTaylorList
