/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertSound
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertSlices
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertEMSound
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank
import ArkLib.Research.ProximityGap.Frontier.TaylorHilbert
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Polynomial.Basic

/-! # Tilted third-order origin rank and source bounds

Formalizes `hilbert-slices.md` (3)-(4) and `taylor-hilbert-lists.md` (1)-(3) for the tilted
order-3 support `TiltedEligible`:
1. Triangular `U ↔ V` automorphism preserving ordinary weight, top cap `c`, and tilted weight `B`.
2. Evaluation reduction on `ker g|_S`: every triple in `badSet t m T c y` admits a vanishing
   polynomial on `P` with unique leading monomial under `(wt, z, q, x)`, yielding
   `finrank F (range (f.domRestrict (ker g))) ≤ (triplesCap t y c).card - (badSet t m T c y).card`.
3. Block decomposition of `tiltedMatrix 0 0` into `(t, y)` blocks with rank at most
   `layerRankBound m W c B t hi` (and `0` for `t ≥ m + b - 1`).
4. Source cardinality and moment identities matching `TiltedHilbertEMSound.sumSourceEM_bounds`.
-/
set_option autoImplicit false
namespace ProximityGap.TiltedHilbertBlocks
open Finset MvPolynomial ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open TieredSeparantLists CappedPartitionSupport
open ProximityGap.TiltedHilbertQuasi ProximityGap.TiltedHilbertEval
open ProximityGap.TiltedHilbertCounts ProximityGap.TiltedHilbertSlices
open ProximityGap.TiltedHilbertSound ProximityGap.TiltedHilbertEM ProximityGap.TiltedHilbertEMSound

noncomputable section

/-! ### Part 1: Monomial order `(wt, r, j, i)` and vanishing-relation reduction -/

/-- Weight `(1, 2, 3)` on `Fin 3` exponents `(i, j, r)`. -/
def wt3 (m : Fin 3 →₀ ℕ) : ℕ := m 0 + 2 * m 1 + 3 * m 2

/-- Strictly well-founded key comparing `wt3`, then `r`, then `j`, then `i`. -/
def key3 (m : Fin 3 →₀ ℕ) : ℕ × ℕ × ℕ × ℕ := (wt3 m, m 2, m 1, m 0)

def keyLt (a b : ℕ × ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨
    (a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨ (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)))))

theorem keyLt_irrefl (a : ℕ × ℕ × ℕ × ℕ) : ¬ keyLt a a := by
  unfold keyLt; omega

theorem keyLt_trans {a b c : ℕ × ℕ × ℕ × ℕ} (hab : keyLt a b) (hbc : keyLt b c) : keyLt a c := by
  unfold keyLt at *; omega

theorem keyLt_trichotomous (a b : ℕ × ℕ × ℕ × ℕ) :
    keyLt a b ∨ a = b ∨ keyLt b a := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
  unfold keyLt; simp only [Prod.mk.injEq]; omega

theorem key3_injective : Function.Injective key3 := by
  intro m1 m2 h
  simp only [key3, Prod.mk.injEq] at h
  ext i; fin_cases i
  · exact h.2.2.2
  · exact h.2.2.1
  · exact h.2.1

theorem keyLt_add_right {a b c : Fin 3 →₀ ℕ} (h : keyLt (key3 a) (key3 b)) :
    keyLt (key3 (a + c)) (key3 (b + c)) := by
  simp only [key3, wt3, Finsupp.add_apply, keyLt] at h ⊢; omega

theorem keyLt_add_left {a b c : Fin 3 →₀ ℕ} (h : keyLt (key3 a) (key3 b)) :
    keyLt (key3 (c + a)) (key3 (c + b)) := by
  simp only [key3, wt3, Finsupp.add_apply, keyLt] at h ⊢; omega

/-- Helper: a polynomial `p ∈ MvPolynomial (Fin 3) F` is led by monomial `m` if `p.coeff m ≠ 0`
and every other monomial in `p.support` has strictly smaller `key3`. -/
def LedBy {F : Type*} [Field F] (p : MvPolynomial (Fin 3) F) (m : Fin 3 →₀ ℕ) : Prop :=
  p.coeff m ≠ 0 ∧ ∀ m' ∈ p.support, m' = m ∨ keyLt (key3 m') (key3 m)

def exp3 (i j r : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 r

@[simp] theorem exp3_0 (i j r : ℕ) : exp3 i j r 0 = i := by simp [exp3]
@[simp] theorem exp3_1 (i j r : ℕ) : exp3 i j r 1 = j := by simp [exp3]
@[simp] theorem exp3_2 (i j r : ℕ) : exp3 i j r 2 = r := by simp [exp3]
@[simp] theorem wt3_exp3 (i j r : ℕ) : wt3 (exp3 i j r) = i + 2 * j + 3 * r := by simp [wt3]

theorem exp3_add (i1 j1 r1 i2 j2 r2 : ℕ) :
    exp3 i1 j1 r1 + exp3 i2 j2 r2 = exp3 (i1 + i2) (j1 + j2) (r1 + r2) := by
  ext k; fin_cases k <;> simp [exp3]

theorem exp3_eq_self (m : Fin 3 →₀ ℕ) : exp3 (m 0) (m 1) (m 2) = m := by
  ext k; fin_cases k <;> simp [exp3]

private theorem support_add_lt {F : Type*} [Field F] {p q : MvPolynomial (Fin 3) F}
    {m : Fin 3 →₀ ℕ} (hp : ∀ m' ∈ p.support, m' = m ∨ keyLt (key3 m') (key3 m))
    (hq : ∀ m' ∈ q.support, keyLt (key3 m') (key3 m)) :
    ∀ m' ∈ (p + q).support, m' = m ∨ keyLt (key3 m') (key3 m) := by
  intro m' hm'
  rcases mem_union.mp (support_add hm') with h1 | h2
  · exact hp m' h1
  · exact Or.inr (hq m' h2)

theorem ledBy_add_lt {F : Type*} [Field F] {p q : MvPolynomial (Fin 3) F} {m : Fin 3 →₀ ℕ}
    (hp : LedBy p m) (hq : ∀ m' ∈ q.support, keyLt (key3 m') (key3 m)) :
    LedBy (p + q) m := by
  refine ⟨?_, support_add_lt hp.2 hq⟩
  have hqm : q.coeff m = 0 := by
    by_contra hc
    exact keyLt_irrefl _ (hq m (mem_support_iff.mpr hc))
  rw [show (p + q).coeff m = p.coeff m + q.coeff m from rfl, hqm, add_zero]; exact hp.1

theorem ledBy_mul {F : Type*} [Field F] {p q : MvPolynomial (Fin 3) F} {m1 m2 : Fin 3 →₀ ℕ}
    (hp : LedBy p m1) (hq : LedBy q m2) : LedBy (p * q) (m1 + m2) := by
  have hlt : ∀ a b : Fin 3 →₀ ℕ,
      (a = m1 ∨ keyLt (key3 a) (key3 m1)) → (b = m2 ∨ keyLt (key3 b) (key3 m2)) →
      a + b = m1 + m2 ∨ keyLt (key3 (a + b)) (key3 (m1 + m2)) := by
    rintro a b (ha0 | ha) (hb0 | hb)
    · exact Or.inl (by rw [ha0, hb0])
    · exact Or.inr (by rw [ha0]; exact keyLt_add_left hb)
    · exact Or.inr (by rw [hb0]; exact keyLt_add_right ha)
    · exact Or.inr (keyLt_trans (keyLt_add_right ha) (keyLt_add_left hb))
  have hcoeff : (p * q).coeff (m1 + m2) = p.coeff m1 * q.coeff m2 := by
    rw [coeff_mul]
    refine Finset.sum_eq_single_of_mem (m1, m2) (by rw [mem_antidiagonal]) ?_
    rintro ⟨a, b⟩ hab hne
    by_cases ha : p.coeff a = 0
    · simp [ha]
    by_cases hb : q.coeff b = 0
    · simp [hb]
    have hsum : a + b = m1 + m2 := mem_antidiagonal.mp hab
    have hne_pair : ¬ (a = m1 ∧ b = m2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    rcases hp.2 a (mem_support_iff.mpr ha) with rfl | h1
    · rcases hq.2 b (mem_support_iff.mpr hb) with rfl | h2
      · exact absurd ⟨rfl, rfl⟩ hne_pair
      · exact absurd (hsum ▸ keyLt_add_left h2) (keyLt_irrefl _)
    · rcases hq.2 b (mem_support_iff.mpr hb) with rfl | h2
      · exact absurd (hsum ▸ keyLt_add_right h1) (keyLt_irrefl _)
      · exact absurd (hsum ▸ keyLt_trans (keyLt_add_right h1) (keyLt_add_left h2))
          (keyLt_irrefl _)
  refine ⟨by rw [hcoeff]; exact mul_ne_zero hp.1 hq.1, fun m hm => ?_⟩
  rcases Finset.mem_add.mp (support_mul p q hm) with ⟨a, ha, b, hb, rfl⟩
  exact hlt a b (hp.2 a ha) (hq.2 b hb)

theorem ledBy_pow {F : Type*} [Field F] {p : MvPolynomial (Fin 3) F} {m : Fin 3 →₀ ℕ}
    (hp : LedBy p m) (k : ℕ) : LedBy (p ^ k) (k • m) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_smul]
    exact ⟨by simp, fun m' hm' => Or.inl (mem_singleton.mp (by simpa [support_one] using hm'))⟩
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    exact ledBy_mul ih hp

theorem ledBy_X {F : Type*} [Field F] (i : Fin 3) :
    LedBy (X i : MvPolynomial (Fin 3) F) (Finsupp.single i 1) := by
  refine ⟨by simp, fun m hm => Or.inl ?_⟩
  exact mem_singleton.mp (support_monomial_subset hm)

private lemma coeff_finset_sum {F ι : Type*} [Field F] (s : Finset ι)
    (f : ι → Polynomial F) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff F n) f s

private lemma keyLt_wf : WellFounded keyLt := by
  let f : ℕ × ℕ × ℕ × ℕ → ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ := fun a =>
    toLex (a.1, toLex (a.2.1, toLex (a.2.2.1, a.2.2.2)))
  refine (InvImage.wf f (WellFounded.prod_lex wellFounded_lt
    (WellFounded.prod_lex wellFounded_lt
      (WellFounded.prod_lex wellFounded_lt wellFounded_lt)))).mono ?_
  rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ hab
  rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩
  · exact Prod.Lex.left _ _ h1
  · dsimp only at h1; subst h1
    exact Prod.Lex.right _ (Prod.Lex.left _ _ h2)
  · dsimp only at h1 h2; subst h1; subst h2
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h3))
  · dsimp only at h1 h2 h3; subst h1; subst h2; subst h3
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ h4))

theorem ledBy_neg_X_add_lt {F : Type*} [Field F] (i : Fin 3) (q : MvPolynomial (Fin 3) F)
    (hq : ∀ m ∈ q.support, keyLt (key3 m) (key3 (Finsupp.single i 1))) :
    LedBy (q - X i) (Finsupp.single i 1) := by
  rw [sub_eq_add_neg, add_comm]
  exact ledBy_add_lt ⟨by simp, fun m hm => by
    have : m ∈ (X i : MvPolynomial (Fin 3) F).support := by rwa [support_neg] at hm
    exact (ledBy_X (F := F) i).2 m this⟩ hq

/-- Key linear algebra reduction: if a set of monomials `B ⊆ triplesCap t y c` has the property
that every `m ∈ B` is the leading monomial (under `key3`) of a polynomial `R_m` supported on
`triplesCap t y c` that vanishes on `P`, then the dimension of the evaluation space of
`triplesCap t y c` on `P` is at most `(triplesCap t y c).card - B.card`. -/
theorem eval_rank_le_sub_card {F : Type*} [Field F] {P : Finset (Fin 3 → F)}
    {T B : Finset (ℕ × ℕ × ℕ)} (hBT : B ⊆ T)
    (hred : ∀ x ∈ B, ∃ R : MvPolynomial (Fin 3) F,
      LedBy R (exp3 x.1 x.2.1 x.2.2) ∧
      (∀ m ∈ R.support, (m 0, m 1, m 2) ∈ T) ∧
      (∀ p ∈ P, aeval p R = 0)) :
    Module.finrank F (Submodule.span F
      ((fun x : ℕ × ℕ × ℕ => fun p : P =>
        p.val 0 ^ x.1 * p.val 1 ^ x.2.1 * p.val 2 ^ x.2.2) '' (T : Set (ℕ × ℕ × ℕ)))) ≤
      T.card - B.card := by
  classical
  let ev : (ℕ × ℕ × ℕ) → (P → F) := fun x p =>
    p.val 0 ^ x.1 * p.val 1 ^ x.2.1 * p.val 2 ^ x.2.2
  let K : Finset (ℕ × ℕ × ℕ) := T \ B
  let S := Submodule.span F (ev '' (K : Set (ℕ × ℕ × ℕ)))
  have hmem : ∀ x ∈ T, ev x ∈ S := by
    intro x hx
    induction hn : key3 (exp3 x.1 x.2.1 x.2.2) using
      (WellFounded.induction keyLt_wf) generalizing x with
    | h k ih =>
      by_cases hxB : x ∈ B
      · obtain ⟨R, hled, hsupp, hvan⟩ := hred x hxB
        let mx := exp3 x.1 x.2.1 x.2.2
        have hsum : ev x = -(R.coeff mx)⁻¹ • ∑ m ∈ R.support.erase mx,
            R.coeff m • ev (m 0, m 1, m 2) := by
          ext p
          have h0 := hvan p.val p.property
          rw [R.as_sum, map_sum] at h0
          rw [← Finset.add_sum_erase _ _ (mem_support_iff.mpr hled.1)] at h0
          have heval_mon : ∀ m : Fin 3 →₀ ℕ,
              aeval p.val (monomial m (R.coeff m)) = R.coeff m * ev (m 0, m 1, m 2) p := by
            intro m
            rw [monomial_eq, map_mul, aeval_C, Algebra.algebraMap_self_apply,
                map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ => by simp),
                Fin.prod_univ_three]
            simp [ev, mul_assoc]
          simp only [heval_mon] at h0
          have hmx_ev : ev (mx 0, mx 1, mx 2) p = ev x p := by simp [mx, ev]
          rw [hmx_ev] at h0
          simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
          have hc : R.coeff mx ≠ 0 := hled.1
          have h1 : R.coeff mx * ev x p = -∑ m ∈ R.support.erase mx,
              R.coeff m * ev (m 0, m 1, m 2) p := eq_neg_of_add_eq_zero_left h0
          field_simp [hc]
          linear_combination h1
        rw [hsum]
        refine Submodule.smul_mem S _ (Submodule.sum_mem S fun m hm => ?_)
        have hm' := mem_erase.mp hm
        have hlt : keyLt (key3 m) (key3 mx) := (hled.2 m hm'.2).resolve_left hm'.1
        have hmt : (m 0, m 1, m 2) ∈ T := hsupp m hm'.2
        have hlt' : keyLt (key3 (exp3 (m 0) (m 1) (m 2))) k := by
          rw [exp3_eq_self, ← hn]; exact hlt
        refine Submodule.smul_mem S _ (ih _ hlt' (m 0, m 1, m 2) hmt (by simp [exp3_eq_self]))
      · exact Submodule.subset_span ⟨x, by simp [K, hx, hxB], rfl⟩
  have hle : Submodule.span F (ev '' (T : Set (ℕ × ℕ × ℕ))) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hmem x hx)
  have hfin : Module.Finite F S := Module.Finite.span_of_finite F
    ((K.finite_toSet).image ev)
  refine (Submodule.finrank_mono hle).trans ?_
  have hr : Module.finrank F S ≤ (ev '' (K : Set (ℕ × ℕ × ℕ))).ncard := by
    have hK := finrank_span_le_card (R := F) (s := (ev '' (K : Set (ℕ × ℕ × ℕ))))
    simpa [Set.ncard_eq_toFinset_card'] using hK
  have hc : (ev '' (K : Set (ℕ × ℕ × ℕ))).ncard ≤ K.card := by
    calc (ev '' (K : Set (ℕ × ℕ × ℕ))).ncard ≤ (K : Set (ℕ × ℕ × ℕ)).ncard :=
          Set.ncard_image_le K.finite_toSet
      _ = K.card := Set.ncard_coe_finset K
  have hKc : K.card = T.card - B.card := Finset.card_sdiff_of_subset hBT
  exact (hr.trans hc).trans_eq hKc

/-- Falling factorial polynomial `∏_{s < k} (p - C (s : F))`. -/
def fallPoly {F : Type*} [Field F] (p : MvPolynomial (Fin 3) F) (k : ℕ) :
    MvPolynomial (Fin 3) F :=
  ∏ s ∈ range k, (p - C (s : F))

theorem eval_fallPoly_natCast {F : Type*} [Field F] (p : MvPolynomial (Fin 3) F)
    (x : Fin 3 → F) (a k : ℕ) (hp : aeval x p = (a : F)) (ha : a < k) :
    aeval x (fallPoly p k) = 0 := by
  unfold fallPoly; rw [map_prod]
  refine Finset.prod_eq_zero (mem_range.mpr ha) ?_
  rw [map_sub, hp, aeval_C, Algebra.algebraMap_self_apply, sub_self]

theorem fallPoly_ledBy {F : Type*} [Field F] {p : MvPolynomial (Fin 3) F} {m : Fin 3 →₀ ℕ}
    (hp : LedBy p m) (hm_ne : m ≠ 0) (k : ℕ) :
    LedBy (fallPoly p k) (k • m) := by
  have hm0 : keyLt (key3 0) (key3 m) := by
    have : 0 < m 0 ∨ 0 < m 1 ∨ 0 < m 2 := by
      by_contra h; push Not at h; apply hm_ne; ext i; fin_cases i <;> simp at h ⊢ <;> omega
    simp only [key3, wt3, Finsupp.zero_apply, keyLt]; omega
  have hfac : ∀ s : ℕ, LedBy (p - C (s : F)) m := fun s => by
    rw [sub_eq_add_neg]
    refine ledBy_add_lt hp fun m' hm' => ?_
    have : m' = 0 := mem_singleton.mp (by
      have := support_C_subset
        (by rwa [support_neg] at hm' : m' ∈ (C (s : F) : MvPolynomial (Fin 3) F).support)
      exact this)
    subst this; exact hm0
  induction k with
  | zero =>
    simp only [fallPoly, range_zero, prod_empty, zero_smul]
    exact ⟨by simp, fun m' hm' => Or.inl (mem_singleton.mp (by simpa [support_one] using hm'))⟩
  | succ k ih =>
    simp only [fallPoly, prod_range_succ, succ_nsmul]
    exact ledBy_mul ih (hfac k)

theorem fallPoly_support_wt_le {F : Type*} [Field F] {p : MvPolynomial (Fin 3) F}
    {w k : ℕ} (hp : ∀ m ∈ p.support, wt3 m ≤ w) :
    ∀ m ∈ (fallPoly p k).support, wt3 m ≤ k * w := by
  have hmul_wt : ∀ (a b : MvPolynomial (Fin 3) F) (wa wb : ℕ),
      (∀ m ∈ a.support, wt3 m ≤ wa) → (∀ m ∈ b.support, wt3 m ≤ wb) →
      ∀ m ∈ (a * b).support, wt3 m ≤ wa + wb := by
    intro a b wa wb ha hb m hm
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
    have : wt3 (m1 + m2) = wt3 m1 + wt3 m2 := by simp [wt3]; ring
    rw [this]; exact Nat.add_le_add (ha m1 hm1) (hb m2 hm2)
  induction k with
  | zero =>
    intro m hm; simp [fallPoly, support_one] at hm; subst hm; simp [wt3]
  | succ k ih =>
    intro m hm
    simp only [fallPoly, prod_range_succ] at hm
    have hfac : ∀ m' ∈ (p - C (k : F)).support, wt3 m' ≤ w := by
      intro m' hm'
      rw [sub_eq_add_neg] at hm'
      rcases mem_union.mp (support_add hm') with h1 | h2
      · exact hp m' h1
      · have : m' = 0 := mem_singleton.mp (support_C_subset (by rwa [support_neg] at h2))
        subst this; simp [wt3]
    have := hmul_wt (fallPoly p k) (p - C (k : F)) (k * w) w ih hfac m hm
    simpa [Nat.succ_mul] using this

theorem fallPoly_support_deg_le {F : Type*} [Field F] {p : MvPolynomial (Fin 3) F}
    {k : ℕ} (hp : ∀ m ∈ p.support, m 0 + m 1 + m 2 ≤ 1) :
    ∀ m ∈ (fallPoly p k).support, m 0 + m 1 + m 2 ≤ k := by
  have hmul : ∀ (a b : MvPolynomial (Fin 3) F) (da db : ℕ),
      (∀ m ∈ a.support, m 0 + m 1 + m 2 ≤ da) → (∀ m ∈ b.support, m 0 + m 1 + m 2 ≤ db) →
      ∀ m ∈ (a * b).support, m 0 + m 1 + m 2 ≤ da + db := by
    intro a b da db ha hb m hm
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
    simp only [Finsupp.add_apply]
    have := ha m1 hm1; have := hb m2 hm2; omega
  induction k with
  | zero =>
    intro m hm; simp [fallPoly, support_one] at hm; subst hm; simp
  | succ k ih =>
    intro m hm
    simp only [fallPoly, prod_range_succ] at hm
    have hfac : ∀ m' ∈ (p - C (k : F)).support, m' 0 + m' 1 + m' 2 ≤ 1 := by
      intro m' hm'
      rw [sub_eq_add_neg] at hm'
      rcases mem_union.mp (support_add hm') with h1 | h2
      · exact hp m' h1
      · have : m' = 0 := mem_singleton.mp (support_C_subset (by rwa [support_neg] at h2))
        subst this; simp
    simpa using hmul _ _ k 1 ih hfac m hm

theorem fallPoly_support_top_le {F : Type*} [Field F] {p : MvPolynomial (Fin 3) F}
    {c k : ℕ} (hp : ∀ m ∈ p.support, m 2 ≤ c) :
    ∀ m ∈ (fallPoly p k).support, m 2 ≤ k * c := by
  have hmul : ∀ (a b : MvPolynomial (Fin 3) F) (da db : ℕ),
      (∀ m ∈ a.support, m 2 ≤ da) → (∀ m ∈ b.support, m 2 ≤ db) →
      ∀ m ∈ (a * b).support, m 2 ≤ da + db := by
    intro a b da db ha hb m hm
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
    simp only [Finsupp.add_apply]; exact Nat.add_le_add (ha m1 hm1) (hb m2 hm2)
  induction k with
  | zero =>
    intro m hm; simp [fallPoly, support_one] at hm; subst hm; simp
  | succ k ih =>
    intro m hm
    simp only [fallPoly, prod_range_succ] at hm
    have hfac : ∀ m' ∈ (p - C (k : F)).support, m' 2 ≤ c := by
      intro m' hm'
      rw [sub_eq_add_neg] at hm'
      rcases mem_union.mp (support_add hm') with h1 | h2
      · exact hp m' h1
      · have : m' = 0 := mem_singleton.mp (support_C_subset (by rwa [support_neg] at h2))
        subst this; simp
    simpa [Nat.succ_mul] using hmul _ _ (k * c) c ih hfac m hm

private theorem sparse_root_one_eq_zero {F : Type*} [Field F] {s d : ℕ}
    (hch : ringChar F = 0 ∨ d < ringChar F)
    (p : Polynomial F) (hcard : p.support.card ≤ s)
    (hdeg : ∀ e ∈ p.support, e ≤ d) (hdvd : (Polynomial.X - 1 : Polynomial F) ^ s ∣ p) :
    p = 0 := by
  induction s generalizing p d with
  | zero =>
    have he : p.support = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact Polynomial.support_eq_empty.mp he
  | succ s ih =>
    by_cases hp : p = 0
    · exact hp
    have hne : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
    let m := p.support.min' hne
    have hm_le : ∀ e ∈ p.support, m ≤ e := fun e he => Finset.min'_le _ e he
    have hm_mem : m ∈ p.support := Finset.min'_mem _ hne
    -- Factor `p = X^m * q`
    let q : Polynomial F := ∑ e ∈ p.support, Polynomial.monomial (e - m) (p.coeff e)
    have hpm : p = Polynomial.X ^ m * q := by
      conv_lhs => rw [p.as_sum_support]
      simp only [q, Finset.mul_sum, Polynomial.X_pow_mul_monomial]
      refine sum_congr rfl fun e he => ?_
      rw [add_comm (e - m) m, Nat.add_sub_cancel' (hm_le e he)]
    have hcop : IsCoprime (Polynomial.X - 1 : Polynomial F) (Polynomial.X ^ m) := by
      refine IsCoprime.pow_right ⟨-1, 1, by ring⟩
    have hqdvd : (Polynomial.X - 1 : Polynomial F) ^ (s + 1) ∣ q := by
      rw [hpm] at hdvd
      exact (IsCoprime.pow_left hcop).dvd_of_dvd_mul_left hdvd
    have hq_coeff : ∀ k : ℕ, q.coeff k = p.coeff (k + m) := fun k => by
      dsimp only [q]; rw [coeff_finset_sum]
      by_cases hmem : k + m ∈ p.support
      · rw [Finset.sum_eq_single (k + m)]
        · simp [Polynomial.coeff_monomial]
        · intro e he hne'
          rw [Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne (by have := hm_le e he; omega)
        · intro h; exact absurd hmem h
      · rw [Polynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun e he => ?_
        rw [Polynomial.coeff_monomial]
        refine Finsupp.single_eq_of_ne ?_
        have := hm_le e he; intro h; apply hmem
        have : e = k + m := by omega
        rwa [← this]
    have hdq_dvd : (Polynomial.X - 1 : Polynomial F) ^ s ∣ q.derivative := by
      obtain ⟨r, hr⟩ := hqdvd
      rw [hr, Polynomial.derivative_mul, Polynomial.derivative_pow]
      have hd1 : (Polynomial.X - 1 : Polynomial F).derivative = 1 := by simp
      rw [hd1, mul_one, show s + 1 - 1 = s by omega, pow_succ]
      exact ⟨Polynomial.C ((s + 1 : ℕ) : F) * r + (Polynomial.X - 1) * r.derivative, by ring⟩
    have hdq_supp : q.derivative.support ⊆ (p.support.erase m).image (fun e => e - m - 1) := by
      intro k hk
      rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative, hq_coeff] at hk
      have hkm : k + 1 + m ∈ p.support := by
        rw [Polynomial.mem_support_iff]; intro h0; simp [h0] at hk
      exact mem_image.mpr ⟨k + 1 + m, mem_erase.mpr ⟨by omega, hkm⟩, by omega⟩
    have hdq_card : q.derivative.support.card ≤ s := by
      calc q.derivative.support.card
          ≤ ((p.support.erase m).image (fun e => e - m - 1)).card := card_le_card hdq_supp
        _ ≤ (p.support.erase m).card := card_image_le
        _ = p.support.card - 1 := card_erase_of_mem hm_mem
        _ ≤ s := by omega
    have hdq_deg : ∀ k ∈ q.derivative.support, k ≤ d := fun k hk => by
      obtain ⟨e, he, rfl⟩ := mem_image.mp (hdq_supp hk)
      have := hdeg e (mem_of_mem_erase he); omega
    have hdq0 : q.derivative = 0 := ih hch q.derivative hdq_card hdq_deg hdq_dvd
    have hall0 : ∀ e ∈ p.support.erase m, p.coeff e = 0 := by
      intro e he
      have hm_lt : m < e :=
        lt_of_le_of_ne (hm_le e (mem_of_mem_erase he)) (Ne.symm (mem_erase.mp he).1)
      have hk0 := congrArg (fun f : Polynomial F => f.coeff (e - m - 1)) hdq0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, hq_coeff,
          show e - m - 1 + 1 + m = e by omega,
          show ((e - m - 1 : ℕ) : F) + 1 = ((e - m : ℕ) : F) by
            have h1 : ((e - m - 1 : ℕ) : F) + ((1 : ℕ) : F) = ((e - m : ℕ) : F) := by
              rw [← Nat.cast_add, show e - m - 1 + 1 = e - m by omega]
            simpa only [Nat.cast_one] using h1] at hk0
      have hne_c : ((e - m : ℕ) : F) ≠ 0 := by
        intro hc
        have hdvd_c : ringChar F ∣ (e - m) := (ringChar.spec F (e - m)).mp hc
        rcases hch with h0 | hlt
        · rw [h0, zero_dvd_iff] at hdvd_c; omega
        · have he_le := hdeg e (mem_of_mem_erase he)
          exact absurd (Nat.le_of_dvd (by omega) hdvd_c) (by omega)
      exact (mul_eq_zero.mp hk0).resolve_right hne_c
    have hqC : q = Polynomial.C (p.coeff m) := by
      rw [show q = ∑ e ∈ p.support, Polynomial.monomial (e - m) (p.coeff e) from rfl,
          Finset.sum_eq_single m]
      · simp
      · intro e he hne'; simp [hall0 e (mem_erase.mpr ⟨hne', he⟩)]
      · intro h; exact absurd hm_mem h
    rw [hqC] at hqdvd
    have hroot := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero s)) hqdvd
    have hm0 : p.coeff m = 0 := by
      obtain ⟨r, hr⟩ := hroot
      have := congrArg (Polynomial.eval 1) hr
      simp at this; exact this
    exact absurd hm0 (Polynomial.mem_support_iff.mp hm_mem)

/-- Bivariate homogeneous spanning lemma for `F[S, z] / (S^(h+1), z^(c+1))`
(`taylor-hilbert-lists.md` (3)): for `d0 ≤ h + c`, every `(S - z)^(d0 - r0) * z^r0`
lies in the span of `(S - z)^(d0 - β) * z^β` (`β ≤ min d0 (min h (min c (h + c - d0)))`)
modulo `S^(h+1)` and `z^(c+1)`. -/
private theorem rect_hom_span {F : Type*} [Field F] {h c d0 r0 : ℕ}
    (hch : ringChar F = 0 ∨ d0 < ringChar F)
    (hr0 : r0 ≤ d0) :
    ∃ (g : ℕ → F) (qS qZ : Polynomial F),
      (∀ β ∈ range (d0 + 1), g β ≠ 0 → β ≤ h ∧ β ≤ c ∧ d0 + β ≤ h + c) ∧
      (∀ k, qS.coeff k ≠ 0 → h + 1 + k ≤ d0) ∧
      (∀ k, qZ.coeff k ≠ 0 → c + 1 + k ≤ d0) ∧
      (∀ (S z : MvPolynomial (Fin 3) F),
        (S - z) ^ (d0 - r0) * z ^ r0 =
          (∑ β ∈ range (d0 + 1), C (g β) * ((S - z) ^ (d0 - β) * z ^ β))
          + S ^ (h + 1) * (∑ k ∈ range (d0 + 1), C (qS.coeff k) * (S ^ k * z ^ (d0 - h - 1 - k)))
          + z ^ (c + 1) *
            (∑ k ∈ range (d0 + 1), C (qZ.coeff k) * (S ^ k * z ^ (d0 - c - 1 - k)))) := by
  classical
  -- Work in univariate polynomial ring `F[S]` (dehomogenized at `z = 1`!)
  -- Allowed `S`-exponents in degree `d0` modulo `(S^(h+1), z^(c+1))`:
  let A : Finset ℕ := (range (d0 + 1)).filter fun a => a ≤ h ∧ d0 - a ≤ c
  let u : ℕ := A.card
  let Bset : Finset ℕ := range u
  have hBsub : ∀ β ∈ Bset, β ≤ d0 ∧ β ≤ h ∧ β ≤ c ∧ d0 + β ≤ h + c := by
    intro β hβ
    have hlt : β < u := mem_range.mp hβ
    have hA_eq : A = Finset.Icc (d0 - c) (min d0 h) := by
      ext a; simp only [A, mem_filter, mem_range, mem_Icc]; omega
    have hu_eq : u = min d0 h + 1 - (d0 - c) := by
      dsimp only [u]; rw [hA_eq, Nat.card_Icc]
    omega
  -- Linear map `φ : (Bset → F) →ₗ[F] (A → F)` sending `f` to coefficients of
  -- `∑ β : Bset, f β * (S - 1)^(d0 - β.val)` on `A`.
  let φ : (Bset → F) →ₗ[F] (A → F) :=
    { toFun := fun f a =>
        (∑ β : Bset,
          Polynomial.C (f β) * (Polynomial.X - 1 : Polynomial F) ^ (d0 - β.val)).coeff a.val
      map_add' := fun f g => funext fun a => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r f => funext fun a => by
        simp [mul_assoc, Finset.mul_sum, Polynomial.coeff_C_mul] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    let P : Polynomial F :=
      ∑ β : Bset, Polynomial.C (f β) * (Polynomial.X - 1 : Polynomial F) ^ (d0 - β.val)
    have hP_deg : ∀ e ∈ P.support, e ≤ d0 := fun e he => by
      refine (Polynomial.le_natDegree_of_mem_supp e he).trans ?_
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun β _ => ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_pow_le).trans ?_
      have : (Polynomial.X - 1 : Polynomial F).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left _ this).trans (by omega)
    have hP_zero_A : ∀ a ∈ A, P.coeff a = 0 := fun a ha => congrFun hf ⟨a, ha⟩
    have hP_card : P.support.card ≤ d0 + 1 - u := by
      have hsub : P.support ⊆ range (d0 + 1) \ A := by
        intro e he
        refine mem_sdiff.mpr ⟨mem_range.mpr (by have := hP_deg e he; omega), fun ha => ?_⟩
        exact (Polynomial.mem_support_iff.mp he) (hP_zero_A e ha)
      have hAsub : A ⊆ range (d0 + 1) := filter_subset _ _
      calc P.support.card ≤ (range (d0 + 1) \ A).card := card_le_card hsub
        _ = (range (d0 + 1)).card - A.card := Finset.card_sdiff_of_subset hAsub
        _ = d0 + 1 - u := by rw [card_range]
    have hP_dvd : (Polynomial.X - 1 : Polynomial F) ^ (d0 + 1 - u) ∣ P := by
      apply Finset.dvd_sum; intro β _
      have hlt : β.val < u := mem_range.mp β.property
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : d0 + 1 - u ≤ d0 - β.val)) _
    have hP0 : P = 0 := sparse_root_one_eq_zero hch P hP_card hP_deg hP_dvd
    have hshift : ∑ β : Bset, Polynomial.C (f β) * Polynomial.X ^ (d0 - β.val) = 0 := by
      have := congrArg (Polynomial.comp · (Polynomial.X + 1)) hP0
      simp only [P, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
        add_sub_cancel_right, Polynomial.zero_comp] at this
      exact this
    funext β
    have hc := congrArg (fun p : Polynomial F => p.coeff (d0 - β.val)) hshift
    rw [coeff_finset_sum, Polynomial.coeff_zero, Finset.sum_eq_single β] at hc
    · rw [Polynomial.coeff_C_mul_X_pow] at hc; simpa using hc
    · intro β' _ hne'
      have h1 := (hBsub β.val β.property).1; have h2 := (hBsub β'.val β'.property).1
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by intro heq; apply hne'; ext; omega)]
    · intro h; exact absurd (Finset.mem_univ β) h
  have hφ_surj : Function.Surjective φ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hφ_inj
    simp [Module.finrank_fintype_fun_eq_card, Bset, A, u]
  let target : Polynomial F := (Polynomial.X - 1 : Polynomial F) ^ (d0 - r0)
  obtain ⟨f, hf⟩ := hφ_surj (fun a => target.coeff a.val)
  let g : ℕ → F := fun β => if hβ : β ∈ Bset then f ⟨β, hβ⟩ else 0
  let diff : Polynomial F := target -
    ∑ β : Bset, Polynomial.C (f β) * (Polynomial.X - 1 : Polynomial F) ^ (d0 - β.val)
  let qS : Polynomial F :=
    ∑ k ∈ range (d0 + 1),
      Polynomial.monomial k (if h + 1 + k ≤ d0 then diff.coeff (h + 1 + k) else 0)
  let qZ : Polynomial F :=
    ∑ k ∈ range (d0 + 1), Polynomial.monomial k (if k < d0 - c ∧ k ≤ h then diff.coeff k else 0)
  refine ⟨g, qS, qZ, ?_, ?_, ?_, ?_⟩
  · intro β _ hne
    have hβ : β ∈ Bset := by by_contra hnot; simp [g, hnot] at hne
    have := hBsub β hβ; exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩
  · intro k hk
    dsimp only [qS] at hk; rw [coeff_finset_sum] at hk
    by_contra hgt
    apply hk; refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = k
    · subst hm; simp [hgt]
    · simp [hm]
  · intro k hk
    dsimp only [qZ] at hk; rw [coeff_finset_sum] at hk
    by_contra hgt
    apply hk; refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = k
    · subst hm; simp; intro hcnd; omega
    · simp [hm]
  · intro S z
    have hdiff_deg : ∀ e ∈ diff.support, e ≤ d0 := by
      intro e he
      have ht : target.natDegree ≤ d0 := by
        refine (Polynomial.natDegree_pow_le).trans ?_
        have : (Polynomial.X - 1 : Polynomial F).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        exact (Nat.mul_le_mul_left _ this).trans (by omega)
      have hs : (∑ β : Bset, Polynomial.C (f β) *
          (Polynomial.X - 1 : Polynomial F) ^ (d0 - β.val)).natDegree ≤ d0 := by
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun β _ => ?_)
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine (Polynomial.natDegree_pow_le).trans ?_
        have : (Polynomial.X - 1 : Polynomial F).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        exact (Nat.mul_le_mul_left _ this).trans (by omega)
      have hd : diff.natDegree ≤ d0 := (Polynomial.natDegree_sub_le _ _).trans (max_le ht hs)
      exact (Polynomial.le_natDegree_of_mem_supp e he).trans hd
    have hdiff_A : ∀ a ∈ A, diff.coeff a = 0 := fun a ha => by
      have := congrFun hf ⟨a, ha⟩
      simp only [diff, Polynomial.coeff_sub, φ, LinearMap.coe_mk, AddHom.coe_mk] at this ⊢
      exact sub_eq_zero.mpr this.symm
    have hdiff_eq : diff =
        (∑ k ∈ range (d0 + 1), if h + 1 + k ≤ d0 then
          Polynomial.C (diff.coeff (h + 1 + k)) * Polynomial.X ^ (h + 1 + k) else 0) +
        (∑ k ∈ range (d0 + 1), if k < d0 - c ∧ k ≤ h then
          Polynomial.C (diff.coeff k) * Polynomial.X ^ k else 0) := by
      ext e
      rw [Polynomial.coeff_add, coeff_finset_sum, coeff_finset_sum]
      by_cases he : d0 < e
      · have hd0 : diff.coeff e = 0 := by
          by_contra hc; exact absurd (hdiff_deg e (Polynomial.mem_support_iff.mpr hc)) (by omega)
        rw [hd0, show (0 : F) = 0 + 0 by simp]
        congr 1
        · symm; refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs <;> simp; omega
        · symm; refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs <;> simp; omega
      · push Not at he
        by_cases hh : h < e
        · have hs2 : ∑ k ∈ range (d0 + 1), (if k < d0 - c ∧ k ≤ h then
              Polynomial.C (diff.coeff k) * Polynomial.X ^ k else 0).coeff e = 0 :=
            Finset.sum_eq_zero fun k _ => by
              split_ifs <;> simp; omega
          rw [hs2, add_zero, Finset.sum_eq_single (e - (h + 1))]
          · rw [ite_eq_left (by omega : h + 1 + (e - (h + 1)) ≤ d0),
                Polynomial.coeff_C_mul_X_pow, ite_eq_left (by omega),
                show h + 1 + (e - (h + 1)) = e by omega]
          · intro k _ hne'
            split_ifs <;> simp; omega
          · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
        · have hs1 : ∑ k ∈ range (d0 + 1), (if h + 1 + k ≤ d0 then
              Polynomial.C (diff.coeff (h + 1 + k)) * Polynomial.X ^ (h + 1 + k) else 0).coeff e =
                0 :=
            Finset.sum_eq_zero fun k _ => by
              split_ifs <;> simp; omega
          rw [hs1, zero_add]
          by_cases hc' : e < d0 - c
          · rw [Finset.sum_eq_single e]
            · rw [ite_eq_left ⟨hc', by omega⟩, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
            · intro k _ hne'; split_ifs <;> simp; omega
            · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
          · have hA : e ∈ A := by simp only [A, mem_filter, mem_range]; omega
            rw [hdiff_A e hA]
            symm; refine Finset.sum_eq_zero fun k _ => ?_
            split_ifs <;> simp; omega
    let hom : Polynomial F →ₗ[F] MvPolynomial (Fin 3) F :=
      { toFun := fun p => ∑ k ∈ range (d0 + 1), C (p.coeff k) * (S ^ k * z ^ (d0 - k))
        map_add' := fun p q => by
          simp only [Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r p => by
          simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
            mul_assoc, Finset.mul_sum, smul_eq_C_mul] }
    have hhom_sub_pow : ∀ j : ℕ, j ≤ d0 →
        hom ((Polynomial.X - 1 : Polynomial F) ^ j) = (S - z) ^ j * z ^ (d0 - j) := by
      intro j hj
      change ∑ k ∈ range (d0 + 1), C (((Polynomial.X - 1 : Polynomial F) ^ j).coeff k) *
          (S ^ k * z ^ (d0 - k)) = (S - z) ^ j * z ^ (d0 - j)
      conv_rhs => rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
      rw [show ∑ k ∈ range (d0 + 1), C (((Polynomial.X - 1 : Polynomial F) ^ j).coeff k) *
            (S ^ k * z ^ (d0 - k)) =
          ∑ k ∈ range (j + 1), C (((Polynomial.X - 1 : Polynomial F) ^ j).coeff k) *
            (S ^ k * z ^ (d0 - k)) by
        symm; refine Finset.sum_subset (range_mono (by omega)) fun k hk hj' => ?_
        simp only [mem_range] at hk hj'
        have hc0 : ((Polynomial.X - 1 : Polynomial F) ^ j).coeff k = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          refine (Polynomial.natDegree_pow_le).trans_lt ?_
          have : (Polynomial.X - 1 : Polynomial F).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (by simp)
          exact (Nat.mul_le_mul_left j this).trans_lt (by omega)
        simp [hc0]]
      refine sum_congr rfl fun k hk => ?_
      simp only [mem_range] at hk
      rw [sub_eq_add_neg, add_pow, coeff_finset_sum, Finset.sum_eq_single k]
      · have hcoeff : ((Polynomial.X : Polynomial F) ^ k * (-1) ^ (j - k) * ↑(j.choose k)).coeff k =
            (-1 : F) ^ (j - k) * (j.choose k : F) := by
          rw [show (Polynomial.X : Polynomial F) ^ k * (-1) ^ (j - k) * ↑(j.choose k) =
              Polynomial.C ((-1 : F) ^ (j - k) * (j.choose k : F)) * Polynomial.X ^ k by
            simp; ring, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        rw [hcoeff]; simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
        rw [show (-z) ^ (j - k) = (-1 : MvPolynomial (Fin 3) F) ^ (j - k) * z ^ (j - k) by
          rw [show -z = (-1) * z by ring, mul_pow]]
        rw [show d0 - k = (j - k) + (d0 - j) by omega, pow_add]
        ring
      · intro m hm hne'
        simp only [mem_range] at hm
        rw [show (Polynomial.X : Polynomial F) ^ m * (-1) ^ (j - m) * ↑(j.choose m) =
            Polynomial.C ((-1 : F) ^ (j - m) * (j.choose m : F)) * Polynomial.X ^ m by
          simp; ring, Polynomial.coeff_C_mul_X_pow, ite_eq_right hne'.symm]
      · intro hmem; exact absurd (mem_range.mpr hk) hmem
    have hmap := congrArg hom hdiff_eq
    have hlhs : hom diff = (S - z) ^ (d0 - r0) * z ^ r0 -
        ∑ β ∈ range (d0 + 1), C (g β) * ((S - z) ^ (d0 - β) * z ^ β) := by
      simp only [diff, map_sub, map_sum, target]
      rw [hhom_sub_pow (d0 - r0) (by omega), show d0 - (d0 - r0) = r0 by omega]
      congr 1
      have hsub : ∑ β : Bset, hom (Polynomial.C (f β) * (Polynomial.X - 1) ^ (d0 - β.val)) =
          ∑ β ∈ Bset, C (g β) * ((S - z) ^ (d0 - β) * z ^ β) := by
        rw [← Finset.sum_coe_sort Bset (fun β => C (g β) * ((S - z) ^ (d0 - β) * z ^ β))]
        refine sum_congr rfl fun β _ => ?_
        have hsm : hom (Polynomial.C (f β) * (Polynomial.X - 1) ^ (d0 - β.val)) =
            f β • hom ((Polynomial.X - 1) ^ (d0 - β.val)) := by
          rw [← map_smul]; congr 1; simp [Polynomial.smul_eq_C_mul]
        rw [hsm, hhom_sub_pow (d0 - β.val) (by omega), show d0 - (d0 - β.val) = β.val by
          have := (hBsub β.val β.property).1; omega, smul_eq_C_mul]
        simp [g, β.property]
      rw [hsub]
      refine Finset.sum_subset (fun β hβ => mem_range.mpr (by have := (hBsub β hβ).1; omega)) ?_
      intro β _ hnot; simp [g, hnot]
    have hrhs1 : hom (∑ k ∈ range (d0 + 1), if h + 1 + k ≤ d0 then
        Polynomial.C (diff.coeff (h + 1 + k)) * Polynomial.X ^ (h + 1 + k) else 0) =
        S ^ (h + 1) * ∑ k ∈ range (d0 + 1), C (qS.coeff k) * (S ^ k * z ^ (d0 - h - 1 - k)) := by
      rw [Finset.mul_sum]; dsimp only [hom, LinearMap.coe_mk, AddHom.coe_mk]
      have hL : ∀ e ∈ range (d0 + 1),
          C ((∑ k ∈ range (d0 + 1), if h + 1 + k ≤ d0 then
            Polynomial.C (diff.coeff (h + 1 + k)) * Polynomial.X ^ (h + 1 + k) else 0).coeff e) *
          (S ^ e * z ^ (d0 - e)) =
          if h + 1 ≤ e then C (diff.coeff e) * (S ^ e * z ^ (d0 - e)) else 0 := by
        intro e he; simp only [mem_range] at he
        rw [coeff_finset_sum]
        by_cases hhe : h + 1 ≤ e
        · rw [ite_eq_left hhe, Finset.sum_eq_single (e - (h + 1))]
          · rw [ite_eq_left (by omega), Polynomial.coeff_C_mul_X_pow, ite_eq_left (by omega),
                show h + 1 + (e - (h + 1)) = e by omega]
          · intro k _ hne'; split_ifs <;> simp; omega
          · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
        · rw [ite_eq_right hhe]
          have : ∑ k ∈ range (d0 + 1), (if h + 1 + k ≤ d0 then
              Polynomial.C (diff.coeff (h + 1 + k)) * Polynomial.X ^ (h + 1 + k) else 0).coeff e =
                0 :=
            Finset.sum_eq_zero fun k _ => by split_ifs <;> simp; omega
          simp [this]
      rw [sum_congr rfl hL, ← Finset.sum_filter]
      have hR : ∀ k ∈ range (d0 + 1),
          S ^ (h + 1) * (C (qS.coeff k) * (S ^ k * z ^ (d0 - h - 1 - k))) =
          if h + 1 + k ≤ d0 then
            C (diff.coeff (h + 1 + k)) * (S ^ (h + 1 + k) * z ^ (d0 - (h + 1 + k)))
          else 0 := by
        intro k hk; simp only [mem_range] at hk
        have hqc : qS.coeff k = if h + 1 + k ≤ d0 then diff.coeff (h + 1 + k) else 0 := by
          dsimp only [qS]; rw [coeff_finset_sum, Finset.sum_eq_single k]
          · rw [Polynomial.coeff_monomial]; simp
          · intro m _ hne'; simp [Polynomial.coeff_monomial, hne']
          · intro hmem; exact absurd (mem_range.mpr hk) hmem
        rw [hqc]; split_ifs with hle'
        · rw [show d0 - h - 1 - k = d0 - (h + 1 + k) by omega, pow_add]; ring
        · simp
      rw [sum_congr rfl hR, ← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ => e - (h + 1)) ?_ ?_ ?_ ?_
      · intro e he; simp only [mem_filter, mem_range] at he ⊢; omega
      · intro e1 h1 e2 h2 he; simp only [mem_filter, mem_range] at h1 h2; omega
      · intro k hk; simp only [mem_filter, mem_range] at hk
        exact ⟨h + 1 + k, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro e he; simp only [mem_filter, mem_range] at he
        rw [show h + 1 + (e - (h + 1)) = e by omega]
    have hrhs2 : hom (∑ k ∈ range (d0 + 1), if k < d0 - c ∧ k ≤ h then
        Polynomial.C (diff.coeff k) * Polynomial.X ^ k else 0) =
        z ^ (c + 1) * ∑ k ∈ range (d0 + 1), C (qZ.coeff k) * (S ^ k * z ^ (d0 - c - 1 - k)) := by
      rw [Finset.mul_sum]; dsimp only [hom, LinearMap.coe_mk, AddHom.coe_mk]
      refine sum_congr rfl fun k hk => ?_
      simp only [mem_range] at hk
      have hL : (∑ j ∈ range (d0 + 1), if j < d0 - c ∧ j ≤ h then
          Polynomial.C (diff.coeff j) * Polynomial.X ^ j else 0).coeff k =
          if k < d0 - c ∧ k ≤ h then diff.coeff k else 0 := by
        rw [coeff_finset_sum, Finset.sum_eq_single k]
        · split_ifs <;> simp
        · intro j _ hne'; split_ifs <;> simp [hne'.symm]
        · intro hmem; exact absurd (mem_range.mpr hk) hmem
      have hR : qZ.coeff k = if k < d0 - c ∧ k ≤ h then diff.coeff k else 0 := by
        dsimp only [qZ]; rw [coeff_finset_sum, Finset.sum_eq_single k]
        · rw [Polynomial.coeff_monomial]; simp
        · intro j _ hne'; simp [Polynomial.coeff_monomial, hne']
        · intro hmem; exact absurd (mem_range.mpr hk) hmem
      rw [hL, hR]; split_ifs with hcnd
      · rw [show d0 - k = (c + 1) + (d0 - c - 1 - k) by omega, pow_add]; ring
      · simp
    rw [map_add, hlhs, hrhs1, hrhs2] at hmap
    linear_combination hmap


/-- Every triple in `badSet t m T c y` admits a vanishing relation on the evaluation box `P`
when `T = b - m + t` (`M = m + y - t`, `b = T - y + M`). -/
theorem badSet_has_relation {F : Type*} [Field F] [DecidableEq F] {t m b c y : ℕ}
    (hM_pos : t ≤ m + y) (hMb : m + y - t ≤ b)
    (hch : ringChar F = 0 ∨ 2 * (b - 1) + t + 1 < ringChar F)
    (x : ℕ × ℕ × ℕ) (hx : x ∈ badSet t m (b - (m + y - t) + y) c y) :
    let M := m + y - t
    let P : Finset (Fin 3 → F) :=
      ((range (t + 1) ×ˢ range (t + 1) ×ˢ range (c + 1)).filter fun p =>
        p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 ≤ t ∧
        M ≤ p.1 + p.2.1 + p.2.2 ∧ p.1 + p.2.1 + p.2.2 < b).image
        (fun p i => match i with | 0 => (p.1 : F) | 1 => (p.2.1 : F) | 2 => (p.2.2 : F))
    ∃ R : MvPolynomial (Fin 3) F,
      LedBy R (exp3 x.1 x.2.1 x.2.2) ∧
      (∀ μ ∈ R.support, (μ 0, μ 1, μ 2) ∈ triplesCap t y c) ∧
      (∀ p ∈ P, aeval p R = 0) := by
  classical
  intro M P
  let T := b - M + y
  obtain ⟨hxT, hxBad⟩ := mem_filter.mp hx
  obtain ⟨hxTr, hxr⟩ := mem_filter.mp hxT
  obtain ⟨_, hxsum, hxwt⟩ := mem_filter.mp hxTr
  have hwt_lt : x.1 + 2 * x.2.1 + 3 * x.2.2 < y := hxwt
  have hmem_C : ∀ (a : F) (μ : Fin 3 →₀ ℕ),
      μ ∈ (C a : MvPolynomial (Fin 3) F).support → μ = 0 :=
    fun _ _ h => mem_singleton.mp (support_C_subset h)
  have hmem_X : ∀ (i : Fin 3) (μ : Fin 3 →₀ ℕ),
      μ ∈ (X i : MvPolynomial (Fin 3) F).support → μ = Finsupp.single i 1 :=
    fun _ _ h => mem_singleton.mp (support_monomial_subset h)
  have hmem_cap : ∀ (R : MvPolynomial (Fin 3) F),
      (∀ μ ∈ R.support, μ 0 + μ 1 + μ 2 ≤ t ∧ wt3 μ < y ∧ μ 2 ≤ c) →
      ∀ μ ∈ R.support, (μ 0, μ 1, μ 2) ∈ triplesCap t y c := by
    intro R hR μ hμ
    obtain ⟨h1, h2, h3⟩ := hR μ hμ
    simp only [triplesCap, triples, mem_filter, mem_product, mem_range, wt3] at h2 ⊢
    exact ⟨⟨⟨by omega, by omega, by omega⟩, h1, h2⟩, h3⟩
  have hP_mem : ∀ p ∈ P, ∃ (xv qv zv : ℕ),
      zv ≤ qv ∧ qv ≤ xv ∧ xv ≤ t ∧ zv ≤ c ∧ M ≤ xv + qv + zv ∧ xv + qv + zv < b ∧
      p 0 = (xv : F) ∧ p 1 = (qv : F) ∧ p 2 = (zv : F) := by
    intro p hp
    dsimp only [P] at hp
    obtain ⟨⟨xv, qv, zv⟩, hq, rfl⟩ := mem_image.mp hp
    simp only [mem_filter, mem_product, mem_range] at hq
    exact ⟨xv, qv, zv, hq.2.1, hq.2.2.1, hq.2.2.2.1, by omega, hq.2.2.2.2.1, hq.2.2.2.2.2,
      rfl, rfl, rfl⟩
  -- Branch 1: `T ≤ y + r` -> `∏_{s = M}^{b-1} (X₀ + X₁ + X₂ - s) * X₂^(r - (b - M))`
  rcases hxBad with h1 | h2 | h3
  · have hbm : b - M ≤ x.2.2 := by omega
    let S : MvPolynomial (Fin 3) F := X 0 + X 1 + X 2 - C (M : F)
    have hS_led : LedBy S (Finsupp.single 2 1) := by
      have h0 : keyLt (key3 (Finsupp.single 0 1)) (key3 (Finsupp.single 2 1)) := by
        simp [key3, wt3, keyLt]
      have h1' : keyLt (key3 (Finsupp.single 1 1)) (key3 (Finsupp.single 2 1)) := by
        simp [key3, wt3, keyLt]
      have hC : keyLt (key3 0) (key3 (Finsupp.single 2 1)) := by
        simp [key3, wt3, keyLt]
      have hlin := ledBy_add_lt (ledBy_X (F := F) 2) (q := X 0 + X 1 - C (M : F)) fun μ hμ => by
        rw [sub_eq_add_neg] at hμ
        rcases mem_union.mp (support_add hμ) with h12 | h3'
        · rcases mem_union.mp (support_add h12) with ha | hb
          · rw [hmem_X 0 μ ha]; exact h0
          · rw [hmem_X 1 μ hb]; exact h1'
        · rw [hmem_C (M : F) μ (by rwa [support_neg] at h3')]; exact hC
      convert hlin using 1; dsimp [S]; ring
    have hS_wt : ∀ μ ∈ S.support, wt3 μ ≤ 3 := by
      intro μ hμ
      have : μ ∈ (X 0 + X 1 + X 2 - C (M : F) : MvPolynomial (Fin 3) F).support := hμ
      rw [sub_eq_add_neg] at this
      rcases mem_union.mp (support_add this) with h123 | hc'
      · rcases mem_union.mp (support_add h123) with h12 | h2'
        · rcases mem_union.mp (support_add h12) with ha | hb
          · rw [hmem_X 0 μ ha]; simp [wt3]
          · rw [hmem_X 1 μ hb]; simp [wt3]
        · rw [hmem_X 2 μ h2']; simp [wt3]
      · rw [hmem_C (M : F) μ (by rwa [support_neg] at hc')]; simp [wt3]
    have hS_deg : ∀ μ ∈ S.support, μ 0 + μ 1 + μ 2 ≤ 1 := by
      intro μ hμ
      rw [show S = X 0 + X 1 + X 2 + (-C (M : F)) by simp [S, sub_eq_add_neg]] at hμ
      rcases mem_union.mp (support_add hμ) with h123 | hc'
      · rcases mem_union.mp (support_add h123) with h12 | h2'
        · rcases mem_union.mp (support_add h12) with ha | hb
          · rw [hmem_X 0 μ ha]; simp
          · rw [hmem_X 1 μ hb]; simp
        · rw [hmem_X 2 μ h2']; simp
      · rw [hmem_C (M : F) μ (by rwa [support_neg] at hc')]; simp
    have hS_top : ∀ μ ∈ S.support, μ 2 ≤ 1 := fun μ hμ => by
      have := hS_deg μ hμ; omega
    let R := X 0 ^ x.1 * X 1 ^ x.2.1 * X 2 ^ (x.2.2 - (b - M)) * fallPoly S (b - M)
    have hR_led : LedBy R (exp3 x.1 x.2.1 x.2.2) := by
      have hl0 := ledBy_pow (ledBy_X (F := F) 0) x.1
      have hl1 := ledBy_pow (ledBy_X (F := F) 1) x.2.1
      have hl2 := ledBy_pow (ledBy_X (F := F) 2) (x.2.2 - (b - M))
      have hlS := fallPoly_ledBy hS_led
        (by intro h; have := congrArg (fun f => f 2) h; simp at this) (b - M)
      have htot := ledBy_mul (ledBy_mul (ledBy_mul hl0 hl1) hl2) hlS
      convert htot using 1
      ext k; fin_cases k
      · simp [exp3]
      · simp [exp3]
      · simp [exp3]; omega
    refine ⟨R, hR_led, hmem_cap R ?_, ?_⟩
    · intro μ hμ
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hμ)
      have h1_eq : m1 = exp3 x.1 x.2.1 (x.2.2 - (b - M)) := by
        have hmon : (X 0 ^ x.1 * X 1 ^ x.2.1 * X 2 ^ (x.2.2 - (b - M)) : MvPolynomial (Fin 3) F) =
            monomial (exp3 x.1 x.2.1 (x.2.2 - (b - M))) 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
          simp [exp3]
        rw [hmon] at hm1
        exact mem_singleton.mp (support_monomial_subset hm1)
      subst h1_eq
      have hd2 := fallPoly_support_deg_le hS_deg m2 hm2
      have hw2 := fallPoly_support_wt_le hS_wt m2 hm2
      have ht2 := fallPoly_support_top_le hS_top m2 hm2
      simp only [Finsupp.add_apply, exp3_0, exp3_1, exp3_2, wt3] at hw2 ⊢
      refine ⟨by omega, by omega, by omega⟩
    · intro p hp
      obtain ⟨xv, qv, zv, _, _, _, _, hlo, hhi, hp0, hp1, hp2⟩ := hP_mem p hp
      have hS_ev : aeval p S = ((xv + qv + zv - M : ℕ) : F) := by
        simp [S, hp0, hp1, hp2, Nat.cast_sub hlo]
      have hz : aeval p (fallPoly S (b - M)) = 0 :=
        eval_fallPoly_natCast S p (xv + qv + zv - M) (b - M) hS_ev (by omega)
      change aeval p (_ * fallPoly S (b - M)) = 0
      rw [map_mul, hz, mul_zero]
  -- Branch 2: `4 * t < m + y + 3 * i + 2 * j + r` (i.e. `3 * t - M < 3 * i + 2 * j + r`)
  · let A : MvPolynomial (Fin 3) F := C (t : F) - X 0
    let Bp : MvPolynomial (Fin 3) F := X 0 - X 1
    let Dp : MvPolynomial (Fin 3) F := X 1 - X 2
    have hA_led : LedBy A (Finsupp.single 0 1) :=
      ledBy_neg_X_add_lt 0 (C (t : F)) fun μ hμ => by
        rw [mem_singleton.mp (support_C_subset hμ)]; simp [key3, wt3, keyLt]
    have hB_led : LedBy Bp (Finsupp.single 1 1) :=
      ledBy_neg_X_add_lt 1 (X 0) fun μ hμ => by
        rw [mem_singleton.mp (support_monomial_subset hμ)]; simp [key3, wt3, keyLt]
    have hD_led : LedBy Dp (Finsupp.single 2 1) :=
      ledBy_neg_X_add_lt 2 (X 1) fun μ hμ => by
        rw [mem_singleton.mp (support_monomial_subset hμ)]; simp [key3, wt3, keyLt]
    have hlin_deg : ∀ (a b' : MvPolynomial (Fin 3) F),
        (∀ μ ∈ a.support, μ 0 + μ 1 + μ 2 ≤ 1) → (∀ μ ∈ b'.support, μ 0 + μ 1 + μ 2 ≤ 1) →
        ∀ μ ∈ (a - b').support, μ 0 + μ 1 + μ 2 ≤ 1 := by
      intro a b' ha hb μ hμ
      rw [sub_eq_add_neg] at hμ
      rcases mem_union.mp (support_add hμ) with h1' | h2'
      · exact ha μ h1'
      · exact hb μ (by rwa [support_neg] at h2')
    have hA_deg : ∀ μ ∈ A.support, μ 0 + μ 1 + μ 2 ≤ 1 :=
      hlin_deg _ _ (fun μ hμ => by rw [mem_singleton.mp (support_C_subset hμ)]; simp)
        (fun μ hμ => by rw [mem_singleton.mp (support_monomial_subset hμ)]; simp)
    have hB_deg : ∀ μ ∈ Bp.support, μ 0 + μ 1 + μ 2 ≤ 1 :=
      hlin_deg _ _ (fun μ hμ => by rw [mem_singleton.mp (support_monomial_subset hμ)]; simp)
        (fun μ hμ => by rw [mem_singleton.mp (support_monomial_subset hμ)]; simp)
    have hD_deg : ∀ μ ∈ Dp.support, μ 0 + μ 1 + μ 2 ≤ 1 :=
      hlin_deg _ _ (fun μ hμ => by rw [mem_singleton.mp (support_monomial_subset hμ)]; simp)
        (fun μ hμ => by rw [mem_singleton.mp (support_monomial_subset hμ)]; simp)
    have hA_wt : ∀ μ ∈ A.support, wt3 μ ≤ 1 := fun μ hμ => by
      have hμ' : μ ∈ (C (t : F) + -X 0 : MvPolynomial (Fin 3) F).support := by
        simpa [A, sub_eq_add_neg] using hμ
      rcases mem_union.mp (support_add hμ') with h1' | h2'
      · rw [hmem_C (t : F) μ h1']; simp [wt3]
      · rw [hmem_X 0 μ (by rwa [support_neg] at h2')]; simp [wt3]
    have hB_wt : ∀ μ ∈ Bp.support, wt3 μ ≤ 2 := fun μ hμ => by
      have hμ' : μ ∈ (X 0 + -X 1 : MvPolynomial (Fin 3) F).support := by
        simpa [Bp, sub_eq_add_neg] using hμ
      rcases mem_union.mp (support_add hμ') with h1' | h2'
      · rw [hmem_X 0 μ h1']; simp [wt3]
      · rw [hmem_X 1 μ (by rwa [support_neg] at h2')]; simp [wt3]
    have hD_wt : ∀ μ ∈ Dp.support, wt3 μ ≤ 3 := fun μ hμ => by
      have hμ' : μ ∈ (X 1 + -X 2 : MvPolynomial (Fin 3) F).support := by
        simpa [Dp, sub_eq_add_neg] using hμ
      rcases mem_union.mp (support_add hμ') with h1' | h2'
      · rw [hmem_X 1 μ h1']; simp [wt3]
      · rw [hmem_X 2 μ (by rwa [support_neg] at h2')]; simp [wt3]
    have hA_top : ∀ μ ∈ A.support, μ 2 ≤ 0 := fun μ hμ => by
      have hμ' : μ ∈ (C (t : F) + -X 0 : MvPolynomial (Fin 3) F).support := by
        simpa [A, sub_eq_add_neg] using hμ
      rcases mem_union.mp (support_add hμ') with h1' | h2'
      · rw [hmem_C (t : F) μ h1']; simp
      · rw [hmem_X 0 μ (by rwa [support_neg] at h2')]; simp
    have hB_top : ∀ μ ∈ Bp.support, μ 2 ≤ 0 := fun μ hμ => by
      have hμ' : μ ∈ (X 0 + -X 1 : MvPolynomial (Fin 3) F).support := by
        simpa [Bp, sub_eq_add_neg] using hμ
      rcases mem_union.mp (support_add hμ') with h1' | h2'
      · rw [hmem_X 0 μ h1']; simp
      · rw [hmem_X 1 μ (by rwa [support_neg] at h2')]; simp
    have hD_top : ∀ μ ∈ Dp.support, μ 2 ≤ 1 := fun μ hμ => by
      have := hD_deg μ hμ; omega
    let R := fallPoly A x.1 * fallPoly Bp x.2.1 * fallPoly Dp x.2.2
    have hR_led : LedBy R (exp3 x.1 x.2.1 x.2.2) := by
      have hl := ledBy_mul
        (ledBy_mul (fallPoly_ledBy hA_led (by intro h; have := congrArg (· 0) h; simp at this) x.1)
          (fallPoly_ledBy hB_led (by intro h; have := congrArg (· 1) h; simp at this) x.2.1))
        (fallPoly_ledBy hD_led (by intro h; have := congrArg (· 2) h; simp at this) x.2.2)
      convert hl using 1
      ext k; fin_cases k <;> simp [exp3]
    refine ⟨R, hR_led, hmem_cap R ?_, ?_⟩
    · intro μ hμ
      obtain ⟨m12, hm12, m3, hm3, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hμ)
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm12)
      have hd1 := fallPoly_support_deg_le hA_deg m1 hm1
      have hd2 := fallPoly_support_deg_le hB_deg m2 hm2
      have hd3 := fallPoly_support_deg_le hD_deg m3 hm3
      have hw1 := fallPoly_support_wt_le hA_wt m1 hm1
      have hw2 := fallPoly_support_wt_le hB_wt m2 hm2
      have hw3 := fallPoly_support_wt_le hD_wt m3 hm3
      have ht1 := fallPoly_support_top_le hA_top m1 hm1
      have ht2 := fallPoly_support_top_le hB_top m2 hm2
      have ht3 := fallPoly_support_top_le hD_top m3 hm3
      simp only [Finsupp.add_apply, wt3] at hw1 hw2 hw3 ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro p hp
      obtain ⟨xv, qv, zv, hzq, hqx, hxt, _, hlo, _, hp0, hp1, hp2⟩ := hP_mem p hp
      have hbad : t - xv < x.1 ∨ xv - qv < x.2.1 ∨ qv - zv < x.2.2 := by omega
      rcases hbad with ha | hb' | hd
      · have hz := eval_fallPoly_natCast A p (t - xv) x.1
          (by simp [A, hp0, Nat.cast_sub hxt]) ha
        change aeval p (fallPoly A x.1 * fallPoly Bp x.2.1 * fallPoly Dp x.2.2) = 0
        rw [map_mul, map_mul, hz, zero_mul, zero_mul]
      · have hz := eval_fallPoly_natCast Bp p (xv - qv) x.2.1
          (by simp [Bp, hp0, hp1, Nat.cast_sub hqx]) hb'
        change aeval p (fallPoly A x.1 * fallPoly Bp x.2.1 * fallPoly Dp x.2.2) = 0
        rw [map_mul, map_mul, hz, mul_zero, zero_mul]
      · have hz := eval_fallPoly_natCast Dp p (qv - zv) x.2.2
          (by simp [Dp, hp1, hp2, Nat.cast_sub hzq]) hd
        change aeval p (fallPoly A x.1 * fallPoly Bp x.2.1 * fallPoly Dp x.2.2) = 0
        rw [map_mul, map_mul, hz, mul_zero]
  -- Branch 3: `T + c ≤ y + j + 2 * r` (rectangular quotient reduction (3)!)
  · by_cases hMb_eq : b = M
    · refine ⟨monomial (exp3 x.1 x.2.1 x.2.2) 1,
        ⟨by simp, fun μ hμ => Or.inl (mem_singleton.mp (support_monomial_subset hμ))⟩,
        fun μ hμ => ?_, fun p hp => ?_⟩
      · rw [mem_singleton.mp (support_monomial_subset hμ)]
        simpa [exp3] using hxT
      · obtain ⟨_, _, _, _, _, _, _, hlo, hhi, _, _, _⟩ := hP_mem p hp; omega
    let h : ℕ := b - 1 - M
    have hrect : ∀ j r : ℕ, j + r ≤ t → r ≤ c → h + c < j + 2 * r →
        ∃ Q : MvPolynomial (Fin 3) F,
          LedBy Q (exp3 0 j r) ∧
          (∀ μ ∈ Q.support, μ 0 + μ 1 + μ 2 ≤ j + r ∧ wt3 μ ≤ 2 * j + 3 * r ∧ μ 2 ≤ c) ∧
          (∀ (xv qv zv : ℕ), M ≤ xv + qv + zv → xv + qv + zv < b → zv ≤ c →
            aeval (fun i : Fin 3 => match i with | 0 => (xv : F) | 1 => (qv : F) | 2 => (zv : F))
              Q = 0) := by
      -- Induct on total degree `d = j + r` using the rectangle `M ≤ S ≤ M + h, 0 ≤ z ≤ c`!
      intro j r hjr_le hrc hjr
      let d := j + r
      let Bv : MvPolynomial (Fin 3) F := X 0 + X 1 -- = S - z
      let Sv : MvPolynomial (Fin 3) F := X 0 + X 1 + X 2 -- = S
      let Zv : MvPolynomial (Fin 3) F := X 2 -- = z
      have hspan_rect : ∀ (d' r' : ℕ), d' ≤ t → r' ≤ d' →
          ∃ Q : MvPolynomial (Fin 3) F,
            (∀ (xv qv zv : ℕ), M ≤ xv + qv + zv → xv + qv + zv < b → zv ≤ c →
              aeval (fun i : Fin 3 => match i with | 0 => (xv : F) | 1 => (qv : F) | 2 => (zv : F))
                (Bv ^ (d' - r') * Zv ^ r' - Q) = 0) ∧
            Q ∈ Submodule.span F
              ((fun p : ℕ × ℕ => Bv ^ (p.1 - p.2) * Zv ^ p.2) ''
                (((range (d' + 1) ×ˢ range (c + 1)).filter fun p =>
                  p.2 ≤ p.1 ∧ p.2 ≤ h ∧ p.1 ≤ h + c ∧ p.1 + p.2 ≤ h + c) : Set (ℕ × ℕ))) := by
        intro d'
        induction d' using Nat.strong_induction_on with
        | ind d' ih =>
          intro r' hd'_le hr'
          let Uset := fun n : ℕ => ((range (n + 1) ×ˢ range (c + 1)).filter fun p =>
            p.2 ≤ p.1 ∧ p.2 ≤ h ∧ p.1 ≤ h + c ∧ p.1 + p.2 ≤ h + c)
          let G := fun n : ℕ => Submodule.span F
            ((fun p : ℕ × ℕ => Bv ^ (p.1 - p.2) * Zv ^ p.2) '' (Uset n : Set (ℕ × ℕ)))
          -- If `(d', r') ∈ Uset d'`, trivial!
          by_cases hmemU : (d', r') ∈ Uset d'
          · exact ⟨Bv ^ (d' - r') * Zv ^ r', fun _ _ _ _ _ _ => by simp,
              Submodule.subset_span ⟨(d', r'), hmemU, rfl⟩⟩
          -- Otherwise `r' > h` OR `r' > c` OR `d' + r' > h + c`:
          have hlower_reduce : ∀ (p : MvPolynomial (Fin 3) F),
              (∃ f : ℕ × ℕ → F, p =
                ∑ ab ∈ (range d' ×ˢ range (d' + 1)).filter (fun ab => ab.2 ≤ ab.1),
                C (f ab) * (Bv ^ (ab.1 - ab.2) * Zv ^ ab.2)) →
              ∃ Q ∈ G d', ∀ (xv qv zv : ℕ), M ≤ xv + qv + zv → xv + qv + zv < b → zv ≤ c →
                aeval (fun i : Fin 3 =>
                  match i with | 0 => (xv : F) | 1 => (qv : F) | 2 => (zv : F))
                  (p - Q) = 0 := by
            rintro p ⟨f, rfl⟩
            have hstep : ∀ ab ∈ (range d' ×ˢ range (d' + 1)).filter (fun ab => ab.2 ≤ ab.1),
                ∃ q ∈ G d', ∀ (xv qv zv : ℕ), M ≤ xv + qv + zv → xv + qv + zv < b → zv ≤ c →
                  aeval (fun i : Fin 3 =>
                  match i with | 0 => (xv : F) | 1 => (qv : F) | 2 => (zv : F))
                    (Bv ^ (ab.1 - ab.2) * Zv ^ ab.2 - q) = 0 := by
              intro ⟨a, β⟩ hab
              simp only [mem_filter, mem_product, mem_range] at hab
              obtain ⟨q, hqv, hqm⟩ := ih a hab.1.1 β (by omega) hab.2
              have hmono : G a ≤ G d' := Submodule.span_mono (Set.image_mono (by
                intro p hp; simp only [mem_coe, Uset, mem_filter, mem_product, mem_range] at hp ⊢
                omega))
              exact ⟨q, hmono hqm, hqv⟩
            choose q hqG hqv using hstep
            refine ⟨∑ ab ∈ ((range d' ×ˢ range (d' + 1)).filter fun ab => ab.2 ≤ ab.1).attach,
                C (f ab.val) * q ab.val ab.property, ?_, ?_⟩
            · refine Submodule.sum_mem _ fun ab _ => ?_
              rw [show C (f ab.val) * q ab.val ab.property = f ab.val • q ab.val ab.property by
                rw [smul_eq_C_mul]]
              exact Submodule.smul_mem _ _ (hqG ab.val ab.property)
            · intro xv qv zv hlo hhi hzc
              rw [← Finset.sum_attach _ (fun ab => C (f ab) * (Bv ^ (ab.1 - ab.2) * Zv ^ ab.2)),
                  ← Finset.sum_sub_distrib, map_sum]
              refine Finset.sum_eq_zero fun ab _ => ?_
              rw [← mul_sub, map_mul, hqv ab.val ab.property xv qv zv hlo hhi hzc, mul_zero]
          -- Express `Bv^(d'-r') * Zv^r'` using vanishing of `fS = ∏_{s=M}^{M+h}(S-s)`
          -- and `fZ = ∏_{t=0}^c(z-t)` on the box!
          -- Note `S = Bv + Zv`!
          have hvan_box : ∀ (xv qv zv : ℕ), M ≤ xv + qv + zv → xv + qv + zv < b → zv ≤ c →
              let ev := fun i : Fin 3 =>
                match i with | 0 => (xv : F) | 1 => (qv : F) | 2 => (zv : F)
              aeval ev (fallPoly (Sv - C (M : F)) (h + 1)) = 0 ∧
              aeval ev (fallPoly Zv (c + 1)) = 0 := by
            intro xv qv zv hlo hhi hzc ev
            exact ⟨eval_fallPoly_natCast _ ev (xv + qv + zv - M) (h + 1)
                (by simp [Sv, ev, Nat.cast_sub hlo]) (by omega),
              eval_fallPoly_natCast _ ev zv (c + 1) (by simp [Zv, ev]) (by omega)⟩
          let spanLo := Submodule.span F
            ((fun ab : ℕ × ℕ => Bv ^ (ab.1 - ab.2) * Zv ^ ab.2) ''
              (((range d' ×ˢ range (d' + 1)).filter fun ab => ab.2 ≤ ab.1) : Set (ℕ × ℕ)))
          have hmem_fmt : ∀ p ∈ spanLo, ∃ f : ℕ × ℕ → F,
              p = ∑ ab ∈ (range d' ×ˢ range (d' + 1)).filter (fun ab => ab.2 ≤ ab.1),
                C (f ab) * (Bv ^ (ab.1 - ab.2) * Zv ^ ab.2) := by
            intro p hp
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
            · rintro _ ⟨ab, hab, rfl⟩
              refine ⟨fun x => if x = ab then 1 else 0, ?_⟩
              rw [Finset.sum_eq_single ab]; · simp
              · intro x _ hne'; simp [hne']
              · intro hm; exact absurd hab hm
            · exact ⟨fun _ => 0, by simp⟩
            · rintro _ _ _ _ ⟨f1, rfl⟩ ⟨f2, rfl⟩
              exact ⟨fun ab => f1 ab + f2 ab, by simp [map_add, add_mul, Finset.sum_add_distrib]⟩
            · rintro s _ _ ⟨f, rfl⟩
              exact ⟨fun ab => s * f ab, by
                rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun ab _ => by
                  rw [smul_eq_C_mul, ← mul_assoc, map_mul]⟩
          have hBZ_mem : ∀ i j : ℕ, i + j < d' → Bv ^ i * Zv ^ j ∈ spanLo := fun i j hij => by
            refine Submodule.subset_span ⟨(i + j, j), ?_, by simp⟩
            simp only [mem_coe, mem_filter, mem_product, mem_range]; omega
          have hpow_shift : ∀ (u : MvPolynomial (Fin 3) F) (a0 : F) (n : ℕ),
              ∃ c : ℕ → F, u ^ n - (u - C a0) ^ n = ∑ k ∈ range n, C (c k) * u ^ k := by
            intro u a0 n
            refine ⟨fun k => -((n.choose k : F) * (-a0) ^ (n - k)), ?_⟩
            have hadd : (u - C a0) ^ n = ∑ k ∈ range (n + 1),
                u ^ k * (-C a0) ^ (n - k) * (n.choose k : MvPolynomial (Fin 3) F) := by
              rw [sub_eq_add_neg, add_pow]
            rw [hadd, Finset.sum_range_succ]
            simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
            rw [show u ^ n - (∑ k ∈ range n, u ^ k * (-C a0) ^ (n - k) * ↑(n.choose k) + u ^ n) =
                -(∑ k ∈ range n, u ^ k * (-C a0) ^ (n - k) * ↑(n.choose k)) by ring,
                ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [show (-C a0 : MvPolynomial (Fin 3) F) = C (-a0) by simp,
                ← map_pow, ← map_natCast C, map_neg, map_mul, map_pow]
            ring
          have hfall_diff : ∀ (u : MvPolynomial (Fin 3) F) (k : ℕ),
              ∃ c : ℕ → F, u ^ k - fallPoly u k = ∑ j ∈ range k, C (c j) * u ^ j := by
            intro u k
            induction k with
            | zero => exact ⟨fun _ => 0, by simp [fallPoly]⟩
            | succ k ih =>
              obtain ⟨c, hc⟩ := ih
              refine ⟨fun j => (if 0 < j then c (j - 1) else 0)
                  + (if j = k then (k : F) else 0)
                  - (if j < k then (k : F) * c j else 0), ?_⟩
              have hstep : u ^ (k + 1) - fallPoly u (k + 1) =
                  (u ^ k - fallPoly u k) * (u - C (k : F)) + C (k : F) * u ^ k := by
                simp only [fallPoly, prod_range_succ, pow_succ]; ring
              rw [hstep, hc, Finset.sum_mul]
              have hmul : ∑ j ∈ range k, C (c j) * u ^ j * (u - C (k : F)) =
                  (∑ j ∈ range k, C (c j) * u ^ (j + 1)) -
                  (∑ j ∈ range k, C ((k : F) * c j) * u ^ j) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => by simp only [pow_succ, map_mul]; ring
              rw [hmul]
              have h1 : ∑ j ∈ range (k + 1), C (if 0 < j then c (j - 1) else 0) * u ^ j =
                  ∑ j ∈ range k, C (c j) * u ^ (j + 1) := by
                rw [Finset.sum_range_succ']; simp
              have h2 : ∑ j ∈ range (k + 1), C (if j = k then (k : F) else 0) * u ^ j =
                  C (k : F) * u ^ k := by
                rw [Finset.sum_range_succ, ite_eq_left rfl]
                have hz : ∑ j ∈ range k, C (if j = k then (k : F) else 0) * u ^ j = 0 :=
                  Finset.sum_eq_zero fun j hj => by
                    rw [ite_eq_right (ne_of_lt (mem_range.mp hj)), map_zero, zero_mul]
                rw [hz, zero_add]
              have h3 : ∑ j ∈ range (k + 1), C (if j < k then (k : F) * c j else 0) * u ^ j =
                  ∑ j ∈ range k, C ((k : F) * c j) * u ^ j := by
                rw [Finset.sum_range_succ]; simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul,
                  add_zero]
                exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range.mp hj)]
              simp only [map_sub, map_add, sub_mul, add_mul, Finset.sum_sub_distrib,
                Finset.sum_add_distrib, h1, h2, h3]
              ring
          have hSZ_mem : ∀ n m' : ℕ, n + m' < d' →
              (Sv - C (M : F)) ^ n * Zv ^ m' ∈ spanLo := by
            intro n m' hm'
            have hgrow : ∀ k : ℕ, k + m' < d' →
                (Sv - C (M : F)) ^ k * Zv ^ m' ∈
                  Submodule.span F ((fun ab : ℕ × ℕ => Bv ^ ab.1 * Zv ^ ab.2) ''
                    {ab : ℕ × ℕ | ab.1 + ab.2 < k + m' + 1}) := by
              intro k; induction k with
              | zero =>
                intro _; simp only [pow_zero, one_mul]
                exact Submodule.subset_span ⟨(0, m'), by change 0 + m' < _; omega, by simp⟩
              | succ k ihk =>
                intro hk'
                have hprev := ihk (by omega)
                have hm1 : ∀ p ∈ Submodule.span F
                      ((fun ab : ℕ × ℕ => Bv ^ ab.1 * Zv ^ ab.2) ''
                        {ab : ℕ × ℕ | ab.1 + ab.2 < k + m' + 1}),
                    p * (Sv - C (M : F)) ∈ Submodule.span F
                      ((fun ab : ℕ × ℕ => Bv ^ ab.1 * Zv ^ ab.2) ''
                        {ab : ℕ × ℕ | ab.1 + ab.2 < k + 1 + m' + 1}) := by
                  intro p hp
                  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
                  · rintro _ ⟨⟨i, j⟩, hij, rfl⟩
                    have hlt : i + j < k + m' + 1 := hij
                    rw [show Sv - C (M : F) = Bv + Zv - C (M : F) by dsimp [Sv, Bv, Zv]]
                    rw [show Bv ^ i * Zv ^ j * (Bv + Zv - C (M : F)) =
                        Bv ^ (i + 1) * Zv ^ j + Bv ^ i * Zv ^ (j + 1)
                        - (M : F) • (Bv ^ i * Zv ^ j) by
                      rw [smul_eq_C_mul, pow_succ, pow_succ]; ring]
                    refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_)
                      (Submodule.smul_mem _ _ ?_)
                    · exact Submodule.subset_span ⟨(i + 1, j), by change i + 1 + j < _; omega, rfl⟩
                    · exact Submodule.subset_span
                        ⟨(i, j + 1), by change i + (j + 1) < _; omega, rfl⟩
                    · exact Submodule.subset_span ⟨(i, j), by change i + j < _; omega, rfl⟩
                  · rw [zero_mul]; exact Submodule.zero_mem _
                  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
                  · intro s a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
                rw [show (Sv - C (M : F)) ^ (k + 1) * Zv ^ m' =
                    ((Sv - C (M : F)) ^ k * Zv ^ m') * (Sv - C (M : F)) by rw [pow_succ]; ring]
                exact hm1 _ hprev
            refine (Submodule.span_le.mpr ?_) (hgrow n hm')
            rintro _ ⟨⟨i, j⟩, hij, rfl⟩
            have : i + j < n + m' + 1 := hij
            exact hBZ_mem i j (by omega)
          have hd_lt_char : ringChar F = 0 ∨ d' < ringChar F := by
            rcases hch with h0 | hlt
            · exact Or.inl h0
            · exact Or.inr (by omega)
          obtain ⟨g, qS, qZ, hg_supp, hqS_supp, hqZ_supp, hhom⟩ :=
            rect_hom_span (F := F) (h := h) (c := c) (d0 := d') (r0 := r') hd_lt_char hr'
          have hhom' := hhom (Sv - C (M : F)) Zv
          rw [show (Sv - C (M : F)) - Zv = Bv - C (M : F) by dsimp [Sv, Bv, Zv]; ring] at hhom'
          let Q0 : MvPolynomial (Fin 3) F :=
            ∑ β ∈ range (d' + 1), C (g β) * (Bv ^ (d' - β) * Zv ^ β)
          have hQ0_mem : Q0 ∈ G d' := by
            refine Submodule.sum_mem _ fun β hβ => ?_
            by_cases hgz : g β = 0
            · simp [hgz]
            · obtain ⟨hβh, hβc, hβsum⟩ := hg_supp β hβ hgz
              have hmemβ : (d', β) ∈ Uset d' := by
                simp only [Uset, mem_filter, mem_product, mem_range] at hβ ⊢; omega
              rw [show C (g β) * (Bv ^ (d' - β) * Zv ^ β) = g β • (Bv ^ (d' - β) * Zv ^ β) by
                rw [smul_eq_C_mul]]
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(d', β), hmemβ, rfl⟩)
          have hshift_lo : ∀ β ≤ d',
              (Bv ^ (d' - β) - (Bv - C (M : F)) ^ (d' - β)) * Zv ^ β ∈ spanLo := by
            intro β hβ
            obtain ⟨cf, hcf⟩ := hpow_shift Bv (M : F) (d' - β)
            rw [hcf, Finset.sum_mul]
            refine Submodule.sum_mem _ fun k hk => ?_
            have hkd : k < d' - β := mem_range.mp hk
            rw [mul_assoc, show C (cf k) * (Bv ^ k * Zv ^ β) = cf k • (Bv ^ k * Zv ^ β) by
              rw [smul_eq_C_mul]]
            exact Submodule.smul_mem _ _ (hBZ_mem k β (by omega))
          obtain ⟨cS, hcS⟩ := hfall_diff (Sv - C (M : F)) (h + 1)
          obtain ⟨cZ, hcZ⟩ := hfall_diff Zv (c + 1)
          let pS := ∑ k ∈ range (d' + 1),
            C (qS.coeff k) * ((Sv - C (M : F)) ^ k * Zv ^ (d' - h - 1 - k))
          let pZ := ∑ k ∈ range (d' + 1),
            C (qZ.coeff k) * ((Sv - C (M : F)) ^ k * Zv ^ (d' - c - 1 - k))
          let Rlo := (Bv ^ (d' - r') - (Bv - C (M : F)) ^ (d' - r')) * Zv ^ r'
            - (∑ β ∈ range (d' + 1),
              C (g β) * ((Bv ^ (d' - β) - (Bv - C (M : F)) ^ (d' - β)) * Zv ^ β))
            + ((Sv - C (M : F)) ^ (h + 1) - fallPoly (Sv - C (M : F)) (h + 1)) * pS
            + (Zv ^ (c + 1) - fallPoly Zv (c + 1)) * pZ
          have hRlo_mem : Rlo ∈ spanLo := by
            refine Submodule.add_mem _
              (Submodule.add_mem _ (Submodule.sub_mem _ (hshift_lo r' hr') ?_) ?_) ?_
            · refine Submodule.sum_mem _ fun β hβ => ?_
              rw [show C (g β) * _ = g β • _ by rw [smul_eq_C_mul]]
              exact Submodule.smul_mem _ _ (hshift_lo β (by rw [mem_range] at hβ; omega))
            · rw [hcS, Finset.sum_mul]
              refine Submodule.sum_mem _ fun j hj => ?_
              dsimp only [pS]; rw [Finset.mul_sum]
              refine Submodule.sum_mem _ fun k _ => ?_
              by_cases hqk : qS.coeff k = 0
              · simp [hqk]
              · have hkb := hqS_supp k hqk
                have hjlt : j < h + 1 := mem_range.mp hj
                have heq_t : C (cS j) * (Sv - C (M : F)) ^ j *
                    (C (qS.coeff k) * ((Sv - C (M : F)) ^ k * Zv ^ (d' - h - 1 - k))) =
                    (cS j * qS.coeff k) • ((Sv - C (M : F)) ^ (j + k) * Zv ^ (d' - h - 1 - k)) := by
                  rw [smul_eq_C_mul, map_mul, pow_add]; ring
                rw [heq_t]
                exact Submodule.smul_mem _ _ (hSZ_mem (j + k) (d' - h - 1 - k) (by omega))
            · rw [hcZ, Finset.sum_mul]
              refine Submodule.sum_mem _ fun j hj => ?_
              dsimp only [pZ]; rw [Finset.mul_sum]
              refine Submodule.sum_mem _ fun k _ => ?_
              by_cases hqk : qZ.coeff k = 0
              · simp [hqk]
              · have hkb := hqZ_supp k hqk
                have hjlt : j < c + 1 := mem_range.mp hj
                have heq_t : C (cZ j) * Zv ^ j *
                    (C (qZ.coeff k) * ((Sv - C (M : F)) ^ k * Zv ^ (d' - c - 1 - k))) =
                    (cZ j * qZ.coeff k) • ((Sv - C (M : F)) ^ k * Zv ^ (j + (d' - c - 1 - k))) := by
                  rw [smul_eq_C_mul, map_mul, pow_add]; ring
                rw [heq_t]
                exact Submodule.smul_mem _ _ (hSZ_mem k (j + (d' - c - 1 - k)) (by omega))
          obtain ⟨Qlo, hQlo_mem, hQlo_van⟩ := hlower_reduce Rlo (hmem_fmt Rlo hRlo_mem)
          refine ⟨Q0 + Qlo, fun xv qv zv hlo hhi hzc => ?_, Submodule.add_mem _ hQ0_mem hQlo_mem⟩
          obtain ⟨hvS, hvZ⟩ := hvan_box xv qv zv hlo hhi hzc
          have hid : Bv ^ (d' - r') * Zv ^ r' - Q0 - Rlo =
              fallPoly (Sv - C (M : F)) (h + 1) * pS + fallPoly Zv (c + 1) * pZ := by
            dsimp only [Rlo, Q0, pS, pZ]
            have hsum_s : ∑ β ∈ range (d' + 1), C (g β) * (Bv ^ (d' - β) * Zv ^ β)
                - ∑ β ∈ range (d' + 1),
                  C (g β) * ((Bv ^ (d' - β) - (Bv - C (M : F)) ^ (d' - β)) * Zv ^ β) =
                ∑ β ∈ range (d' + 1), C (g β) * ((Bv - C (M : F)) ^ (d' - β) * Zv ^ β) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun β _ => by ring
            linear_combination hhom' - hsum_s
          have h1 : aeval (fun i : Fin 3 =>
              match i with | 0 => (xv : F) | 1 => (qv : F) | 2 => (zv : F))
              (Bv ^ (d' - r') * Zv ^ r' - Q0 - Rlo) = 0 := by
            rw [hid, map_add, map_mul, map_mul, hvS, hvZ, zero_mul, zero_mul, add_zero]
          have h2 := hQlo_van xv qv zv hlo hhi hzc
          simp only [map_sub, map_add] at h1 h2 ⊢
          linear_combination h1 + h2
      obtain ⟨Q, hQ_van, hQ_mem⟩ := hspan_rect (j + r) r hjr_le (by omega)
      have hQ_van' : ∀ (xv qv zv : ℕ), M ≤ xv + qv + zv → xv + qv + zv < b → zv ≤ c →
          aeval (fun i : Fin 3 => match i with | 0 => (xv : F) | 1 => (qv : F) | 2 => (zv : F))
            (Bv ^ j * Zv ^ r - Q) = 0 := fun xv qv zv hlo hhi hzc => by
        simpa only [Nat.add_sub_cancel] using hQ_van xv qv zv hlo hhi hzc
      have hBv_led : LedBy Bv (exp3 0 1 0) := by
        have h1 := ledBy_add_lt (p := (X 1 : MvPolynomial (Fin 3) F)) (q := X 0)
          (ledBy_X 1) (by
            intro μ hμ
            rw [hmem_X 0 μ hμ]
            exact Or.inl (by
              have h1 : wt3 (Finsupp.single (0 : Fin 3) 1) = 1 := by simp [wt3]
              have h2 : wt3 (Finsupp.single (1 : Fin 3) 1) = 2 := by simp [wt3]
              change wt3 (Finsupp.single (0 : Fin 3) 1) < wt3 (Finsupp.single (1 : Fin 3) 1)
              omega))
        simpa [Bv, show Finsupp.single (1 : Fin 3) 1 = exp3 0 1 0 by
          ext k; fin_cases k <;> simp [exp3],
          add_comm] using h1
      have hZv_led : LedBy Zv (exp3 0 0 1) := by
        simpa [Zv, show Finsupp.single (2 : Fin 3) 1 = exp3 0 0 1 by
          ext k; fin_cases k <;> simp [exp3]]
          using ledBy_X (F := F) 2
      have htop_led : LedBy (Bv ^ j * Zv ^ r) (exp3 0 j r) := by
        have h3 := ledBy_mul (ledBy_pow hBv_led j) (ledBy_pow hZv_led r)
        convert h3 using 1; ext k; fin_cases k <;> simp [exp3]
      have hBv_pow_supp : ∀ n : ℕ, ∀ m ∈ (Bv ^ n).support, m 0 + m 1 = n ∧ m 2 = 0 := fun n => by
        induction n with
        | zero => intro m hm; simp [support_one] at hm; subst hm; simp
        | succ n ih =>
          intro m hm; rw [pow_succ] at hm
          obtain ⟨ma, hma, mb, hmb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
          have ha' := ih ma hma
          have hb' : mb = Finsupp.single 0 1 ∨ mb = Finsupp.single 1 1 := by
            rcases mem_union.mp (support_add hmb) with h0 | h1'
            · left; exact hmem_X 0 mb h0
            · right; exact hmem_X 1 mb h1'
          rcases hb' with rfl | rfl <;> simp [Finsupp.add_apply] <;> omega
      have hZpow : ∀ n : ℕ, (Zv ^ n : MvPolynomial (Fin 3) F) = monomial (Finsupp.single 2 n) 1 :=
        fun n => MvPolynomial.X_pow_eq_monomial
      have hQ_supp : ∀ μ ∈ Q.support,
          μ 0 + μ 1 + μ 2 ≤ j + r ∧ wt3 μ < 2 * j + 3 * r ∧ μ 2 ≤ c := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ_mem
        · rintro _ ⟨⟨a, β⟩, hab, rfl⟩ μ hμ
          have hab' : a ≤ j + r ∧ β ≤ c ∧ β ≤ a ∧ β ≤ h ∧ a ≤ h + c ∧ a + β ≤ h + c := by
            simp only [mem_coe, mem_filter, mem_product, mem_range] at hab
            exact ⟨by omega, by omega, hab.2.1, hab.2.2.1, hab.2.2.2.1, hab.2.2.2.2⟩
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hμ)
          have hm1' := hBv_pow_supp (a - β) m1 hm1
          have hm2_eq : m2 = Finsupp.single (2 : Fin 3) β := by
            rw [hZpow β] at hm2
            exact mem_singleton.mp (support_monomial_subset hm2)
          subst hm2_eq
          have hwt_eq : wt3 (m1 + Finsupp.single (2 : Fin 3) β) = m1 0 + 2 * m1 1 + 3 * β := by
            simp [wt3, Finsupp.add_apply, hm1'.2]
          have h012 : (m1 + Finsupp.single (2 : Fin 3) β) 0 = m1 0 ∧
              (m1 + Finsupp.single (2 : Fin 3) β) 1 = m1 1 ∧
              (m1 + Finsupp.single (2 : Fin 3) β) 2 = β := by
            simp [hm1'.2]
          omega
        · intro μ hμ; simp at hμ
        · intro _ _ _ _ h1 h2 μ hμ
          rcases mem_union.mp (support_add hμ) with h' | h'
          · exact h1 μ h'
          · exact h2 μ h'
        · intro _ _ _ hp μ hμ; exact hp μ (support_smul hμ)
      refine ⟨Bv ^ j * Zv ^ r - Q, ?_, ?_, hQ_van'⟩
      · rw [sub_eq_add_neg]
        refine ledBy_add_lt htop_led fun μ hμ => ?_
        rw [support_neg] at hμ
        exact Or.inl (by
          have hqlt := (hQ_supp μ hμ).2.1
          have hexp : wt3 (exp3 0 j r) = 2 * j + 3 * r := by
            simp [wt3, exp3_0, exp3_1, exp3_2]
          change wt3 μ < wt3 (exp3 0 j r)
          omega)
      · intro μ hμ
        rw [sub_eq_add_neg] at hμ
        rcases mem_union.mp (support_add hμ) with h1 | h2
        · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h1)
          have hm1' := hBv_pow_supp j m1 hm1
          have hm2_eq : m2 = Finsupp.single 2 r := by
            rw [hZpow r] at hm2
            exact mem_singleton.mp (support_monomial_subset hm2)
          subst hm2_eq
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
            add_zero, wt3] at hm1' ⊢
          exact ⟨by omega, by omega, by omega⟩
        · rw [support_neg] at h2
          have := hQ_supp μ h2; exact ⟨this.1, le_of_lt this.2.1, this.2.2⟩
    have hjr_gt : h + c < x.2.1 + 2 * x.2.2 := by dsimp [h]; omega
    obtain ⟨Q, hQ_led, hQ_supp, hQ_van⟩ := hrect x.2.1 x.2.2 (by omega) hxr hjr_gt
    refine ⟨X 0 ^ x.1 * Q, ?_, hmem_cap _ ?_, ?_⟩
    · have hl := ledBy_mul (ledBy_pow (ledBy_X (F := F) 0) x.1) hQ_led
      convert hl using 1; ext k; fin_cases k <;> simp [exp3]
    · intro μ hμ
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hμ)
      have hm1_eq : m1 = Finsupp.single 0 x.1 := by
        have hxpow : (X 0 ^ x.1 : MvPolynomial (Fin 3) F) = monomial (Finsupp.single 0 x.1) 1 :=
          MvPolynomial.X_pow_eq_monomial
        rw [hxpow] at hm1; exact mem_singleton.mp (support_monomial_subset hm1)
      subst hm1_eq
      have h2' := hQ_supp m2 hm2
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte,
        zero_add, wt3] at h2' ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro p hp
      obtain ⟨xv, qv, zv, _, _, _, hzc, hlo, hhi, hp0, hp1, hp2⟩ := hP_mem p hp
      have hv := hQ_van xv qv zv hlo hhi hzc
      have heq_ev : p = (fun i : Fin 3 =>
          match i with | 0 => (xv : F) | 1 => (qv : F) | 2 => (zv : F)) := by
        funext i; fin_cases i <;> assumption
      rw [heq_ev, map_mul, hv, mul_zero]

end
end ProximityGap.TiltedHilbertBlocks
