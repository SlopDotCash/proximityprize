/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.ToMathlib.RingTheory.Nullstellensatz.BidegreeIncidence
import ArkLib.Research.ProximityGap.Frontier.LocalIncidence
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedTaylor
import ArkLib.Research.ProximityGap.Frontier.ShiftedPowerLift
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Extended Taylor chart graph degree and bidegree regular-pair incidence

Formalizes `extended-taylor-chart.md` (3) and its `pinned-incidence.md` specialization:
for a nonzero `g₀ : MvPolynomial σ F` of degree `d₁ = g₀.totalDegree` and a polynomial `h`
of bidegree `(1, v₂)` in `(z, q)` coprime to `rename some g₀`, the pullback of
`Ideal.span {rename some g₀, h}` along `bidegreeMap σ F 1 e` satisfies the exact
4-term inclusion-exclusion Hilbert-function bound whose degree-`(n-1)` leading coefficient
yields affine degree at most `d₁ * (e ^ (n - 1) + (n - 1) * v₂ * e ^ (n - 2))`.
-/
set_option autoImplicit false
namespace ProximityGap.ExtendedTaylorChart
open MvPolynomial Finset
open scoped BigOperators
noncomputable section

variable {F σ : Type*} [Field F]

/-- If `g₀ ≠ 0` and `(rename some g₀) * w ∈ restrictBidegree σ F a b` with
`g₀.totalDegree ≤ b`, then `w ∈ restrictBidegree σ F a (b - g₀.totalDegree)`. -/
theorem mem_restrictBidegree_of_mul_rename_some [Finite σ]
    {g₀ : MvPolynomial σ F} (hg0 : g₀ ≠ 0)
    {w : MvPolynomial (Option σ) F} {a b : ℕ} (hd : g₀.totalDegree ≤ b)
    (hm : rename some g₀ * w ∈ restrictBidegree σ F a b) :
    w ∈ restrictBidegree σ F a (b - g₀.totalDegree) := by
  classical
  let eqv : MvPolynomial (Option σ) F ≃ₐ[F] Polynomial (MvPolynomial σ F) :=
    optionEquivLeft F σ
  have hren : eqv (rename some g₀) = Polynomial.C g₀ := by
    clear hg0 hd hm
    induction g₀ using MvPolynomial.induction_on with
    | C c => simp [eqv]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp, eqv]
  have heq : eqv (rename some g₀ * w) = Polynomial.C g₀ * eqv w := by
    rw [map_mul, hren]
  have hmem_iff : ∀ (p : MvPolynomial (Option σ) F) (A B : ℕ),
      p ∈ restrictBidegree σ F A B ↔
        ∀ k, (eqv p).coeff k ≠ 0 → k ≤ A ∧ ((eqv p).coeff k).totalDegree ≤ B := by
    intro p A B
    rw [mem_restrictBidegree]
    constructor
    · intro hp k hk
      have hne : ((eqv p).coeff k).support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he; exact hk (MvPolynomial.support_eq_empty.mp he)
      obtain ⟨e0, he0⟩ := hne
      have hk_mem : ∀ e ∈ ((eqv p).coeff k).support,
          e.optionElim k ∈ p.support := fun e he => by
        rw [MvPolynomial.mem_support_iff]
        have := MvPolynomial.mem_support_iff.mp he
        rwa [optionEquivLeft_coeff_coeff] at this
      have hkA : k ≤ A := by
        have hb := (hp _ (hk_mem e0 he0)).1
        rwa [Finsupp.optionElim_apply_none] at hb
      refine ⟨hkA, ?_⟩
      rw [totalDegree]
      apply Finset.sup_le
      intro e he
      have hb := (hp _ (hk_mem e he)).2
      rw [Finsupp.some_optionElim] at hb
      exact hb
    · intro h m hm
      have hme : m.some.optionElim (m none) = m := Finsupp.optionElim_some m
      have hcoeff : ((eqv p).coeff (m none)).coeff m.some ≠ 0 := by
        rw [optionEquivLeft_coeff_coeff, hme]; exact MvPolynomial.mem_support_iff.mp hm
      have hk_ne : (eqv p).coeff (m none) ≠ 0 := fun hz => hcoeff (by simp [hz])
      obtain ⟨h1, h2⟩ := h (m none) hk_ne
      exact ⟨h1, (le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)).trans h2⟩
  rw [hmem_iff] at hm ⊢
  intro k hk
  have hck : (eqv (rename some g₀ * w)).coeff k = g₀ * (eqv w).coeff k := by
    rw [heq, Polynomial.coeff_C_mul]
  have hne : (eqv (rename some g₀ * w)).coeff k ≠ 0 := by
    rw [hck]; exact mul_ne_zero hg0 hk
  obtain ⟨h1, h2⟩ := hm k hne
  rw [hck, totalDegree_mul_of_isDomain hg0 hk] at h2
  exact ⟨h1, by omega⟩

/-- Exact 4-term inclusion-exclusion Hilbert-function bound for a regular pair
`(rename some g₀, h)` of bidegrees `(0, g₀.totalDegree)` and `(1, v₂)`. -/
theorem finrank_quotientBidegreeLE_pair_le [Finite σ]
    {g₀ : MvPolynomial σ F} {h : MvPolynomial (Option σ) F} {v₂ A B : ℕ}
    (hg0 : g₀ ≠ 0)
    (hcop : ∀ u v : MvPolynomial (Option σ) F, rename some g₀ * u + h * v = 0 →
      rename some g₀ ∣ v)
    (hh : h ∈ restrictBidegree σ F 1 v₂)
    (hA : 1 ≤ A) (hv : g₀.totalDegree + v₂ ≤ B) :
    Module.finrank F (quotientBidegreeLE (Ideal.span {rename some g₀, h}) A B) ≤
      ((A + 1) * (B + Nat.card σ).choose (Nat.card σ)
        - (A + 1) * (B - g₀.totalDegree + Nat.card σ).choose (Nat.card σ))
      - (A * (B - v₂ + Nat.card σ).choose (Nat.card σ)
        - A * (B - g₀.totalDegree - v₂ + Nat.card σ).choose (Nat.card σ)) := by
  let g : MvPolynomial (Option σ) F := rename some g₀
  let v₁ := g₀.totalDegree
  have hg_ne : g ≠ 0 := fun hz =>
    hg0 (rename_injective some (Option.some_injective σ) (by simpa [g] using hz))
  have hg_mem : g ∈ restrictBidegree σ F 0 v₁ := by
    classical
    rw [mem_restrictBidegree]
    intro m hm
    have hsup : g.support = g₀.support.image (Finsupp.mapDomain some) :=
      MvPolynomial.support_rename_of_injective (Option.some_injective σ)
    have hm' : m ∈ g₀.support.image (Finsupp.mapDomain some) := hsup ▸ hm
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm'
    refine ⟨?_, ?_⟩
    · simp [Finsupp.mapDomain, Finsupp.sum_apply]
    · have hsome : (Finsupp.mapDomain some e).some = e := by
        ext i
        change (Finsupp.mapDomain some e) (some i) = e i
        simp [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply, eq_comm]
      rw [hsome]
      exact le_totalDegree he
  let I := Ideal.span ({g, h} : Set (MvPolynomial (Option σ) F))
  let π := (Ideal.Quotient.mkₐ F I).toLinearMap.domRestrict (restrictBidegree σ F A B)
  let R₁ := restrictBidegree σ F A (B - v₁)
  let R₂ := restrictBidegree σ F (A - 1) (B - v₂)
  let R₁₂ := restrictBidegree σ F (A - 1) (B - v₁ - v₂)
  let μ : (R₁ × R₂) →ₗ[F] restrictBidegree σ F A B :=
    { toFun := fun p => ⟨g * p.1.val + h * p.2.val, by
        apply Submodule.add_mem
        · have := mul_mem_restrictBidegree hg_mem p.1.2
          rwa [zero_add, Nat.add_sub_cancel' (by omega)] at this
        · have := mul_mem_restrictBidegree hh p.2.2
          rwa [Nat.add_sub_cancel' hA, Nat.add_sub_cancel' (by omega)] at this⟩
      map_add' := fun p q => Subtype.ext (by simp; ring)
      map_smul' := fun c p => Subtype.ext (by simp) }
  let ι : R₁₂ →ₗ[F] (R₁ × R₂) :=
    { toFun := fun w =>
        (⟨-h * w.val, by
            have := mul_mem_restrictBidegree (Submodule.neg_mem _ hh) w.2
            rw [Nat.add_sub_cancel' hA, show v₂ + (B - v₁ - v₂) = B - v₁ by omega] at this
            exact this⟩,
         ⟨g * w.val, by
            have := mul_mem_restrictBidegree hg_mem w.2
            rw [zero_add, show v₁ + (B - v₁ - v₂) = B - v₂ by omega] at this
            exact this⟩)
      map_add' := fun w₁ w₂ => Prod.ext (Subtype.ext (by simp; ring)) (Subtype.ext (by simp; ring))
      map_smul' := fun c w => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  have hι_inj : Function.Injective ι := fun w₁ w₂ he =>
    Subtype.ext (mul_left_cancel₀ hg_ne (congrArg (fun p : R₁ × R₂ => p.2.val) he))
  have hι_ker : LinearMap.range ι ≤ LinearMap.ker μ := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]; apply Subtype.ext
    change g * (-h * w.val) + h * (g * w.val) = 0; ring
  have hker_le : LinearMap.ker μ ≤ LinearMap.range ι := by
    rintro ⟨u, v⟩ hker
    have heq : g * u.val + h * v.val = 0 := congrArg Subtype.val hker
    obtain ⟨w, hw⟩ := hcop u.val v.val heq
    have hu : u.val = -h * w := by
      have hfac : g * (u.val + h * w) = 0 := by rw [hw] at heq; linear_combination heq
      have h0 : u.val + h * w = 0 := (mul_eq_zero.mp hfac).resolve_left hg_ne
      linear_combination h0
    have hw_mem : w ∈ R₁₂ := by
      have hv_mem : rename some g₀ * w ∈ restrictBidegree σ F (A - 1) (B - v₂) := by
        rw [← hw]; exact v.2
      have hres := mem_restrictBidegree_of_mul_rename_some hg0 (by omega) hv_mem
      rwa [Nat.sub_right_comm] at hres
    refine ⟨⟨w, hw_mem⟩, Prod.ext (Subtype.ext hu.symm) (Subtype.ext hw.symm)⟩
  have hμ_range : LinearMap.range μ ≤ LinearMap.ker π := by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    rw [LinearMap.mem_ker]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.add_mem _ ?_ ?_)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have hrπ := π.finrank_range_add_finrank_ker
  have hrange : LinearMap.range π = quotientBidegreeLE I A B := by
    rw [quotientBidegreeLE, LinearMap.range_domRestrict]
  rw [hrange] at hrπ
  have hrμ := μ.finrank_range_add_finrank_ker
  have hk_eq : Module.finrank F (LinearMap.ker μ) = Module.finrank F R₁₂ := by
    rw [le_antisymm hker_le hι_ker, LinearMap.finrank_range_of_inj hι_inj]
  have hp : Module.finrank F (R₁ × R₂) = Module.finrank F R₁ + Module.finrank F R₂ :=
    Module.finrank_prod
  have hsub := Submodule.finrank_mono hμ_range
  have h1 : Module.finrank F (restrictBidegree σ F A B) =
      (A + 1) * (B + Nat.card σ).choose (Nat.card σ) := finrank_restrictBidegree ..
  have h2 : Module.finrank F R₁ =
      (A + 1) * (B - v₁ + Nat.card σ).choose (Nat.card σ) := finrank_restrictBidegree ..
  have h3 : Module.finrank F R₂ =
      (A - 1 + 1) * (B - v₂ + Nat.card σ).choose (Nat.card σ) := finrank_restrictBidegree ..
  have h4 : Module.finrank F R₁₂ =
      (A - 1 + 1) * (B - v₁ - v₂ + Nat.card σ).choose (Nat.card σ) := finrank_restrictBidegree ..
  rw [Nat.sub_add_cancel hA] at h3 h4
  have hle1 : (A + 1) * (B - v₁ + Nat.card σ).choose (Nat.card σ) ≤
      (A + 1) * (B + Nat.card σ).choose (Nat.card σ) :=
    Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  have hle2 : A * (B - v₁ - v₂ + Nat.card σ).choose (Nat.card σ) ≤
      A * (B - v₂ + Nat.card σ).choose (Nat.card σ) :=
    Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  have hle3 : A * (B - v₂ + Nat.card σ).choose (Nat.card σ) -
      A * (B - v₁ - v₂ + Nat.card σ).choose (Nat.card σ) ≤
      (A + 1) * (B + Nat.card σ).choose (Nat.card σ) -
      (A + 1) * (B - v₁ + Nat.card σ).choose (Nat.card σ) := by
    have : Module.finrank F R₁ + (Module.finrank F R₂ - Module.finrank F R₁₂) =
        Module.finrank F (LinearMap.range μ) := by omega
    rw [h2, h3, h4] at this
    rw [h1] at hrπ
    omega
  change Module.finrank F (quotientBidegreeLE I A B) ≤
    ((A + 1) * (B + Nat.card σ).choose (Nat.card σ)
      - (A + 1) * (B - v₁ + Nat.card σ).choose (Nat.card σ))
    - (A * (B - v₂ + Nat.card σ).choose (Nat.card σ)
      - A * (B - v₁ - v₂ + Nat.card σ).choose (Nat.card σ))
  omega

/-- Explicit degree-3 polynomial upper bound on the 4-term inclusion-exclusion for `σ = Fin 4`,
generalized bidegree `(a, b)`. -/
def q4 (p : Polynomial ℚ) : Polynomial ℚ :=
  (p + 1) * (p + 2) * (p + 3) * (p + 4)

def pairHilbertPoly (a b v₁ v₂ : ℕ) : Polynomial ℚ :=
  let t := Polynomial.C (a : ℚ) * Polynomial.X
  let s := Polynomial.C (b : ℚ) * Polynomial.X
  Polynomial.C ((1 : ℚ) / 24) *
    ((t + 1) * (q4 s - q4 (s - Polynomial.C (v₁ : ℚ)))
      - t * (q4 (s - Polynomial.C (v₂ : ℚ))
        - q4 (s - Polynomial.C ((v₁ + v₂ : ℕ) : ℚ))))

theorem q4_eval_natCast (n : ℕ) : (q4 Polynomial.X).eval (n : ℚ) = 24 * ((n + 4).choose 4 : ℚ) := by
  have hch : 24 * (n + 4).choose 4 = (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
    have h4 := Nat.choose_succ_right_eq (n + 4) 3
    have h3 := Nat.choose_succ_right_eq (n + 4) 2
    have h2 := Nat.choose_succ_right_eq (n + 4) 1
    have h1 := Nat.choose_one_right (n + 4)
    norm_num at h4 h3 h2
    nlinarith
  have := congrArg (fun k : ℕ => (k : ℚ)) hch
  push_cast at this
  simp only [q4, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  linarith

theorem pairHilbertPoly_eq_explicit (a b v₁ v₂ : ℕ) :
    pairHilbertPoly a b v₁ v₂ =
      Polynomial.C (((v₁ * (b ^ 3 + 3 * a * v₂ * b ^ 2) : ℕ) : ℚ) / 6) * Polynomial.X ^ 3
      + Polynomial.C (((v₁ : ℚ) * ((15 : ℚ) - 3 * v₁) * (b : ℚ) ^ 2
          + 6 * a * v₁ * v₂ * (5 - v₁ - v₂) * b) / 12) * Polynomial.X ^ 2
      + Polynomial.C ((v₁ : ℚ) * ((4 * v₁ ^ 2 - 30 * v₁ + 70) * b
          + a * v₂ * (4 * v₁ ^ 2 + 6 * v₁ * v₂ + 4 * v₂ ^ 2 - 30 * v₁ - 30 * v₂ + 70)) / 24)
        * Polynomial.X
      + Polynomial.C ((v₁ : ℚ) * (-(v₁ : ℚ) ^ 3 + 10 * v₁ ^ 2 - 35 * v₁ + 50) / 24) := by
  apply Polynomial.funext
  intro t
  unfold pairHilbertPoly q4
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  ring

theorem natDegree_pairHilbertPoly_le (a b v₁ v₂ : ℕ) :
    (pairHilbertPoly a b v₁ v₂).natDegree ≤ 3 := by
  rw [pairHilbertPoly_eq_explicit]
  repeat' apply (Polynomial.natDegree_add_le _ _).trans (max_le _ _)
  · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide)
  · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by decide))
  · exact (Polynomial.natDegree_C _).le.trans (by decide)

theorem coeff_pairHilbertPoly_three (a b v₁ v₂ : ℕ) :
    (pairHilbertPoly a b v₁ v₂).coeff 3 =
      ((v₁ * (b ^ 3 + 3 * a * v₂ * b ^ 2) : ℕ) : ℚ) / 6 := by
  rw [pairHilbertPoly_eq_explicit]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

theorem eval_pairHilbertPoly_natCast (a b v₁ v₂ N : ℕ) (hv : v₁ + v₂ ≤ b * N) :
    (pairHilbertPoly a b v₁ v₂).eval (N : ℚ) =
      (((a * N + 1) * (b * N + 4).choose 4 - (a * N + 1) * (b * N - v₁ + 4).choose 4)
        - (a * N * (b * N - v₂ + 4).choose 4
          - a * N * (b * N - v₁ - v₂ + 4).choose 4) : ℕ) := by
  have hev : ∀ k : ℕ, k ≤ b * N →
      (q4 (Polynomial.C (b : ℚ) * Polynomial.X - Polynomial.C (k : ℚ))).eval (N : ℚ) =
        24 * ((b * N - k + 4).choose 4 : ℚ) := by
    intro k hk
    have h := q4_eval_natCast (b * N - k)
    simp only [q4, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at h ⊢
    rw [Nat.cast_sub hk, Nat.cast_mul] at h
    exact h
  have h1 : (q4 (Polynomial.C (b : ℚ) * Polynomial.X)).eval (N : ℚ) =
      24 * ((b * N + 4).choose 4 : ℚ) := by
    have := q4_eval_natCast (b * N)
    simp only [q4, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at this ⊢
    simpa [Nat.cast_mul] using this
  have h2 := hev v₁ (by omega)
  have h3 := hev v₂ (by omega)
  have h4 := hev (v₁ + v₂) hv
  have hl1 : (a * N + 1) * (b * N - v₁ + 4).choose 4 ≤ (a * N + 1) * (b * N + 4).choose 4 :=
    Nat.mul_le_mul_left _ (Nat.choose_le_choose 4 (by omega))
  have hl2 : a * N * (b * N - v₁ - v₂ + 4).choose 4 ≤ a * N * (b * N - v₂ + 4).choose 4 :=
    Nat.mul_le_mul_left _ (Nat.choose_le_choose 4 (by omega))
  have hl3 : a * N * (b * N - v₂ + 4).choose 4 - a * N * (b * N - v₁ - v₂ + 4).choose 4 ≤
      (a * N + 1) * (b * N + 4).choose 4 - (a * N + 1) * (b * N - v₁ + 4).choose 4 := by
    have hconv : (b * N - v₂ + 4).choose 4 - (b * N - v₁ - v₂ + 4).choose 4 ≤
        (b * N + 4).choose 4 - (b * N - v₁ + 4).choose 4 := by
      have hs : ∀ x y z : ℕ, y ≤ x →
          (x - z + 4).choose 4 - (x - z - y + 4).choose 4 ≤
            (x + 4).choose 4 - (x - y + 4).choose 4 := by
        intro x y z _
        have hstep : ∀ m : ℕ, (m + 4).choose 4 - (m - y + 4).choose 4 ≤
            (m + 5).choose 4 - (m + 1 - y + 4).choose 4 := by
          intro m
          by_cases hm : m < y
          · rw [show m - y = 0 by omega, show m + 1 - y = 0 by omega]
            have : (m + 4).choose 4 ≤ (m + 5).choose 4 := Nat.choose_le_choose 4 (by omega)
            omega
          · have hch1 : (m + 5).choose 4 = (m + 4).choose 3 + (m + 4).choose 4 :=
              Nat.choose_succ_succ (m + 4) 3
            have hch2 : (m + 1 - y + 4).choose 4 = (m - y + 4).choose 3 + (m - y + 4).choose 4 := by
              rw [show m + 1 - y + 4 = (m - y + 4) + 1 by omega]
              exact Nat.choose_succ_succ (m - y + 4) 3
            rw [hch1, hch2]
            have h1' : (m - y + 4).choose 3 ≤ (m + 4).choose 3 := Nat.choose_le_choose 3 (by omega)
            have h2' : (m - y + 4).choose 4 ≤ (m + 4).choose 4 := Nat.choose_le_choose 4 (by omega)
            omega
        have hmono : ∀ d m : ℕ, (m + 4).choose 4 - (m - y + 4).choose 4 ≤
            (m + d + 4).choose 4 - (m + d - y + 4).choose 4 := by
          intro d; induction d with
          | zero => intro m; simp
          | succ d ih =>
            intro m; exact (ih m).trans (by
              simpa only [show m + (d + 1) = (m + d) + 1 by omega,
                show m + d + 4 + 1 = m + d + 5 by omega] using hstep (m + d))
        by_cases hzx : z ≤ x
        · simpa [show x - z + z = x by omega] using hmono z (x - z)
        · rw [show x - z = 0 by omega, show 0 - y = 0 by omega]
          simp
      simpa only [show b * N - v₂ - v₁ = b * N - v₁ - v₂ by omega] using
        hs (b * N) v₁ v₂ (by omega)
    calc a * N * (b * N - v₂ + 4).choose 4 - a * N * (b * N - v₁ - v₂ + 4).choose 4
        = a * N * ((b * N - v₂ + 4).choose 4 - (b * N - v₁ - v₂ + 4).choose 4) :=
          (Nat.mul_sub ..).symm
      _ ≤ (a * N + 1) * ((b * N + 4).choose 4 - (b * N - v₁ + 4).choose 4) :=
          Nat.mul_le_mul (Nat.le_succ _) hconv
      _ = (a * N + 1) * (b * N + 4).choose 4 - (a * N + 1) * (b * N - v₁ + 4).choose 4 :=
        Nat.mul_sub ..
  unfold pairHilbertPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  rw [h1, h2, h3, h4, show b * N - (v₁ + v₂) = b * N - v₁ - v₂ by omega]
  rw [Nat.cast_sub hl3, Nat.cast_sub hl1, Nat.cast_sub hl2]
  push_cast
  ring

/-- **Extended graph affine degree bound (`extended-taylor-chart.md` (3)):**
for nonzero `g₀ : MvPolynomial (Fin 4) F` and `h` of bidegree `(1, v₂)` coprime to
`rename some g₀`, the pullback along `bidegreeMap (Fin 4) F a b` has affine degree at most
`g₀.totalDegree * (b ^ 3 + 3 * a * v₂ * b ^ 2)`. -/
theorem affineDegree_comap_bidegreeMap_pair_le
    {g₀ : MvPolynomial (Fin 4) F} {h : MvPolynomial (Option (Fin 4)) F} {a b v₂ : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hg0 : g₀ ≠ 0)
    (hcop : ∀ u v : MvPolynomial (Option (Fin 4)) F, rename some g₀ * u + h * v = 0 →
      rename some g₀ ∣ v)
    (hh : h ∈ restrictBidegree (Fin 4) F 1 v₂)
    (hdim : (affineHilbertPolynomial
      ((Ideal.span {rename some g₀, h}).comap (bidegreeMap (Fin 4) F a b))).natDegree = 3) :
    affineDegree ((Ideal.span {rename some g₀, h}).comap (bidegreeMap (Fin 4) F a b)) ≤
      ((g₀.totalDegree * (b ^ 3 + 3 * a * v₂ * b ^ 2) : ℕ) : ℚ) := by
  refine (affineDegree_le_of_eventually_affineHilbertFunction_le hdim
    (natDegree_pairHilbertPoly_le a b g₀.totalDegree v₂) ?_).trans_eq ?_
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (g₀.totalDegree + v₂))] with N hN
    have h1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hA : 1 ≤ a * N := Nat.mul_pos ha (by omega)
    have hv : g₀.totalDegree + v₂ ≤ b * N :=
      ((le_max_right _ _).trans hN).trans (Nat.le_mul_of_pos_left N hb)
    rw [eval_pairHilbertPoly_natCast a b g₀.totalDegree v₂ N hv, Nat.cast_le]
    have hle := (affineHilbertFunction_comap_bidegreeMap_le
      (Ideal.span {rename some g₀, h}) a b N).trans
      (finrank_quotientBidegreeLE_pair_le hg0 hcop hh hA hv)
    simpa [Nat.card_fin] using hle
  · rw [coeff_pairHilbertPoly_three]
    norm_num; ring

#print axioms mem_restrictBidegree_of_mul_rename_some
#print axioms finrank_quotientBidegreeLE_pair_le
#print axioms pairHilbertPoly_eq_explicit
#print axioms eval_pairHilbertPoly_natCast
#print axioms affineDegree_comap_bidegreeMap_pair_le
end
end ProximityGap.ExtendedTaylorChart
