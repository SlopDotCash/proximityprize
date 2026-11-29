/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.HalfSuccessorJetInterpolation
import Mathlib.Algebra.Order.Chebyshev

/-! # Core-Conditioned Multiplicity, Fixed-Jet Veronese, and Shared-Factor Windows at Eighth Rate

This module supplies the Lean-checkable parts of a written accounting argument for the
second-prime eighth-rate (`n = 2^30`, `k = 2^27`, `d = 2^27 - 1`, `B₂ = 2^31`,
`p₂ = 2^30 (2^129 + 13) + 1`) production windows. It combines four ingredients:

1. **Core-conditioned variable-order mixed-Hasse surfaces** (`h = min(j, 4)` rich heads chosen
   first, local order `r_x = r - u * o_x` at each site `x` of core multiplicity `o_x`).
2. **Global received-line multiplicity excess and greedy off-`T` blow-up height**
   (`Δ(G) = b_G (n - d) + W_G - ∑_x i_x(G) ≥ 0`, greedy largest-capacity-first filling).
3. **Unconditional simultaneous 2D Hermite-Hasse jet interpolation** (`P = p * C(q + 1, 2)`
   independent fixed jet rows for *any* `p` distinct points in `F²` with `p * q ≤ s + 1`,
   arbitrary characteristic, no general-position assumption).
4. **Shared-factor-degree residual resultant maximization** (`residual_charge_le`,
   `linear_residual_le`) with per-`c` dual-`(α, β)` pricing at the `j = 4` bottleneck.

| Window | Errors `e` | `K` | Primary `(r₁, u₁, v₁(4), s₁(4))` | Companion `(r₂, u₂, v₂(4), s₂(4))` | `j = 4` Residual | Max Non-Exceptional Total |
|---|---:|---:|---|---|---:|---:|
| **W0** (`5k - 1`) | `671,088,639` | `1000` | `(6, 1, 14, 123)` | `(11, 2, 25, 82)` | **`110,297`** | **`2,125,224,324`** (`+22,259,324` slack) |
| **W1** (`5k`) | `671,088,640` | `1000` | `(6, 1, 14, 123)` | `(11, 2, 25, 82)` | **`110,297`** | **`2,125,224,327`** (`+22,259,321` slack) |
| **W2** (`(1,1,1,6)` climb) | `678,017,000` | `4000` | `(8, 1, 19, 444)` | `(15, 2, 36, 178)` | **`429,567`** | **`2,147,483,404`** (`+244` slack) |
| **W3** (`Ceiling - 1`) | `679,477,247` | `5000` | `(9, 1, 22, 484)` | `(17, 2, 41, 219)` | **`673,895`** | **`2,136,173,818`** (`+11,309,830` slack) |

## Scope of the formalization

No theorem in this module mentions `ReedSolomon.code`, `epsMCA`, `mcaEvent` or `mcaDeltaStar`.
Sections 1–2 are interpolation theorems: bivariate Hermite–Hasse jet separation over any field,
and existence of the 40 conditioned surfaces on any injective length-`2^30` domain for an owner
function `own` whose coverage and pair bounds are hypotheses (they are not derived from rich
heads here). Sections 3–6 are inequalities between rationals or natural numbers. There
`blowupH_core`, `conicPriceFast`, `fixedJetLevel`, `factorUnitPrice`, `ordHeadMass` and the
tables in `win` are definitions. `allocation` takes the rich-head mass, the per-factor prices and
the decomposition of the remaining labels, and `core_sharpened_floors` takes its head-mass,
collision and image-size inequalities together with `other ≤ 110297`, as hypotheses on abstract
natural numbers. Identifying those inputs with the bad scalars of a received pair is the
written argument of `docs/research/proximity-gap/eighth-core-multiplicity-window.md`; it is not
formalized. The "residual" and "total" columns above are therefore certified allowances of that
written accounting, not safe error counts. No kernel-checked MCA bound changes: the second-prime
rate-`1/8` first failing error count is still only known to lie in `[671,088,640, 679,477,248]`,
and even in the written model the windows `W1–W3` leave the exceptional four-head profiles open.

## What is Lean-checked vs written

- **Lean-checked here**:
  1. Unconditional characteristic-free simultaneous 2D Hermite-Hasse jet separation and dual
     row-independence (`veronese_hermite_jet_separation`, `veronese_hermite_jet_linearIndependent`).
  2. Construction of all **40 core-conditioned variable-order mixed-Hasse surfaces** across
     `W0–W3 × {primary, companion} × {h = 0..4}` (`local_rows_convex`, `rank_room`, `surfaces`).
  3. Rational greedy-fill square-mass inequality (`greedy_square_mass`), convex endpoint bonus
     (`fill_bonus`), off-`T` multiplicity-excess blow-up height and `W`-monotonicity
     (`blowupH_core`, `blowupH_core_mono`).
  4. Shared-factor residual resultant maximization (`residual_charge_le`, `linear_residual_le`).
  5. Tame-characteristic guards (`characteristic_guards`), full dual-`(α, β)` conic + fixed-jet
     Veronese pricing across all `0 ≤ j ≤ v₁(0)` and `2 ≤ b ≤ c ≤ v₁` (`dual_prices`,
     `allocation`), and sharpened `671,088,640` floors (`core_sharpened_floors`).
- **Written geometric bridges** (documented in `docs/research/proximity-gap/core-multiplicity-mca.md`,
  `docs/research/proximity-gap/shared-factor-degrees.md`, `docs/research/proximity-gap/half-blowup-gauss-window.md`,
  and `docs/research/proximity-gap/eighth-core-multiplicity-window.md`): surface excess intersection
  on the blown-up scroll, additivity/nonnegativity of `Δ(G)`, plane-curve reflexivity, and
  fixed-jet Veronese tangent determinant extraction.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.EighthCoreMultiplicityWindow

open Finset Polynomial HalfSuccessorJetInterpolation SecondPrimeQuarticInterpolation

abbrev n : ℕ := 1073741824
abbrev k : ℕ := 134217728
abbrev d : ℕ := 134217727
abbrev budget : ℕ := 2147483648
abbrev p₂ : ℕ := n * (2 ^ 129 + 13) + 1

/-! ## Section 1: Unconditional 2D Hermite-Hasse jet interpolation -/

/-- Evaluation coordinate map `Fin 2 → F` for an affine plane point `pt : F × F`. -/
def planeCoord {F : Type*} (pt : F × F) : Fin 2 → F
  | ⟨0, _⟩ => pt.1
  | ⟨1, _⟩ => pt.2

/-- Affine translation algebra endomorphism `(X₀, X₁) ↦ (X₀ + pt.1, X₁ + pt.2)` on `F[X₀, X₁]`. -/
noncomputable def translate {F : Type*} [CommRing F] (pt : F × F) :
    MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F :=
  MvPolynomial.aeval fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (planeCoord pt i)

private theorem translate_X {F : Type*} [CommRing F] (pt : F × F) (i : Fin 2) :
    translate pt (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (planeCoord pt i) := by
  simp [translate]

private theorem translate_comp {F : Type*} [CommRing F] (p₁ p₂ : F × F)
    (P : MvPolynomial (Fin 2) F) :
    translate p₁ (translate p₂ P) = translate (p₁.1 + p₂.1, p₁.2 + p₂.2) P := by
  have h : (translate p₁).comp (translate p₂) = translate (p₁.1 + p₂.1, p₁.2 + p₂.2) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [translate, planeCoord, add_assoc]
  exact AlgHom.congr_fun h P

private theorem translate_neg_cancel {F : Type*} [CommRing F] (pt : F × F)
    (P : MvPolynomial (Fin 2) F) :
    translate pt (translate (-pt.1, -pt.2) P) = P := by
  rw [translate_comp]
  have h : translate (pt.1 + -pt.1, pt.2 + -pt.2) = AlgHom.id F (MvPolynomial (Fin 2) F) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [translate, planeCoord]
  exact AlgHom.congr_fun h P

private theorem totalDegree_X_sub_C {F : Type*} [Field F] (i : Fin 2) (a : F) :
    (MvPolynomial.X i - MvPolynomial.C a).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg, show -(MvPolynomial.C (σ := Fin 2) a) = MvPolynomial.C (-a) from
    (map_neg MvPolynomial.C a).symm]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))

private theorem totalDegree_translate_le {F : Type*} [Field F] (pt : F × F)
    (P : MvPolynomial (Fin 2) F) :
    (translate pt P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro e he
  have hle : e.sum (fun _ m => m) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ m => m) he
  have hmon : translate pt (MvPolynomial.monomial e (P.coeff e)) =
      MvPolynomial.C (P.coeff e) *
        (MvPolynomial.X 0 + MvPolynomial.C pt.1) ^ e 0 *
        (MvPolynomial.X 1 + MvPolynomial.C pt.2) ^ e 1 := by
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : translate pt (MvPolynomial.C (P.coeff e)) = MvPolynomial.C (P.coeff e) := by
      simp [translate]
    rw [hC, Finsupp.prod_of_support_subset e (Finset.subset_univ e.support) _ (by simp)]
    rw [Fin.prod_univ_two, map_mul, map_pow, map_pow, translate_X, translate_X]
    simp [planeCoord, mul_assoc]
  rw [hmon]
  have hdeg0 : (MvPolynomial.X (R := F) (0 : Fin 2) + MvPolynomial.C pt.1).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
  have hdeg1 : (MvPolynomial.X (R := F) (1 : Fin 2) + MvPolynomial.C pt.2).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
  have hp0 : ((MvPolynomial.X (R := F) (0 : Fin 2) + MvPolynomial.C pt.1) ^ e 0).totalDegree ≤ e 0 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e 0) hdeg0)
  have hp1 : ((MvPolynomial.X (R := F) (1 : Fin 2) + MvPolynomial.C pt.2) ^ e 1).totalDegree ≤ e 1 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e 1) hdeg1)
  have hsum_e : e.sum (fun _ m => m) = e 0 + e 1 := by
    rw [Finsupp.sum_of_support_subset e (Finset.subset_univ e.support) _ (by simp), Fin.sum_univ_two]
  have hC0 : (MvPolynomial.C (R := F) (σ := Fin 2) (P.coeff e)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have htot :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (le_of_eq hC0) hp0)) hp1)
  omega

/-- Bivariate monomial exponent `(a, b)` as a `Fin 2 →₀ ℕ`. -/
noncomputable def biExp (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

/-- Vanishing of all bivariate monomial coefficients of total degree `< q` at the origin. -/
def VanishesLT {F : Type*} [CommRing F] (q : ℕ) (P : MvPolynomial (Fin 2) F) : Prop :=
  ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 < q → P.coeff e = 0

private theorem vanishesLT_add {F : Type*} [CommRing F] {q : ℕ} {P Q : MvPolynomial (Fin 2) F}
    (hP : VanishesLT q P) (hQ : VanishesLT q Q) : VanishesLT q (P + Q) := by
  intro e he
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP e he, hQ e he, add_zero]

private theorem vanishesLT_mul {F : Type*} [CommRing F] {q₁ q₂ : ℕ} {P Q : MvPolynomial (Fin 2) F}
    (hP : VanishesLT q₁ P) (hQ : VanishesLT q₂ Q) : VanishesLT (q₁ + q₂) (P * Q) := by
  intro e he
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  have h0 : x.1 0 + x.2 0 = e 0 := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hx
    simpa using this
  have h1 : x.1 1 + x.2 1 = e 1 := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hx
    simpa using this
  by_cases hlt : x.1 0 + x.1 1 < q₁
  · rw [hP x.1 hlt, zero_mul]
  · rw [hQ x.2 (by omega), mul_zero]

private theorem vanishesLT_zero {F : Type*} [CommRing F] (P : MvPolynomial (Fin 2) F) :
    VanishesLT 0 P := fun _ he => by omega

private theorem vanishesLT_pow {F : Type*} [CommRing F] {q : ℕ} {P : MvPolynomial (Fin 2) F}
    (hP : VanishesLT 1 P) : VanishesLT q (P ^ q) := by
  induction q with
  | zero => exact vanishesLT_zero _
  | succ m ih =>
      rw [pow_succ]
      exact vanishesLT_mul ih hP

private theorem vanishesLT_mul_right {F : Type*} [CommRing F] {q : ℕ}
    {P : MvPolynomial (Fin 2) F} (hP : VanishesLT q P) (Q : MvPolynomial (Fin 2) F) :
    VanishesLT q (P * Q) := by
  simpa using vanishesLT_mul hP (vanishesLT_zero Q)

private theorem vanishesLT_mul_left {F : Type*} [CommRing F] {q : ℕ}
    (P : MvPolynomial (Fin 2) F) {Q : MvPolynomial (Fin 2) F} (hQ : VanishesLT q Q) :
    VanishesLT q (P * Q) := by
  simpa using vanishesLT_mul (vanishesLT_zero P) hQ

private theorem coeff_sub_eq {F : Type*} [CommRing F] (P Q : MvPolynomial (Fin 2) F)
    (e : Fin 2 →₀ ℕ) : (P - Q).coeff e = P.coeff e - Q.coeff e := by
  apply eq_sub_of_add_eq
  have h := congrArg (fun f : (Fin 2 →₀ ℕ) →₀ F => f e) (AddMonoidAlgebra.coeff_add (P - Q) Q)
  rw [sub_add_cancel, Finsupp.add_apply] at h
  exact h.symm

private theorem coeff_zero_eq_eval_zero {F : Type*} [CommRing F] (P : MvPolynomial (Fin 2) F) :
    P.coeff 0 = MvPolynomial.eval (fun _ => (0 : F)) P := by
  change MvPolynomial.constantCoeff P = MvPolynomial.eval 0 P
  exact (congrArg (fun f : MvPolynomial (Fin 2) F →+* F => f P) MvPolynomial.eval_zero).symm

private theorem eval_zero_translate {F : Type*} [CommRing F] (pt : F × F)
    (P : MvPolynomial (Fin 2) F) :
    MvPolynomial.eval (fun _ => (0 : F)) (translate pt P) =
      MvPolynomial.eval (planeCoord pt) P := by
  have h : (MvPolynomial.aeval (fun _ : Fin 2 => (0 : F))).comp (translate pt) =
      MvPolynomial.aeval (planeCoord pt) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translate]
  exact AlgHom.congr_fun h P

/-- Truncation of a bivariate polynomial keeping only monomials of total degree `< q`. -/
noncomputable def truncLT {F : Type*} [CommRing F] (q : ℕ) (P : MvPolynomial (Fin 2) F) :
    MvPolynomial (Fin 2) F := by
  classical
  exact ∑ e ∈ P.support.filter (fun e => e 0 + e 1 < q),
    MvPolynomial.monomial e (P.coeff e)

private theorem coeff_truncLT {F : Type*} [CommRing F] (q : ℕ) (P : MvPolynomial (Fin 2) F)
    (e : Fin 2 →₀ ℕ) :
    (truncLT q P).coeff e = if e 0 + e 1 < q then P.coeff e else 0 := by
  classical
  unfold truncLT
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hlt : e 0 + e 1 < q
  · simp only [hlt, ↓reduceIte]
    by_cases hmem : e ∈ P.support
    · simp [hmem, hlt]
    · simp only [Finset.mem_filter, hmem, false_and, ↓reduceIte]
      exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  · simp [hlt]

private theorem vanishesLT_sub_truncLT {F : Type*} [CommRing F] (q : ℕ)
    (P : MvPolynomial (Fin 2) F) : VanishesLT q (P - truncLT q P) := by
  intro e he
  rw [coeff_sub_eq, coeff_truncLT]
  simp [he]

private theorem totalDegree_truncLT_le {F : Type*} [CommRing F] {q : ℕ} (hq : 1 ≤ q)
    (P : MvPolynomial (Fin 2) F) : (truncLT q P).totalDegree ≤ q - 1 := by
  classical
  unfold truncLT
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro e he
  have hlt : e 0 + e 1 < q := (Finset.mem_filter.mp he).2
  have hsum : e.sum (fun _ m => m) = e 0 + e 1 := by
    rw [Finsupp.sum_of_support_subset e (Finset.subset_univ e.support) _ (by simp), Fin.sum_univ_two]
  have hmon : (MvPolynomial.monomial e (P.coeff e)).totalDegree ≤ e.sum (fun _ m => m) :=
    MvPolynomial.totalDegree_monomial_le e (P.coeff e)
  omega

/-- The `(a, b)`-th bivariate Hasse derivative functional at `pt ∈ F²`, realized without division
by factorials as the `(a, b)` coefficient of the translated polynomial `P(X₀ + pt.1, X₁ + pt.2)`. -/
noncomputable def hasseEval {F : Type*} [CommRing F] (pt : F × F) (a b : ℕ) :
    MvPolynomial (Fin 2) F →ₗ[F] F where
  toFun P := (translate pt P).coeff (biExp a b)
  map_add' P Q := by rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' r P := by rw [map_smul, MvPolynomial.coeff_smul, RingHom.id_apply, smul_eq_mul]

/-- **Unconditional simultaneous 2D Hermite-Hasse jet separation**: over *any* field `F`
(arbitrary characteristic, with *no* collinearity or general-position hypothesis), for any `p`
pairwise distinct points `pt : Fin p → F × F`, any jet order `q ≥ 1` with `p * q ≤ s + 1`, and
any target jet `(i, a, b)` with `a + b < q`, there exists a bivariate polynomial `Q` of total
degree `≤ s` whose order-`< q` Hasse jet equals `δ_{(j, u, v), (i, a, b)}` across all `p` points. -/
theorem veronese_hermite_jet_separation {F : Type*} [Field F] {p q s : ℕ}
    (hq : 1 ≤ q) (hpqs : p * q ≤ s + 1) (pt : Fin p → F × F) (hinj : Function.Injective pt)
    (i : Fin p) {a b : ℕ} (hab : a + b < q) :
    ∃ Q : MvPolynomial (Fin 2) F,
      Q.totalDegree ≤ s ∧
      ∀ (j : Fin p) (u v : ℕ), u + v < q →
        hasseEval (pt j) u v Q = if j = i ∧ u = a ∧ v = b then 1 else 0 := by
  classical
  let fac : Fin p → MvPolynomial (Fin 2) F := fun j =>
    if (pt i).1 ≠ (pt j).1 then
      MvPolynomial.C (((pt i).1 - (pt j).1)⁻¹) * (MvPolynomial.X 0 - MvPolynomial.C (pt j).1)
    else
      MvPolynomial.C (((pt i).2 - (pt j).2)⁻¹) * (MvPolynomial.X 1 - MvPolynomial.C (pt j).2)
  let G : MvPolynomial (Fin 2) F := ∏ j ∈ univ.erase i, (fac j) ^ q
  let Gᵢ : MvPolynomial (Fin 2) F := translate (pt i) G
  let N : MvPolynomial (Fin 2) F := 1 - Gᵢ
  let H : MvPolynomial (Fin 2) F := ∑ m ∈ range q, N ^ m
  let m₀ : MvPolynomial (Fin 2) F := MvPolynomial.monomial (biExp a b) 1
  let R : MvPolynomial (Fin 2) F := truncLT q (H * m₀)
  let Q : MvPolynomial (Fin 2) F := G * translate (-(pt i).1, -(pt i).2) R
  have hdeg_fac : ∀ j ∈ univ.erase i, ((fac j) ^ q).totalDegree ≤ q := by
    intro j _
    have h1 : (fac j).totalDegree ≤ 1 := by
      dsimp only [fac]
      split_ifs
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using totalDegree_X_sub_C 0 (pt j).1)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using totalDegree_X_sub_C 1 (pt j).2)
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left q h1)
  have hdegG : G.totalDegree ≤ (p - 1) * q := by
    have hprod := MvPolynomial.totalDegree_finsetProd (univ.erase i) (fun j => (fac j) ^ q)
    have hsum : ∑ j ∈ univ.erase i, ((fac j) ^ q).totalDegree ≤ (univ.erase i).card * q := by
      calc ∑ j ∈ univ.erase i, ((fac j) ^ q).totalDegree
          ≤ ∑ _j ∈ univ.erase i, q := Finset.sum_le_sum hdeg_fac
        _ = (univ.erase i).card * q := by rw [Finset.sum_const, smul_eq_mul]
    have hcard : (univ.erase i).card = p - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    rw [hcard] at hsum
    exact hprod.trans hsum
  have hdegQ : Q.totalDegree ≤ s := by
    have hR : (translate (-(pt i).1, -(pt i).2) R).totalDegree ≤ q - 1 :=
      (totalDegree_translate_le _ R).trans (totalDegree_truncLT_le hq _)
    have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
    have hmul : (p - 1) * q + (q - 1) = p * q - 1 := by
      have : p * q = (p - 1) * q + q := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, add_mul, one_mul]
      omega
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have heval_i : MvPolynomial.eval (planeCoord (pt i)) G = 1 := by
    dsimp only [G]
    rw [map_prod]
    apply Finset.prod_eq_one
    intro j hj
    have hji : j ≠ i := (mem_erase.mp hj).1
    rw [map_pow]
    suffices h1 : MvPolynomial.eval (planeCoord (pt i)) (fac j) = 1 by rw [h1, one_pow]
    dsimp only [fac]
    split_ifs with h1
    · simp [planeCoord, inv_mul_cancel₀ (sub_ne_zero.mpr h1)]
    · have h2 : (pt i).2 ≠ (pt j).2 := by
        intro heq
        apply hji
        exact hinj (Prod.ext (by push Not at h1; exact h1.symm) heq.symm)
      simp [planeCoord, inv_mul_cancel₀ (sub_ne_zero.mpr h2)]
  have hN1 : VanishesLT 1 N := by
    intro e he
    have he0 : e = 0 := by
      ext idx
      fin_cases idx <;> simp <;> omega
    subst he0
    rw [coeff_sub_eq, AddMonoidAlgebra.coeff_one_zero, coeff_zero_eq_eval_zero,
      eval_zero_translate, heval_i, sub_self]
  have hGH : Gᵢ * H = 1 - N ^ q := by
    have hgeom : (1 - N) * (∑ m ∈ range q, N ^ m) = 1 - N ^ q := by
      have := geom_sum_mul_neg N q
      simpa [mul_comm] using this
    simpa [N, H] using hgeom
  refine ⟨Q, hdegQ, fun j u v huv => ?_⟩
  by_cases hji : j = i
  · subst hji
    have htrQ : translate (pt j) Q = m₀ - (N ^ q * m₀ + Gᵢ * (H * m₀ - R)) := by
      dsimp only [Q, Gᵢ]
      rw [map_mul, translate_neg_cancel]
      have h1 : Gᵢ * R = Gᵢ * (H * m₀) - Gᵢ * (H * m₀ - R) := by ring
      rw [h1, ← mul_assoc, hGH]
      ring
    have herr : VanishesLT q (N ^ q * m₀ + Gᵢ * (H * m₀ - R)) :=
      vanishesLT_add
        (vanishesLT_mul_right (vanishesLT_pow hN1) m₀)
        (vanishesLT_mul_left Gᵢ (vanishesLT_sub_truncLT q (H * m₀)))
    have hbi : biExp u v 0 + biExp u v 1 < q := by simp [biExp, huv]
    show (translate (pt j) Q).coeff (biExp u v) = _
    rw [htrQ, coeff_sub_eq, herr _ hbi, sub_zero]
    dsimp only [m₀]
    rw [MvPolynomial.coeff_monomial]
    have hiff : biExp a b = biExp u v ↔ u = a ∧ v = b := by
      constructor
      · intro h
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        simp only [biExp, Finsupp.add_apply, Finsupp.single_apply] at h0 h1
        exact ⟨by simpa using h0.symm, by simpa using h1.symm⟩
      · rintro ⟨rfl, rfl⟩; rfl
    by_cases hEq : u = a ∧ v = b
    · simp [hiff.mpr hEq, hEq]
    · have hne : biExp a b ≠ biExp u v := fun h => hEq (hiff.mp h)
      simp [hne, hEq]
  · simp only [hji, false_and, ite_false]
    have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
    have hfac_van : VanishesLT 1 (translate (pt j) (fac j)) := by
      intro e he
      have he0 : e = 0 := by
        ext idx
        fin_cases idx <;> simp <;> omega
      subst he0
      rw [coeff_zero_eq_eval_zero, eval_zero_translate]
      dsimp only [fac]
      split_ifs <;> simp [planeCoord]
    have hG_van : VanishesLT q (translate (pt j) G) := by
      dsimp only [G]
      rw [← Finset.mul_prod_erase _ _ hj_mem, map_mul, map_pow]
      exact vanishesLT_mul_right (vanishesLT_pow hfac_van) _
    have hQ_van : VanishesLT q (translate (pt j) Q) := by
      dsimp only [Q]
      rw [map_mul]
      exact vanishesLT_mul_right hG_van _
    exact hQ_van (biExp u v) (by simp [biExp, huv])

/-- Degree-bounded bivariate polynomials `F[X₀, X₁]_{≤ s}` as an `F`-submodule. -/
def polyDegLe (F : Type*) [Field F] (s : ℕ) : Submodule F (MvPolynomial (Fin 2) F) where
  carrier := { P | P.totalDegree ≤ s }
  add_mem' {P Q} hP hQ := (MvPolynomial.totalDegree_add P Q).trans (max_le hP hQ)
  zero_mem' := by simp
  smul_mem' c P hP := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hP)

/-- Index type for the `P = p * q * (q + 1) / 2` fixed Hermite-Hasse jet rows on `p` heads. -/
abbrev JetIndex (p q : ℕ) := Fin p × { uv : Fin q × Fin q // uv.1.val + uv.2.val < q }

/-- **Unconditional linear independence of `P = p * C(q + 1, 2)` fixed Hermite-Hasse jet rows**:
over *any* field `F` (arbitrary characteristic, no general-position assumption), if `q ≥ 1` and
`p * q ≤ s + 1`, then the `p * q * (q + 1) / 2` Hasse evaluation functionals of order `< q` at
`p` distinct points in `F²` are linearly independent on `F[X₀, X₁]_{≤ s}`. -/
theorem veronese_hermite_jet_linearIndependent {F : Type*} [Field F] {p q s : ℕ}
    (hq : 1 ≤ q) (hpqs : p * q ≤ s + 1) (pt : Fin p → F × F) (hinj : Function.Injective pt) :
    LinearIndependent F
      (fun idx : JetIndex p q =>
        (hasseEval (pt idx.1) idx.2.1.1.val idx.2.1.2.val).domRestrict (polyDegLe F s)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg idx
  obtain ⟨Q, hdegQ, hsep⟩ :=
    veronese_hermite_jet_separation hq hpqs pt hinj idx.1 idx.2.2
  have h0 := congrArg (fun φ : (polyDegLe F s) →ₗ[F] F => φ ⟨Q, hdegQ⟩) hg
  simp only [LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    LinearMap.zero_apply, LinearMap.domRestrict_apply, smul_eq_mul] at h0
  have hterm : ∀ k : JetIndex p q,
      g k * hasseEval (pt k.1) k.2.1.1.val k.2.1.2.val Q = if k = idx then g idx else 0 := by
    intro k
    rw [hsep k.1 k.2.1.1.val k.2.1.2.val k.2.2]
    by_cases hki : k = idx
    · subst hki; simp
    · have hne : ¬ (k.1 = idx.1 ∧ k.2.1.1.val = idx.2.1.1.val ∧ k.2.1.2.val = idx.2.1.2.val) := by
        intro h
        apply hki
        cases k with | mk k1 k2 =>
        cases idx with | mk i1 i2 =>
        cases k2 with | mk kp hk =>
        cases i2 with | mk ip hi =>
        cases kp with | mk ka kb =>
        cases ip with | mk ia ib =>
        dsimp only at h
        obtain ⟨rfl, ha, hb⟩ := h
        have ha' : ka = ia := Fin.ext ha
        have hb' : kb = ib := Fin.ext hb
        subst ha'; subst hb'; rfl
      simp [hki, hne]
  simp_rw [hterm] at h0
  simpa using h0

/-! ## Section 2: Core-conditioned variable-order mixed-Hasse surfaces (`h = 0..4`) -/

/-- Exact mixed-Hasse jet row count `∑_{j=0}^{r-1} (r - j) * (s + 1 - j)`. -/
def rowCount (s r : ℕ) : ℕ :=
  (Finset.range r).sum fun j => (r - j) * (s + 1 - j)

/-- Exact weighted monomial count `∑_{a=0}^v (s + 1 - a) * (w - a * d₀)`. -/
def columnCount (s v d₀ w : ℕ) : ℕ :=
  (Finset.range (v + 1)).sum fun a => (s + 1 - a) * (w - a * d₀)

private theorem card_rows (s r : ℕ) :
    Fintype.card (JetRows s r) = rowCount s r := by
  simp only [JetRows, rowCount, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => (r - j) * (s + 1 - j)) r]

private theorem card_columns (s v d₀ w : ℕ) :
    Fintype.card (Monomials s v d₀ w) = columnCount s v d₀ w := by
  simp only [Monomials, columnCount, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun a => (s + 1 - a) * (w - a * d₀)) (v + 1)]

/-- One core-conditioned mixed-Hasse surface shape. -/
structure SurfaceShape where
  order : ℕ
  drop : ℕ
  plane : ℕ

/-- Complete specification of one eighth-rate core-conditioned production window (`h = 0..4`). -/
structure Window where
  errors : ℕ
  cutoff : ℕ
  linMult : ℕ
  r₁ : ℕ
  u₁ : ℕ
  s₁s : Fin 5 → ℕ
  r₂ : ℕ
  u₂ : ℕ
  s₂s : Fin 5 → ℕ
  hasPredecessorCap : Bool
  has1116 : Bool
  has41Cap : Bool
  res4Bound : ℕ
  ordBound : ℕ
  alphas4 : List ℕ
  betas4 : List ℕ
  alphasOther : List ℕ
  betasOther : List ℕ

/-- The four eighth-rate core-conditioned production windows `W0–W3`:
- `W0`: `e = 671,088,639` (`5k - 1`), `res4 = 110,297`, max total `2,125,224,324` (`+22,259,324` slack).
- `W1`: `e = 671,088,640` (`5k`), `res4 = 110,297` (`186.8×` drop from `20,607,410`), max non-exceptional `2,125,224,327`.
- `W2`: `e = 678,017,000` (`(1,1,1,6)` climb, `+6,928,360` past `5k`, `82.6%` of open bracket), `res4 = 429,567`, max `2,147,483,404`.
- `W3`: `e = 679,477,247` (`Ceiling - 1`), `res4 = 673,895`, max non-exceptional `2,136,173,818`. -/
def win : Fin 4 → Window
  | ⟨0, _⟩ => {
      errors := 671088639, cutoff := 1000, linMult := 17,
      r₁ := 6, u₁ := 1, s₁s := ![229, 195, 166, 142, 123],
      r₂ := 11, u₂ := 2, s₂s := ![127, 113, 100, 90, 82],
      hasPredecessorCap := true, has1116 := false, has41Cap := true,
      res4Bound := 110297, ordBound := 2125224324,
      alphas4 := [170, 297, 447, 614, 740, 862, 944, 972, 1064, 1085, 1171, 1194, 1171],
      betas4 := [528, 401, 431, 429, 497, 492, 630, 929, 845, 1111, 868, 770, 943],
      alphasOther := [2032, 1792, 1457, 1373, 0, 981, 958, 785, 722, 604, 406, 372, 237, 202, 133, 123, 0, 0, 0],
      betasOther := [2286, 1941, 2300, 1212, 0, 1296, 420, 790, 429, 539, 1501, 1168, 1850, 1431, 1584, 639, 2975, 0, 0]
    }
  | ⟨1, _⟩ => {
      errors := 671088640, cutoff := 1000, linMult := 17,
      r₁ := 6, u₁ := 1, s₁s := ![229, 195, 166, 142, 123],
      r₂ := 11, u₂ := 2, s₂s := ![127, 113, 100, 90, 82],
      hasPredecessorCap := false, has1116 := true, has41Cap := true,
      res4Bound := 110297, ordBound := 2125224327,
      alphas4 := [170, 297, 447, 614, 740, 862, 944, 972, 1064, 1085, 1171, 1194, 1171],
      betas4 := [528, 401, 431, 429, 497, 492, 630, 929, 845, 1111, 868, 770, 943],
      alphasOther := [2032, 1792, 1457, 1373, 0, 981, 958, 785, 722, 604, 406, 290, 237, 202, 133, 123, 0, 0, 0],
      betasOther := [2286, 1941, 2300, 1212, 0, 1296, 420, 790, 429, 539, 1501, 1918, 1850, 1431, 1584, 639, 2975, 0, 0]
    }
  | ⟨2, _⟩ => {
      errors := 678017000, cutoff := 4000, linMult := 18,
      r₁ := 8, u₁ := 1, s₁s := ![724, 639, 564, 499, 444],
      r₂ := 15, u₂ := 2, s₂s := ![247, 226, 207, 191, 178],
      hasPredecessorCap := false, has1116 := true, has41Cap := false,
      res4Bound := 429567, ordBound := 2147483404,
      alphas4 := [214, 313, 472, 655, 862, 1078, 1265, 1405, 1601, 1717, 1781, 1948, 2016, 2129, 2229, 2253, 2292, 1948],
      betas4 := [709, 610, 483, 563, 644, 708, 735, 915, 756, 882, 1632, 937, 1437, 1187, 809, 932, 861, 4272],
      alphasOther := [3076, 3139, 2783, 2096, 0, 1845, 1760, 1669, 1601, 1404, 1200, 923, 993, 673, 639, 476, 446, 315, 321, 249, 182, 0, 0, 0],
      betasOther := [7904, 3164, 3036, 6112, 0, 3363, 2288, 1422, 290, 692, 1376, 3306, 340, 3549, 2240, 3507, 2158, 3685, 984, 544, 481, 14490, 0, 0]
    }
  | ⟨3, _⟩ => {
      errors := 679477247, cutoff := 5000, linMult := 18,
      r₁ := 9, u₁ := 1, s₁s := ![753, 673, 602, 539, 484],
      r₂ := 17, u₂ := 2, s₂s := ![297, 273, 253, 234, 219],
      hasPredecessorCap := false, has1116 := false, has41Cap := false,
      res4Bound := 673895, ordBound := 2136173818,
      alphas4 := [260, 317, 475, 663, 873, 1107, 1331, 1504, 1744, 1892, 2120, 2180, 2368, 2445, 2585, 2726, 2821, 2879, 2901, 2963, 2585],
      betas4 := [731, 674, 525, 580, 658, 744, 909, 1339, 945, 1100, 900, 1736, 1074, 1898, 1616, 1211, 974, 969, 1216, 887, 4838],
      alphasOther := [4236, 3583, 3295, 2985, 0, 2638, 2494, 2331, 1864, 1897, 1625, 1517, 1171, 1204, 955, 962, 815, 633, 484, 446, 319, 320, 225, 222, 0, 0, 0],
      betasOther := [5049, 7371, 5935, 4680, 0, 1744, 1085, 614, 3667, 1070, 2343, 1583, 4416, 1680, 3553, 1040, 1449, 2907, 4100, 2652, 4297, 1132, 1709, 468, 21890, 0, 0]
    }

/-- Unconditioned (`h = 0`) primary ordinate cap `v₁(0)` for each window `W0–W3`. -/
def maxHeads : Fin 4 → ℕ
  | ⟨0, _⟩ => 18
  | ⟨1, _⟩ => 18
  | ⟨2, _⟩ => 23
  | ⟨3, _⟩ => 26

/-- Agreement threshold `t = n - e`. -/
def agree (w : Window) : ℕ := n - w.errors

/-- Rich-head core shortfall `ℓ = ⌊e / K⌋ + 1` (since `(K + 1 - 1) * (t - c) ≤ e`). -/
def shortfall (w : Window) : ℕ := w.errors / w.cutoff + 1

/-- Lower bound `C = t - ℓ` on the core size of every rich head. -/
def coreFloor (w : Window) : ℕ := agree w - shortfall w

/-- Surface shape for window `w`, primary (`false`) or companion (`true`), and `h ∈ {0..4}`. -/
def shape (w : Window) (comp : Bool) (h : Fin 5) : SurfaceShape :=
  if comp then
    ⟨w.r₂, if h.val = 0 then 0 else w.u₂, w.s₂s h⟩
  else
    ⟨w.r₁, if h.val = 0 then 0 else w.u₁, w.s₁s h⟩

/-- Monomial weight cutoff `w = r * t - h * u * d`. -/
def weight (w : Window) (comp : Bool) (h : Fin 5) : ℕ :=
  let sh := shape w comp h
  sh.order * agree w - h.val * sh.drop * d

/-- Ordinate degree cap `v = ⌊(w - 1) / d⌋`. -/
def ordinate (w : Window) (comp : Bool) (h : Fin 5) : ℕ :=
  (weight w comp h - 1) / d

private theorem maxHeads_eq :
    ∀ i : Fin 4, ordinate (win i) false ⟨0, by decide⟩ = maxHeads i := by
  decide

private def saving (sh : SurfaceShape) : ℕ :=
  rowCount sh.plane sh.order - rowCount sh.plane (sh.order - sh.drop)

private def pairCost (sh : SurfaceShape) : ℕ :=
  sh.drop ^ 2 * (sh.plane + 1)

set_option maxRecDepth 8192 in
/-- Second-difference convexity of mixed-Hasse row counts under local order drops `r - u * m`. -/
private theorem local_rows_convex :
    ∀ (i : Fin 4) (comp : Bool) (h : Fin 5) (m : Fin (h.val + 1)),
      let sh := shape (win i) comp h
      rowCount sh.plane (sh.order - sh.drop * m.val) + m.val * saving sh ≤
        rowCount sh.plane sh.order + m.val.choose 2 * pairCost sh := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Strict positive column surplus and head-stripping cutoffs for all **40 core-conditioned
surfaces** across `W0–W3 × {primary, companion} × {h = 0..4}`. -/
theorem rank_room :
    ∀ (i : Fin 4) (comp : Bool) (h : Fin 5),
      let w := win i
      let sh := shape w comp h
      sh.drop * h.val ≤ sh.order ∧
      sh.order ≤ sh.plane + 1 ∧
      0 < weight w comp h ∧
      sh.plane + h.val ≤ w.cutoff ∧
      n * rowCount sh.plane sh.order + h.val.choose 2 * d * pairCost sh <
        columnCount sh.plane (ordinate w comp h) d (weight w comp h) +
          h.val * coreFloor w * saving sh := by
  decide +kernel

/-- All **40 core-conditioned variable-order mixed-Hasse surfaces** exist on every injective
length-`2^30` domain over any field, for every owner function `own` satisfying the hypotheses
`coverage` and `pairs`. They satisfy the prescribed site-dependent jets of order
`r - u * own(x)`, and vanish on every section of degree `≤ d` that agrees with the received line
on a set `S` of at least `t` sites with `∑ x ∈ S, own x ≤ h * d` (the written argument reads
this as a witnessing section outside the `h` chosen rich heads). -/
theorem surfaces {I F : Type} [Fintype I] [Field F] (dom : I ↪ F) (u v : I → F)
    (hn : Fintype.card I = n) (i : Fin 4) (comp : Bool) (h : Fin 5) (own : I → Fin (h.val + 1))
    (coverage : h.val * coreFloor (win i) ≤ ∑ x, (own x).val)
    (pairs : (∑ x, (own x).val.choose 2) ≤ h.val.choose 2 * d) :
    let w := win i
    let sh := shape w comp h
    ∃ c : Monomials sh.plane (ordinate w comp h) d (weight w comp h) → F, c ≠ 0 ∧
      (∀ x a b, a + b < sh.order - sh.drop * (own x).val →
        ∑ m, C (c m) * jetTerm m a b (dom x) (u x) (v x) = 0) ∧
      ∀ g : F, ∀ q : F[X], q.natDegree ≤ d → ∀ S : Finset I, agree w ≤ S.card →
        (∑ x ∈ S, (own x).val) ≤ h.val * d →
        (∀ x ∈ S, q.eval (dom x) = u x + g * v x) → specialize c g q = 0 := by
  classical
  dsimp only
  let w := win i
  let sh := shape w comp h
  obtain ⟨hdrop, hs, hw, _, hstrict⟩ := rank_room i comp h
  let localOrder (x : I) : ℕ := sh.order - sh.drop * (own x).val
  have room : Fintype.card ((x : I) × JetRows sh.plane (localOrder x)) <
      Fintype.card (Monomials sh.plane (ordinate w comp h) d (weight w comp h)) := by
    rw [Fintype.card_sigma, card_columns]
    simp_rw [card_rows]
    have total := sum_le_sum (s := univ) (fun x _ => local_rows_convex i comp h (own x))
    simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, smul_eq_mul, hn] at total
    have left := Nat.mul_le_mul_right (saving sh) coverage
    have right := Nat.mul_le_mul_right (pairCost sh) pairs
    change (∑ x, rowCount sh.plane (sh.order - sh.drop * (own x).val)) < _
    dsimp only [w, sh] at left right hstrict ⊢
    omega
  obtain ⟨c, nz, jet, capture⟩ := exists_order_surface dom u v localOrder hw
    (fun x => (Nat.sub_le _ _).trans hs) room
  refine ⟨c, nz, jet, ?_⟩
  intro g q hq S hc hov hag
  apply capture g q hq S _ hag
  have hn' (x : I) : sh.drop * (own x).val ≤ sh.order :=
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (own x).isLt)).trans hdrop
  have add := sum_congr (s₁ := S) rfl (fun x _ => Nat.sub_add_cancel (hn' x))
  rw [sum_add_distrib, ← mul_sum] at add
  simp only [sum_const, smul_eq_mul] at add
  have low := Nat.mul_le_mul_left sh.order hc
  have high := Nat.mul_le_mul_left sh.drop hov
  rw [Nat.mul_comm S.card sh.order] at add
  change sh.order * agree w - h.val * sh.drop * d ≤
    ∑ x ∈ S, (sh.order - sh.drop * (own x).val)
  rw [show h.val * sh.drop * d = sh.drop * (h.val * d) by ring]
  dsimp only [w, sh] at add low high ⊢
  omega

/-! ## Section 3: Received-line multiplicity excess, greedy fill, and blown-up height -/

/-- A largest-capacity-first fill has at most one partially filled slot and preserves the order of
capacities; its square mass therefore loses at most `b² / 4` relative to the Chebyshev product. -/
theorem greedy_square_mass {I : Type*} [DecidableEq I] (s : Finset I)
    (cap fill : I → ℚ) (p : I) (hp : p ∈ s) (b : ℚ)
    (ordered : MonovaryOn fill cap s)
    (full : ∀ i ∈ s, i ≠ p → fill i = 0 ∨ fill i = cap i)
    (nonneg : 0 ≤ fill p) (bounded : cap p ≤ b) :
    (∑ i ∈ s, fill i) * (∑ i ∈ s, cap i) ≤
      (s.card : ℚ) * ((∑ i ∈ s, fill i ^ 2) + b ^ 2 / 4) := by
  have loss (i) (hi : i ∈ s) :
      fill i * cap i ≤ fill i ^ 2 + if i = p then b ^ 2 / 4 else 0 := by
    by_cases hip : i = p
    · subst i
      simp only [ite_true]
      have hcap := mul_le_mul_of_nonneg_left bounded nonneg
      nlinarith [sq_nonneg (2 * fill p - b)]
    · rcases full i hi hip with h | h <;> simp [hip, h, pow_two]
  have total := sum_le_sum loss
  simp only [sum_add_distrib, sum_ite_eq', hp, ite_true] at total
  exact ordered.sum_mul_sum_le_card_mul_sum.trans
    (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _))

/-- Convex combination lower bound interpolating the two endpoint prices `a` and `c`. -/
theorem fill_bonus (a c x : ℚ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    min a c ≤ a * x + c * (1 - x) := by
  have left := mul_le_mul_of_nonneg_right (min_le_left a c) hx
  have right := mul_le_mul_of_nonneg_right (min_le_right a c) (sub_nonneg.mpr hy)
  linarith

/-- Base nef-safe blown-up pole-degree budget per unit of actual companion degree. -/
def blowupH (b W t₀ d₀ : ℕ) : ℕ :=
  (6 * b + 2) * W - 3 * b ^ 2 * d₀ - 3 * (W - t₀) ^ 2 / t₀ - 2 * (W - t₀)

/-- `W`-independent off-`T` received-line multiplicity excess bonus from greedy largest-capacity
filling across the `e₀` sites outside `T`, whenever `b * d₀ ≥ t₀` and `E = b(n - d₀) - D* - n ≥ 0`. -/
def coreBonus (b t₀ e₀ d₀ Dstar : ℕ) : ℕ :=
  if Dstar + n ≤ b * (n - d₀) ∧ t₀ ≤ b * d₀ then
    let E := b * (n - d₀) - Dstar - n
    let gain := min (2 * (b * d₀ - t₀)) (t₀ * E / e₀)
    2 * t₀ + 3 * (gain - (b ^ 2 + 3) / 4)
  else 0

/-- Improved blown-up pole-height bound subtracting the `W`-independent greedy off-`T` bonus. -/
def blowupH_core (b W t₀ e₀ d₀ Dstar : ℕ) : ℕ :=
  blowupH b W t₀ d₀ - coreBonus b t₀ e₀ d₀ Dstar

/-- `blowupH` is monotone nondecreasing in `W` throughout `[b * d₀, b * t₀ - 1]`. -/
theorem blowupH_mono {b W wMax t₀ d₀ : ℕ} (ht : 0 < t₀) (hbd : b * d₀ ≤ W)
    (hhi : W ≤ min wMax (b * t₀ - 1)) :
    blowupH b W t₀ d₀ ≤ blowupH b (min wMax (b * t₀ - 1)) t₀ d₀ := by
  have step : ∀ w, b * d₀ ≤ w → w + 1 ≤ b * t₀ - 1 →
      blowupH b w t₀ d₀ ≤ blowupH b (w + 1) t₀ d₀ := by
    intro w hwd hw1
    unfold blowupH
    have h1 : 3 * b ^ 2 * d₀ ≤ 3 * b * w := by nlinarith
    by_cases hwt : w < t₀
    · have hs0 : w - t₀ = 0 := by omega
      have hs1 : w + 1 - t₀ = 0 := by omega
      rw [hs0, hs1]
      simp only [Nat.zero_pow (by decide : 0 < 2), mul_zero, Nat.zero_div, Nat.sub_zero]
      exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.le_succ w)) _
    · push Not at hwt
      have hs1 : w + 1 - t₀ = (w - t₀) + 1 := by omega
      have hdiff : 3 * ((w - t₀) + 1) ^ 2 ≤ 3 * (w - t₀) ^ 2 + (6 * b - 1) * t₀ := by
        have hbt : 1 ≤ b := by
          rcases Nat.eq_zero_or_pos b with rfl | hbpos
          · omega
          · exact hbpos
        have hle : w - t₀ + 1 ≤ b * t₀ - t₀ := by omega
        have h6 : 6 * (w - t₀) + 3 ≤ (6 * b - 1) * t₀ := by
          have hmul : 6 * (w - t₀ + 1) ≤ 6 * (b * t₀ - t₀) := Nat.mul_le_mul_left 6 hle
          have : (6 * b - 1) * t₀ = 6 * (b * t₀) - t₀ := by
            rw [Nat.sub_mul, one_mul, Nat.mul_assoc]
          omega
        nlinarith
      have hdiv_step : 3 * ((w - t₀) + 1) ^ 2 / t₀ ≤ 3 * (w - t₀) ^ 2 / t₀ + 6 * b := by
        have hA : 3 * (w - t₀) ^ 2 < (3 * (w - t₀) ^ 2 / t₀ + 1) * t₀ := by
          have := Nat.div_add_mod (3 * (w - t₀) ^ 2) t₀
          have := Nat.mod_lt (3 * (w - t₀) ^ 2) ht
          nlinarith
        have hB : 3 * ((w - t₀) + 1) ^ 2 < (3 * (w - t₀) ^ 2 / t₀ + 6 * b + 1) * t₀ := by
          have : (6 * b - 1) * t₀ ≤ 6 * b * t₀ := Nat.mul_le_mul_right t₀ (Nat.sub_le _ _)
          nlinarith
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ht).mpr hB)
      have hsub_w : 3 * b ^ 2 * d₀ + 3 * (w - t₀) ^ 2 / t₀ + 2 * (w - t₀) ≤ (6 * b + 2) * w := by
        have h2 : 3 * (w - t₀) ^ 2 / t₀ ≤ 3 * b * w := by
          have : 3 * (w - t₀) ^ 2 ≤ 3 * b * w * t₀ := by
            have : w - t₀ ≤ w := Nat.sub_le w t₀
            have : w ≤ b * t₀ := by omega
            nlinarith
          exact Nat.div_le_of_le_mul (by linarith)
        have hlin : (6 * b + 2) * w = 3 * b * w + 3 * b * w + 2 * w := by ring
        omega
      have hmul_step : (6 * b + 2) * (w + 1) = (6 * b + 2) * w + 6 * b + 2 := by ring
      rw [hs1]
      omega
  have go : ∀ m, W ≤ m → m ≤ b * t₀ - 1 → blowupH b W t₀ d₀ ≤ blowupH b m t₀ d₀ := by
    intro m hWm
    refine Nat.le_induction (fun _ => le_rfl) (fun m' hm ih hm1 => ?_) m hWm
    exact (ih (by omega)).trans (step m' (hbd.trans hm) hm1)
  exact go (min wMax (b * t₀ - 1)) hhi (Nat.min_le_right _ _)

/-- Because the greedy off-`T` bonus is independent of the actual weight `W`, `blowupH_core` remains
monotone nondecreasing in `W` throughout `[b * d₀, min wMax (b * t₀ - 1)]`. -/
theorem blowupH_core_mono {b W wMax t₀ e₀ d₀ Dstar : ℕ} (ht : 0 < t₀) (hbd : b * d₀ ≤ W)
    (hhi : W ≤ min wMax (b * t₀ - 1)) :
    blowupH_core b W t₀ e₀ d₀ Dstar ≤ blowupH_core b (min wMax (b * t₀ - 1)) t₀ e₀ d₀ Dstar :=
  Nat.sub_le_sub_right (blowupH_mono ht hbd hhi) _

/-! ## Section 4: Shared-factor residual resultant maximization -/

/-- With noncommon plane degree at most `offset + z` and residual companion ordinate degree at
most `min D z`, the residual resultant surplus over `α * z` peaks at `z = 0` or `z = D` whenever
the slope condition `D + g ≤ α` holds. -/
theorem residual_charge_le (offset D g α z : ℤ) (hz : 0 ≤ z) (hprice : D + g ≤ α) :
    (offset + z) * min D z + (g - α) * z ≤ max 0 ((offset + D + g - α) * D) := by
  by_cases hzD : z ≤ D
  · rw [min_eq_right hzD]
    have hsq := mul_nonneg hz (sub_nonneg.mpr hzD)
    by_cases hlin : 0 ≤ offset + D + g - α
    · have htop := mul_nonneg (sub_nonneg.mpr hzD) hlin
      apply le_trans _ (le_max_right _ _)
      nlinarith only [hsq, htop]
    · have hlow := mul_nonpos_of_nonneg_of_nonpos hz (le_of_lt (lt_of_not_ge hlin))
      apply le_trans _ (le_max_left _ _)
      nlinarith only [hsq, hlow]
  · have hDz : D ≤ z := le_of_lt (lt_of_not_ge hzD)
    rw [min_eq_left hDz]
    have htail := mul_nonneg (sub_nonneg.mpr hDz) (sub_nonneg.mpr hprice)
    apply le_trans _ (le_max_right _ _)
    nlinarith only [htail]

/-- With a single residual ordinate slot (`u = 1`), a small affine head or a nonaffine linear
factor fits into `max s (ℓ * offset)` for every unused companion plane degree `z ≥ 0` whenever
`ℓ ≤ α`. -/
theorem linear_residual_le (s offset ℓ α z : ℤ) (hz : 0 ≤ z) (hℓ : 0 ≤ ℓ) (ha : ℓ ≤ α) :
    max s (ℓ * (offset + z)) - α * z ≤ max s (ℓ * offset) := by
  have hax := mul_nonneg (le_trans hℓ ha) hz
  have hdiff := mul_nonneg (sub_nonneg.mpr ha) hz
  apply sub_le_iff_le_add.mpr
  apply max_le
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right hax)
  · have := le_max_right s (ℓ * offset)
    nlinarith only [this, hdiff]

/-! ## Section 5: Fixed-jet Veronese dual pricing and full shared-factor allocation -/

private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Conditioning core count `h = min(j, 4)` as a `Fin 5`. -/
def condH (j : ℕ) : Fin 5 :=
  if h : j < 5 then ⟨j, h⟩ else ⟨4, by decide⟩

/-- Residual primary/companion plane & ordinate degree caps after stripping `j - h` rich heads. -/
def resS1 (w : Window) (j : ℕ) : ℕ := (shape w false (condH j)).plane - (j - (condH j).val)
def resV1 (w : Window) (j : ℕ) : ℕ := ordinate w false (condH j) - (j - (condH j).val)
def resS2 (w : Window) (j : ℕ) : ℕ := (shape w true (condH j)).plane - (j - (condH j).val)
def resV2 (w : Window) (j : ℕ) : ℕ := ordinate w true (condH j) - (j - (condH j).val)

/-- Primary multiplicity-defect upper bound `D*` after stripping `rem = j - h` rich heads. -/
def deficitCap (w : Window) (j : ℕ) : ℕ :=
  let h := condH j
  let sh := shape w false h
  let v₀ := ordinate w false h
  let rem := j - h.val
  let t := agree w
  v₀ * (n - d) + h.val * sh.drop * (t - 1 - d) - (sh.order * w.errors + 1 + rem * (w.errors + 1))

/-- Maximized core-excess blow-up height at `(w, j, b)`. -/
def maxBlowupHCore (w : Window) (j b : ℕ) : ℕ :=
  let h := condH j
  let rem := j - h.val
  let t := agree w
  let wMax := weight w false h - rem * d - 1
  blowupH_core b (min wMax (b * t - 1)) t w.errors d (deficitCap w j)

/-- Five-column conic-modulo-equation unit price at `m = b = 2` (`gap = 5t - n - 6d > 0`). -/
def conicPriceFast (t H R b : ℕ) : ℕ :=
  4 * b - 2 + 2 + ceilDiv (5 * (R + 2 * H)) (5 * t - n - 6 * d)

/-- Best fixed-jet Veronese unit price at degree `s_deg` and local order `a_ord`, optimizing over
all admissible `(p, q)` with `0 ≤ p ≤ min(j, s_deg + 1)`, `1 ≤ q ≤ a_ord + 1`, `p * q ≤ s_deg + 1`,
`P = p * C(q + 1, 2) < M`, and strictly positive determinant gap `D > 0`.
Returns `none` if no admissible `(p, q)` gives `D > 0`. -/
def fixedJetLevel (t ell C H R j b s_deg a_ord : ℕ) : Option ℕ :=
  let M := (s_deg + 2) * (s_deg + 1) / 2
  let C_a := (a_ord + 2) * (a_ord + 1) * a_ord / 6
  let E_s := s_deg * (s_deg + 1) * (s_deg + 2) / 3
  let baseLhs := a_ord * M * t
  let baseRhs := C_a * n + E_s * d
  let numBase := a_ord * R + s_deg * H
  let pMax := min j (s_deg + 1)
  (List.range (pMax + 1)).foldl (fun best p =>
    let qMax := if p = 0 then 1 else min (a_ord + 1) ((s_deg + 1) / p)
    (List.range qMax).foldl (fun acc idx =>
      let q := idx + 1
      let P := p * q * (q + 1) / 2
      if P < M then
        let V := p * q * (q - 1) * (q + 1) / 3
        let rhs := baseRhs + a_ord * P * ell + V * (C - d)
        if rhs < baseLhs then
          let D := baseLhs - rhs
          let pr := 4 * b - 2 + 2 * s_deg * b + ceilDiv ((M - P) * numBase) D
          match acc with
          | none => some pr
          | some cur => some (min cur pr)
        else acc
      else acc) best) none

/-- Merge an optional Veronese level price into a running upper bound. -/
private def optMin (cur : ℕ) : Option ℕ → ℕ
  | none => cur
  | some pr => min cur pr

/-- Named record of the 12 cumulative tier prices (5-column conic + 11 fixed-jet Veronese tiers). -/
structure TierPrices where
  pc : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ
  p7 : ℕ
  p8 : ℕ
  p9 : ℕ
  p10 : ℕ
  p12 : ℕ
  p14 : ℕ
  p15 : ℕ

/-- Eleven fixed-jet Veronese tier cutoffs `(s_deg, a_ord)` with `m > s_deg * (s_deg - 1)`. -/
def tierPricesFast (t ell C H R j b fallback : ℕ) : TierPrices :=
  let pc  := max fallback (conicPriceFast t H R b)
  let p2  := match fixedJetLevel t ell C H R j b 2 1 with | some v => v | none => 10^15
  let p3  := optMin p2  (fixedJetLevel t ell C H R j b 3 2)
  let p4  := optMin p3  (fixedJetLevel t ell C H R j b 4 2)
  let p5  := optMin p4  (fixedJetLevel t ell C H R j b 5 3)
  let p7  := optMin p5  (fixedJetLevel t ell C H R j b 7 4)
  let p8  := optMin p7  (fixedJetLevel t ell C H R j b 8 5)
  let p9  := optMin p8  (fixedJetLevel t ell C H R j b 9 5)
  let p10 := optMin p9  (fixedJetLevel t ell C H R j b 10 6)
  let p12 := optMin p10 (fixedJetLevel t ell C H R j b 12 7)
  let p14 := optMin p12 (fixedJetLevel t ell C H R j b 14 8)
  let p15 := optMin p14 (fixedJetLevel t ell C H R j b 15 9)
  ⟨pc, max fallback p2, max fallback p3, max fallback p4, max fallback p5, max fallback p7,
   max fallback p8, max fallback p9, max fallback p10, max fallback p12, max fallback p14,
   max fallback p15⟩

/-- Select the tier price applicable to companion degree `m` from precomputed `TierPrices`. -/
def selectTierPrice (tp : TierPrices) (m : ℕ) : ℕ :=
  if 210 < m then tp.p15
  else if 182 < m then tp.p14
  else if 132 < m then tp.p12
  else if 90 < m then tp.p10
  else if 72 < m then tp.p9
  else if 56 < m then tp.p8
  else if 42 < m then tp.p7
  else if 20 < m then tp.p5
  else if 12 < m then tp.p4
  else if 6 < m then tp.p3
  else if 2 < m then tp.p2
  else tp.pc

/-- Applicable per-unit-`m` nonlinear price for an irreducible common nonlinear factor `(b, m)`,
incorporating the 5-column conic at `b = m = 2`, the 11-tier fixed-jet Veronese ladder, and the
Case-1 companion-cofactor fallback `s₂ + v₂`. -/
def factorUnitPrice (w : Window) (j b m : ℕ) : ℕ :=
  selectTierPrice
    (tierPricesFast (agree w) (shortfall w) (coreFloor w) (maxBlowupHCore w j b)
      ((2 * b - 1) * n) j b (resS2 w j + resV2 w j)) m

/-- Certified dual slope `α(w, j, c)` (per-`c` at `j = 4`, uniform across `c` for `j ≠ 4`). -/
def alpha (w : Window) (j c : ℕ) : ℕ :=
  if j = 4 then w.alphas4.getD (c - 2) 0 else w.alphasOther.getD j 0

/-- Certified dual ordinate surcharge `β(w, j, c)`. -/
def beta (w : Window) (j c : ℕ) : ℕ :=
  if j = 4 then w.betas4.getD (c - 2) 0 else w.betasOther.getD j 0

/-- Collinear rich-head population cap via Cauchy–Schwarz core union. -/
def collinearMass (w : Window) (j : ℕ) : ℕ :=
  if j = 0 then 0
  else if j ≤ 2 then j * (w.errors + 1)
  else
    let C := coreFloor w
    let u := ceilDiv (j * C * C) (C + (j - 1) * d)
    min (j * (w.errors + 1)) (j * n - (j - 1) * u)

/-- Non-exceptional rich-head population allowance for `j` rich heads in window `w`:
- `j ≤ 3`: `j * (e + 1)` (unconditional).
- `j = 4`: `max` of collinear cap and (`2,125,114,027` at W0; `(1,1,1,6)` at W1–W2; `(1,1,1,7)` at W3).
- `j = 5`: `max` of collinear cap and `2,058,021,547` (`EighthFourPlusOne`) at W0–W1; collinear cap at W2–W3.
- `j ≥ 6`: all `j` heads are collinear (`15 C > 3n + 20d` and `13 C > 3n + 13d`). -/
def ordHeadMass (w : Window) (j : ℕ) : ℕ :=
  if j ≤ 3 then j * (w.errors + 1)
  else if j = 4 then
    let base := collinearMass w 4
    if w.hasPredecessorCap then max base 2125114027
    else if w.has1116 then max base (3 * (w.errors + 1) + (1 + w.errors / 6))
    else max base (3 * (w.errors + 1) + (1 + w.errors / 7))
  else if j = 5 then
    let base := collinearMass w 5
    if w.has41Cap then max base 2058021547
    else base
  else collinearMass w j

/-- Empty-case (no active common nonlinear factor) residual charge. -/
def emptyResidual (w : Window) (j : ℕ) : ℕ :=
  let s1 := resS1 w j
  let v1 := resV1 w j
  let s2 := resS2 w j
  let v2 := resV2 w j
  s1 + s1 * v2 + v1 * (s2 + w.cutoff) + w.linMult * s2

/-- Shared-factor residual charge for maximum active nonlinear ordinate degree `c ∈ [2, v₁]`. -/
def nonlinearResidual (w : Window) (j c : ℕ) : ℕ :=
  let s1 := resS1 w j
  let v1 := resV1 w j
  let s2 := resS2 w j
  let v2 := resV2 w j
  let a := alpha w j c
  let β := beta w j c
  let u := v1 - c
  let D := v2 - c
  let base := s1 + s2 * a + v1 * β
  let extra :=
    if u = 0 then 0
    else if u = 1 then max w.cutoff (w.linMult * (s1 - s2))
    else u * w.cutoff + ((s1 - s2) + D + u + w.linMult - a) * D
  base + extra

/-- Single-interval endpoint check `(p - a) * min(s2, hi) ≤ β * b`. -/
private def checkInterval (s2 b a β lo hi p : ℕ) : Bool :=
  let hi' := min s2 hi
  if lo < hi' && b ≤ hi' then decide ((p - a) * hi' ≤ β * b) else true

private theorem checkInterval_sound {s2 b a β lo hi p m : ℕ}
    (hchk : checkInterval s2 b a β lo hi p = true)
    (hbm : b ≤ m) (hms : m ≤ s2) (hlo : lo < m) (hhi : m ≤ hi) :
    p * m ≤ a * m + β * b := by
  unfold checkInterval at hchk
  have hmle : m ≤ min s2 hi := Nat.le_min.mpr ⟨hms, hhi⟩
  have h1 : lo < min s2 hi := lt_of_lt_of_le hlo hmle
  have h2 : b ≤ min s2 hi := le_trans hbm hmle
  have htrue : (lo < min s2 hi && b ≤ min s2 hi) = true := by simp [h1, h2]
  simp only [htrue, ite_true, decide_eq_true_eq] at hchk
  have hmul : (p - a) * m ≤ β * b := le_trans (Nat.mul_le_mul_left _ hmle) hchk
  by_cases hpa : a ≤ p
  · have := Nat.sub_mul p a m; omega
  · have : p * m ≤ a * m := Nat.mul_le_mul_right m (by omega); omega

/-- Endpoint dual check for one fixed `(b, c)` against precomputed `TierPrices`. -/
private def checkTiersAgainst (s2 b a β : ℕ) (tp : TierPrices) : Bool :=
  (decide (b ≠ 2) || decide ((tp.pc - a) * 2 ≤ β * b)) &&
  checkInterval s2 b a β 2   6   tp.p2  &&
  checkInterval s2 b a β 6   12  tp.p3  &&
  checkInterval s2 b a β 12  20  tp.p4  &&
  checkInterval s2 b a β 20  42  tp.p5  &&
  checkInterval s2 b a β 42  56  tp.p7  &&
  checkInterval s2 b a β 56  72  tp.p8  &&
  checkInterval s2 b a β 72  90  tp.p9  &&
  checkInterval s2 b a β 90  132 tp.p10 &&
  checkInterval s2 b a β 132 182 tp.p12 &&
  checkInterval s2 b a β 182 210 tp.p14 &&
  checkInterval s2 b a β 210 s2  tp.p15

private theorem checkTiersAgainst_sound {s2 b a β m : ℕ} {tp : TierPrices}
    (hchk : checkTiersAgainst s2 b a β tp = true)
    (hb : 2 ≤ b) (hbm : b ≤ m) (hms : m ≤ s2) :
    selectTierPrice tp m * m ≤ a * m + β * b := by
  unfold checkTiersAgainst at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩, h8⟩, h9⟩, h10⟩, h12⟩, h14⟩, h15⟩
  unfold selectTierPrice
  by_cases g15 : 210 < m
  · simp only [g15, ite_true]; exact checkInterval_sound h15 hbm hms g15 hms
  simp only [g15, ite_false]
  by_cases g14 : 182 < m
  · simp only [g14, ite_true]; exact checkInterval_sound h14 hbm hms g14 (by omega)
  simp only [g14, ite_false]
  by_cases g12 : 132 < m
  · simp only [g12, ite_true]; exact checkInterval_sound h12 hbm hms g12 (by omega)
  simp only [g12, ite_false]
  by_cases g10 : 90 < m
  · simp only [g10, ite_true]; exact checkInterval_sound h10 hbm hms g10 (by omega)
  simp only [g10, ite_false]
  by_cases g9 : 72 < m
  · simp only [g9, ite_true]; exact checkInterval_sound h9 hbm hms g9 (by omega)
  simp only [g9, ite_false]
  by_cases g8 : 56 < m
  · simp only [g8, ite_true]; exact checkInterval_sound h8 hbm hms g8 (by omega)
  simp only [g8, ite_false]
  by_cases g7 : 42 < m
  · simp only [g7, ite_true]; exact checkInterval_sound h7 hbm hms g7 (by omega)
  simp only [g7, ite_false]
  by_cases g5 : 20 < m
  · simp only [g5, ite_true]; exact checkInterval_sound h5 hbm hms g5 (by omega)
  simp only [g5, ite_false]
  by_cases g4 : 12 < m
  · simp only [g4, ite_true]; exact checkInterval_sound h4 hbm hms g4 (by omega)
  simp only [g4, ite_false]
  by_cases g3 : 6 < m
  · simp only [g3, ite_true]; exact checkInterval_sound h3 hbm hms g3 (by omega)
  simp only [g3, ite_false]
  by_cases g2 : 2 < m
  · simp only [g2, ite_true]; exact checkInterval_sound h2 hbm hms g2 (by omega)
  simp only [g2, ite_false]
  have hb2 : b = 2 := by omega
  have hm2 : m = 2 := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hne | hle
  · exact absurd hb2 hne
  · subst hm2
    by_cases hpa : a ≤ tp.pc
    · have := Nat.sub_mul tp.pc a 2; omega
    · have : tp.pc * 2 ≤ a * 2 := Nat.mul_le_mul_right 2 (by omega); omega

/-- Single-pass exact certificate verifier for window `w` at rich-head count `j`.
Computes `maxBlowupHCore` and all 12 fixed-jet Veronese tier prices **once per `(j, b)`**,
then checks every active `c ∈ [b, v₁]`, every slope guard, every non-underflow guard, and
every budget inequality. -/
def checkDualRow (w : Window) (j : ℕ) : Bool :=
  let h := condH j
  let sh1 := shape w false h
  let rem := j - h.val
  let s1 := resS1 w j
  let v1 := resV1 w j
  let s2 := resS2 w j
  let v2 := resV2 w j
  let t := agree w
  let ell := shortfall w
  let C := coreFloor w
  let fallback := s2 + v2
  let Dstar_ok :=
    sh1.order * w.errors + 1 + rem * (w.errors + 1) ≤
      ordinate w false h * (n - d) + h.val * sh1.drop * (t - 1 - d)
  let basic_ok :=
    decide Dstar_ok &&
    decide (rem ≤ sh1.plane ∧ rem ≤ ordinate w false h ∧
            rem ≤ (shape w true h).plane ∧ rem ≤ ordinate w true h) &&
    decide (s2 ≤ s1 ∧ v1 ≤ v2) &&
    decide (ordHeadMass w j + emptyResidual w j ≤ w.ordBound) &&
    (decide (j ≠ 4) || decide (emptyResidual w j ≤ w.res4Bound))
  let dual_ok :=
    if v1 < 2 then true
    else
      (List.range (v1 - 1)).all (fun bIdx =>
        let b := bIdx + 2
        let wMax := weight w false h - rem * d - 1
        let H := maxBlowupHCore w j b
        let R := (2 * b - 1) * n
        let tiers := tierPricesFast t ell C H R j b fallback
        decide (b * d ≤ wMax ∧ b * d ≤ b * t - 1) &&
        (List.range (v1 + 1 - b)).all (fun dc =>
          let c := b + dc
          checkTiersAgainst s2 b (alpha w j c) (beta w j c) tiers))
  let budget_ok :=
    if v1 < 2 then true
    else
      (List.range (v1 - 1)).all (fun cIdx =>
        let c := cIdx + 2
        let u := v1 - c
        let D := v2 - c
        let a := alpha w j c
        let slopeOk :=
          if u = 0 then true
          else if u = 1 then decide (w.linMult ≤ a)
          else decide (D + u + w.linMult ≤ a)
        slopeOk &&
        decide (ordHeadMass w j + nonlinearResidual w j c ≤ w.ordBound) &&
        (decide (j ≠ 4) || decide (nonlinearResidual w j c ≤ w.res4Bound)))
  basic_ok && dual_ok && budget_ok

set_option maxRecDepth 8192 in
/-- Tame-characteristic guards over `p₂ = 2^30 (2^129 + 13) + 1`, conic determinant positivity
(`5t - n - 6d > 0`), linear-factor multiplicity bounds (`4n ≤ (t - d) * (linMult - 1)`),
collinear-core thresholds (`15 C > 3n + 20d` & `13 C > 3n + 13d`), and strict budget safety
(`ordBound < 2^31`). -/
theorem characteristic_guards :
    ∀ i : Fin 4,
      let w := win i
      let t := agree w
      let C := coreFloor w
      w.errors < n ∧
      d < C ∧
      n + 6 * d < 5 * t ∧
      4 * n ≤ (t - d) * (w.linMult - 1) ∧
      1 ≤ w.linMult ∧
      3 * n + 20 * d < 15 * C ∧
      3 * n + 13 * d < 13 * C ∧
      2 * weight w false ⟨0, by decide⟩ * ordinate w false ⟨0, by decide⟩ < p₂ ∧
      2 * weight w true ⟨0, by decide⟩ * ordinate w true ⟨0, by decide⟩ < p₂ ∧
      (shape w false ⟨0, by decide⟩).plane * ((shape w false ⟨0, by decide⟩).plane - 1) < p₂ ∧
      15 * 14 < p₂ ∧
      w.ordBound < budget := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Kernel certification of `checkDualRow` across all four production windows `W0–W3` and every
possible rich-head count `0 ≤ j ≤ v₁(0) = maxHeads i`. -/
theorem dual_rows_checked :
    ∀ (i : Fin 4) (j : Fin (maxHeads i + 1)),
      checkDualRow (win i) j.val = true := by
  decide +kernel

/-- Sound extraction of every dual nonlinear pricing inequality `factorUnitPrice * m ≤ α * m + β * b`
and every residual budget & slope condition from `dual_rows_checked`. -/
theorem dual_prices (i : Fin 4) (j : Fin (maxHeads i + 1)) :
    let w := win i
    ordHeadMass w j.val + emptyResidual w j.val ≤ w.ordBound ∧
    (j.val = 4 → emptyResidual w j.val ≤ w.res4Bound) ∧
    resS2 w j.val ≤ resS1 w j.val ∧
    resV1 w j.val ≤ resV2 w j.val ∧
    (∀ c, 2 ≤ c → c ≤ resV1 w j.val →
      ordHeadMass w j.val + nonlinearResidual w j.val c ≤ w.ordBound ∧
      (j.val = 4 → nonlinearResidual w j.val c ≤ w.res4Bound) ∧
      (resV1 w j.val - c = 1 → w.linMult ≤ alpha w j.val c) ∧
      (2 ≤ resV1 w j.val - c →
        (resV2 w j.val - c) + (resV1 w j.val - c) + w.linMult ≤ alpha w j.val c) ∧
      ∀ b m, 2 ≤ b → b ≤ c → b ≤ m → m ≤ resS2 w j.val →
        factorUnitPrice w j.val b m * m ≤ alpha w j.val c * m + beta w j.val c * b) := by
  have hrow := dual_rows_checked i j
  dsimp only
  set w := win i
  unfold checkDualRow at hrow
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, ⟨hs21, hv12⟩⟩, hempty⟩, hempty4⟩, hdual⟩, hbud⟩ := hrow
  refine ⟨hempty, fun hj4 => hempty4.resolve_left (fun h => h hj4), hs21, hv12, ?_⟩
  intro c hc2 hcv1
  have hv2 : ¬ resV1 w j.val < 2 := by omega
  simp only [hv2, ite_false, List.all_eq_true] at hdual hbud
  have hc_mem : c - 2 ∈ List.range (resV1 w j.val - 1) := by
    rw [List.mem_range]; omega
  have hbc := hbud (c - 2) hc_mem
  have hc_eq : c - 2 + 2 = c := by omega
  rw [hc_eq] at hbc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbc
  obtain ⟨⟨hslope, hnl⟩, hnl4⟩ := hbc
  refine ⟨hnl, fun hj4 => hnl4.resolve_left (fun h => h hj4), ?_, ?_, ?_⟩
  · intro hu1
    rw [hu1] at hslope
    simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true, decide_eq_true_eq] at hslope
    exact hslope
  · intro hu2
    have hu0 : resV1 w j.val - c ≠ 0 := by omega
    have hu1 : resV1 w j.val - c ≠ 1 := by omega
    simp only [hu0, hu1, ite_false, decide_eq_true_eq] at hslope
    exact hslope
  · intro b m hb2 hbc' hbm hms
    have hb_mem : b - 2 ∈ List.range (resV1 w j.val - 1) := by
      rw [List.mem_range]; omega
    have hdb := hdual (b - 2) hb_mem
    have hb_eq : b - 2 + 2 = b := by omega
    rw [hb_eq] at hdb
    simp only [Bool.and_eq_true, List.all_eq_true] at hdb
    have hdc_mem : c - b ∈ List.range (resV1 w j.val + 1 - b) := by
      rw [List.mem_range]; omega
    have hchk := hdb.2 (c - b) hdc_mem
    have hbc_eq : b + (c - b) = c := by omega
    rw [hbc_eq] at hchk
    exact checkTiersAgainst_sound hchk hb2 hbm hms

/-- **Full shared-factor nonlinear & linear allocation across W0–W3** (an arithmetic certificate
on abstract natural-number inputs): for every window `i : Fin 4`, every rich-head count
`0 ≤ j ≤ v₁(0) = maxHeads i`, and all natural numbers `heads`, `scalar`, `outside`, `small`,
`popN`, `popL` satisfying the hypotheses below (which model a decomposition of the bad scalars
into rich-head labels, scalar-only primary factors, active common nonlinear factors `S` with
maximum ordinate degree `c` when nonempty, common nonaffine linear factors `T`, small residual
affine heads, and residual coprime resultant intersections), the total is at most `ordBound`,
which is strictly below `2^31` (and at `j = 4` the non-head part is at most `res4Bound`:
**`110,297`** at `5k`, **`429,567`** at `678,017,000`, and **`673,895`** at `679,477,247`).
That the bad scalars of an actual received pair satisfy these hypotheses, in particular `hheads`
and the prices in `hcases`, is the written argument and is not proved here. -/
theorem allocation {J L : Type*} [DecidableEq J] [DecidableEq L]
    (i : Fin 4) (j : Fin (maxHeads i + 1))
    (S : Finset J) (T : Finset L)
    (valN degN popN : J → ℕ) (degL popL : L → ℕ)
    (heads scalar outside small : ℕ)
    (hheads : heads ≤ ordHeadMass (win i) j.val)
    (hscalar : scalar ≤ resS1 (win i) j.val)
    (hvalN : ∀ a ∈ S, 2 ≤ valN a ∧ valN a ≤ degN a)
    (hpopL : ∀ l ∈ T, popL l ≤ degL l * (win i).linMult)
    (hcases :
      (S = ∅ ∧ outside ≤ resS1 (win i) j.val * resV2 (win i) j.val +
          resV1 (win i) j.val * resS2 (win i) j.val ∧
        small ≤ resV1 (win i) j.val * (win i).cutoff ∧
        ∑ l ∈ T, degL l ≤ resS2 (win i) j.val) ∨
      (∃ c : ℕ, 2 ≤ c ∧ c ≤ resV1 (win i) j.val ∧
        (∀ a ∈ S, valN a ≤ c) ∧
        (∑ a ∈ S, valN a) ≤ resV1 (win i) j.val ∧
        (∑ a ∈ S, degN a) ≤ resS2 (win i) j.val ∧
        (∀ a ∈ S, popN a ≤ degN a * factorUnitPrice (win i) j.val (valN a) (degN a)) ∧
        let u := resV1 (win i) j.val - c
        let D := resV2 (win i) j.val - c
        let z := resS2 (win i) j.val - ∑ a ∈ S, degN a
        (u = 0 → outside = 0 ∧ small = 0 ∧ ∑ l ∈ T, degL l = 0) ∧
        (u = 1 → outside = 0 ∧
          small + ∑ l ∈ T, popL l ≤ max (win i).cutoff
            ((win i).linMult * (resS1 (win i) j.val - resS2 (win i) j.val + z))) ∧
        (2 ≤ u → small ≤ u * (win i).cutoff ∧
          ∑ l ∈ T, degL l ≤ z ∧
          outside ≤ (resS1 (win i) j.val - resS2 (win i) j.val + z) * min D z + u * z))) :
    heads + scalar + outside + small + (∑ a ∈ S, popN a) + (∑ l ∈ T, popL l) ≤ (win i).ordBound ∧
    (j.val = 4 → scalar + outside + small + (∑ a ∈ S, popN a) + (∑ l ∈ T, popL l) ≤ (win i).res4Bound) ∧
    (win i).ordBound < budget := by
  have hdp := dual_prices i j
  have hcg := characteristic_guards i
  set w := win i
  obtain ⟨hempty, hempty4, hs21, hv12, hnonempty⟩ := hdp
  have hbud_lt : w.ordBound < budget := hcg.2.2.2.2.2.2.2.2.2.2.2
  clear hcg
  rcases hcases with ⟨rfl, hout, hsm, hdegL⟩ |
    ⟨c, hc2, hcv1, hval_le_c, hsumV, hsumD, hpopN, hu0, hu1, hu2⟩
  · have hsumL : ∑ l ∈ T, popL l ≤ resS2 w j.val * w.linMult := by
      calc ∑ l ∈ T, popL l
          ≤ ∑ l ∈ T, degL l * w.linMult := Finset.sum_le_sum hpopL
        _ = (∑ l ∈ T, degL l) * w.linMult := (Finset.sum_mul T degL _).symm
        _ ≤ resS2 w j.val * w.linMult := Nat.mul_le_mul_right _ hdegL
    have hres_le : scalar + outside + small + 0 + (∑ l ∈ T, popL l) ≤ emptyResidual w j.val := by
      unfold emptyResidual
      dsimp only
      have hcomm : resS2 w j.val * w.linMult = w.linMult * resS2 w j.val := Nat.mul_comm _ _
      have hdist : resV1 w j.val * (resS2 w j.val + w.cutoff) =
          resV1 w j.val * resS2 w j.val + resV1 w j.val * w.cutoff := Nat.mul_add _ _ _
      omega
    simp only [Finset.sum_empty]
    exact ⟨by omega, fun hj4 => le_trans hres_le (hempty4 hj4), hbud_lt⟩
  · obtain ⟨hnl, hnl4, hslope1, hslope2, hfactor⟩ := hnonempty c hc2 hcv1
    clear hnonempty
    have eachN (a : J) (ha : a ∈ S) :
        popN a ≤ degN a * alpha w j.val c + valN a * beta w j.val c := by
      obtain ⟨hb2, hbm⟩ := hvalN a ha
      have hms : degN a ≤ resS2 w j.val :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hsumD
      exact (hpopN a ha).trans (by
        have hf := hfactor (valN a) (degN a) hb2 (hval_le_c a ha) hbm hms
        simpa [Nat.mul_comm] using hf)
    have hsumN : ∑ a ∈ S, popN a ≤
        (∑ a ∈ S, degN a) * alpha w j.val c + resV1 w j.val * beta w j.val c := by
      calc ∑ a ∈ S, popN a
          ≤ ∑ a ∈ S, (degN a * alpha w j.val c + valN a * beta w j.val c) :=
            Finset.sum_le_sum eachN
        _ = (∑ a ∈ S, degN a) * alpha w j.val c + (∑ a ∈ S, valN a) * beta w j.val c := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ (∑ a ∈ S, degN a) * alpha w j.val c + resV1 w j.val * beta w j.val c :=
            Nat.add_le_add_left (Nat.mul_le_mul_right (beta w j.val c) hsumV) _
    set u := resV1 w j.val - c
    set D := resV2 w j.val - c
    set z := resS2 w j.val - ∑ a ∈ S, degN a
    have hz_add : (∑ a ∈ S, degN a) + z = resS2 w j.val := Nat.add_sub_of_le hsumD
    have halpha_split : (∑ a ∈ S, degN a) * alpha w j.val c + z * alpha w j.val c =
        resS2 w j.val * alpha w j.val c := by
      rw [← Nat.add_mul, hz_add]
    have hres_le : scalar + outside + small + (∑ a ∈ S, popN a) + (∑ l ∈ T, popL l) ≤
        nonlinearResidual w j.val c := by
      unfold nonlinearResidual
      dsimp only
      by_cases h0 : u = 0
      · have h0' : resV1 w j.val - c = 0 := h0
        simp only [h0', ite_true]
        obtain ⟨hout0, hsm0, hdeg0⟩ := hu0 h0
        have hpopL0 : ∑ l ∈ T, popL l = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          have hdl : degL l = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl).trans_eq hdeg0)
          have := hpopL l hl
          rw [hdl, zero_mul] at this
          exact Nat.eq_zero_of_le_zero this
        omega
      · have h0' : resV1 w j.val - c ≠ 0 := h0
        simp only [h0', ite_false]
        by_cases h1 : u = 1
        · have h1' : resV1 w j.val - c = 1 := h1
          simp only [h1', ite_true]
          obtain ⟨hout0, hcomb⟩ := hu1 h1
          have hsl : w.linMult ≤ alpha w j.val c := hslope1 h1
          have hlinZ := linear_residual_le (w.cutoff : ℤ)
            ((resS1 w j.val - resS2 w j.val : ℕ) : ℤ) (w.linMult : ℤ)
            (alpha w j.val c : ℤ) (z : ℤ) (Int.natCast_nonneg z)
            (Int.natCast_nonneg _) (Int.ofNat_le.mpr hsl)
          have hcombZ : ((small + ∑ l ∈ T, popL l : ℕ) : ℤ) ≤
              max (w.cutoff : ℤ) ((w.linMult : ℤ) * (((resS1 w j.val - resS2 w j.val : ℕ) : ℤ) + z)) := by
            exact_mod_cast hcomb
          have hmaxZ : max (w.cutoff : ℤ) ((w.linMult : ℤ) * ((resS1 w j.val - resS2 w j.val : ℕ) : ℤ)) =
              ((max w.cutoff (w.linMult * (resS1 w j.val - resS2 w j.val)) : ℕ) : ℤ) := by
            push_cast
            rfl
          have hstepN : small + ∑ l ∈ T, popL l ≤
              max w.cutoff (w.linMult * (resS1 w j.val - resS2 w j.val)) + z * alpha w j.val c := by
            have : ((small + ∑ l ∈ T, popL l : ℕ) : ℤ) ≤
                ((max w.cutoff (w.linMult * (resS1 w j.val - resS2 w j.val)) +
                  z * alpha w j.val c : ℕ) : ℤ) := by
              conv_rhs => rw [Nat.cast_add, Nat.cast_mul, mul_comm (z : ℤ)]
              linarith only [hcombZ, hlinZ, hmaxZ]
            exact Int.ofNat_le.mp this
          omega
        · have h1' : resV1 w j.val - c ≠ 1 := h1
          simp only [h1', ite_false]
          have h2 : 2 ≤ u := by omega
          obtain ⟨hsm, hdegL, hout⟩ := hu2 h2
          have hsl : D + u + w.linMult ≤ alpha w j.val c := hslope2 h2
          have hsumL : ∑ l ∈ T, popL l ≤ z * w.linMult := by
            calc ∑ l ∈ T, popL l
                ≤ ∑ l ∈ T, degL l * w.linMult := Finset.sum_le_sum hpopL
              _ = (∑ l ∈ T, degL l) * w.linMult := (Finset.sum_mul T degL _).symm
              _ ≤ z * w.linMult := Nat.mul_le_mul_right _ hdegL
          have hrc := residual_charge_le
            ((resS1 w j.val - resS2 w j.val : ℕ) : ℤ) (D : ℤ)
            ((u + w.linMult : ℕ) : ℤ) (alpha w j.val c : ℤ) (z : ℤ)
            (Int.natCast_nonneg z) (by push_cast; omega)
          have houtZ : ((outside + ∑ l ∈ T, popL l : ℕ) : ℤ) ≤
              (((resS1 w j.val - resS2 w j.val : ℕ) : ℤ) + z) * min (D : ℤ) (z : ℤ) +
                ((u + w.linMult : ℕ) : ℤ) * z := by
            have h1' : (outside : ℤ) ≤
                (((resS1 w j.val - resS2 w j.val : ℕ) : ℤ) + z) * min (D : ℤ) (z : ℤ) +
                  (u : ℤ) * z := by exact_mod_cast hout
            have h2' : ((∑ l ∈ T, popL l : ℕ) : ℤ) ≤ (z : ℤ) * (w.linMult : ℤ) := by
              exact_mod_cast hsumL
            have hmul_c : ((u + w.linMult : ℕ) : ℤ) * (z : ℤ) = (u : ℤ) * (z : ℤ) + (z : ℤ) * (w.linMult : ℤ) := by
              push_cast; ring
            rw [Nat.cast_add, hmul_c]
            linarith only [h1', h2']
          have htop_le : max (0 : ℤ)
              ((((resS1 w j.val - resS2 w j.val : ℕ) : ℤ) + D + (u + w.linMult : ℕ) -
                alpha w j.val c) * D) ≤
              ((((resS1 w j.val - resS2 w j.val) + D + u + w.linMult -
                alpha w j.val c) * D : ℕ) : ℤ) := by
            apply max_le (Int.natCast_nonneg _)
            by_cases hpos : alpha w j.val c ≤ (resS1 w j.val - resS2 w j.val) + D + u + w.linMult
            · have heq : (((resS1 w j.val - resS2 w j.val : ℕ) : ℤ) + D + (u + w.linMult : ℕ) -
                  alpha w j.val c) =
                  (((resS1 w j.val - resS2 w j.val) + D + u + w.linMult -
                    alpha w j.val c : ℕ) : ℤ) := by omega
              rw [heq]
              push_cast
              exact le_rfl
            · have hneg : (((resS1 w j.val - resS2 w j.val : ℕ) : ℤ) + D + (u + w.linMult : ℕ) -
                  alpha w j.val c) ≤ 0 := by omega
              exact (mul_nonpos_of_nonpos_of_nonneg hneg (Int.natCast_nonneg D)).trans
                (Int.natCast_nonneg _)
          have hcombN : outside + ∑ l ∈ T, popL l ≤
              ((resS1 w j.val - resS2 w j.val) + D + u + w.linMult - alpha w j.val c) * D +
                z * alpha w j.val c := by
            have hdiff_mul : (((u + w.linMult : ℕ) : ℤ) - (alpha w j.val c : ℤ)) * (z : ℤ) =
                ((u + w.linMult : ℕ) : ℤ) * (z : ℤ) - (z : ℤ) * (alpha w j.val c : ℤ) := by ring
            have : ((outside + ∑ l ∈ T, popL l : ℕ) : ℤ) ≤
                ((((resS1 w j.val - resS2 w j.val) + D + u + w.linMult -
                  alpha w j.val c) * D + z * alpha w j.val c : ℕ) : ℤ) := by
              conv_rhs => rw [Nat.cast_add]; arg 2; rw [Nat.cast_mul]
              linarith only [houtZ, hrc, htop_le, hdiff_mul]
            exact Int.ofNat_le.mp this
          dsimp only [u, D] at hsm hcombN
          omega
    exact ⟨by omega, fun hj4 => le_trans hres_le (hnl4 hj4), hbud_lt⟩

/-! ## Section 6: Sharpened `671,088,640` core-multiplicity floors -/

/-- Under the core-conditioned `671,088,640` residual allowance (`other ≤ 110,297`, a **`186.8×`**
tightening from `20,607,410` and `1.71×` tighter than Blowup-Dual's `189,082`):
1. **Saturated `(1,1,1,1)` orbit floor**: **`B ≥ 268,380,302`** (within **`55,152`** of the 2-to-1
   double-site threshold `2d = 268,435,454`, i.e., `> 49.9897%` of all `4d = 536,870,908` double sites).
2. **Profile `(1,1,1,5)` collision cap**: at most **`110,300`** total fresh-label collisions across
   all four heads (out of `2,147,483,652` fresh slots, `> 99.9948%` collision-free).
3. **Universal non-Galois homothetic-cover floors across all `0 ≤ s ≤ 4`**:
   image size **`|h(H_reg)| ≥ 671,033,468`** (within `55,172` of `5k`), isolated singleton fibers
   **`≥ 268,325,112`**, and partial-involution pair cap **`P ≤ 402,708,356`**. -/
theorem core_sharpened_floors :
    (∀ (B heads other : ℕ), heads ≤ 2 * B + 3 * (n - 4 * d) → other ≤ 110297 →
      budget < heads + other → 268380302 ≤ B ∧ 2 * d - B ≤ 55152) ∧
    (∀ (heads collisions other : ℕ),
      heads + collisions ≤ 3 * (671088640 + 1) + (1 + 671088640 / 5) →
      other ≤ 110297 → budget < heads + other → collisions ≤ 110300) ∧
    (∀ (imgCard singletons pairs heads other : ℕ),
      2 * heads + 3 * (12 * k - 8) ≤ 6 * n + 4 * imgCard + 72 →
      other ≤ 110297 → budget < heads + other →
      2 * imgCard ≤ n + singletons → imgCard + pairs ≤ n →
      671033468 ≤ imgCard ∧ 268325112 ≤ singletons ∧ pairs ≤ 402708356) := by
  simp only [n, k, d, budget]
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

#print axioms veronese_hermite_jet_separation
#print axioms veronese_hermite_jet_linearIndependent
#print axioms rank_room
#print axioms surfaces
#print axioms greedy_square_mass
#print axioms fill_bonus
#print axioms blowupH_core_mono
#print axioms residual_charge_le
#print axioms linear_residual_le
#print axioms characteristic_guards
#print axioms dual_rows_checked
#print axioms dual_prices
#print axioms allocation
#print axioms core_sharpened_floors

end ArkLib.ProximityGap.Frontier.EighthCoreMultiplicityWindow
