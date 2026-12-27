/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Exact integer Bareiss / Gram-Schmidt separation and pruning soundness

Standalone Mathlib-only formalization of the exact integer Bareiss/Schur-complement Gram-Schmidt
framework and branch-and-bound pruning rule from
`docs/research/proximity-gap/bls-opposite-separation.md` (lines `83–122`):

1. **`BareissCert`:** an integer certificate over a symmetric matrix `G : Fin n → Fin n → ℤ`
   carrying intermediate matrices `A : ℕ → Fin n → Fin n → ℤ` (`A 0 = G`) and positive pivots
   `D : ℕ → ℤ` (`D 0 = 1`, `D (i + 1) = A i i i > 0`) satisfying the division-free Bareiss
   step `D i * A (i + 1) j k = D (i + 1) * A i j k - A i j i * A i i k` for `i < j, k`.
2. **`bareiss_symm`, `bareiss_D_pos`, `bareiss_step_eq_ediv`:** symmetry and pivot positivity
   persist across all steps, and the recurrence is equivalent to exact integer division
   `A (i + 1) j k = (D (i + 1) * A i j k - A i j i * A i i k) / D i`.
3. **`bareiss_quadForm_eq_gs_sum`:** exact Gram-Schmidt orthogonal decomposition over `ℚ`:
   `quadForm G x = ∑ i : Fin n, (D (i + 1) * x i + s i)^2 / (D (i + 1) * D i)`
   where `s i = ∑_{j > i} A i i j * x j`, yielding `bareiss_posDef`.
4. **`bareiss_gs_ratio_le_quadForm` & `bareiss_gs_floor_box_zero`:** if `i` is the last nonzero
   coordinate of `x`, then `D (i + 1) / D i ≤ quadForm G x`; if every ratio is at least `F` and
   `quadForm G x ≤ n * B ^ 2 < F`, then `x = 0`. Specialized at `dim31_bls_zero_of_floor`
   (`31 * 4 ^ 2 = 496 < 4009`).
5. **`bnb_abs_bound`, `bnb_prune_safe`, `bnb_soundness`, `delta_l2_sq_le_80`:** exact integer
   branch-and-bound pruning safety with floor-rounded subtractions (for arbitrary `scale > 0`
   and `bound`, covering `scale = 4096, bound = 80`) and the `ℓ¹ ≤ 10, ‖δ‖_∞ ≤ 4 ⟹ ‖δ‖₂² ≤ 80`
   cross-profile box bound.

Note: Standalone framework theorems complementing `BlsLatticeGramCert.lean` (which proves the
last-nonzero Gram-Schmidt lower bound and convexity reduction) with the full exact Gram-Schmidt
orthogonal decomposition equality, positive definiteness, integer division equivalence, and
multi-step descending branch-and-bound soundness. The specific 31- and 63-dimensional integer
lattice basis certificates, the `1,148,589`-node enumeration trace, the identity `det G = D n`,
and `RankReview.listAnswer` are outside the scope of this file.
-/

set_option autoImplicit false

namespace ProximityGap.BareissGramSchmidt

open Finset
open scoped BigOperators

/-- Integer quadratic form `∑ j, ∑ k, x j * G j k * x k` evaluated in `ℚ`. -/
def quadForm {n : ℕ} (G : Fin n → Fin n → ℤ) (x : Fin n → ℤ) : ℚ :=
  ∑ j : Fin n, ∑ k : Fin n, (x j : ℚ) * (G j k : ℚ) * (x k : ℚ)

/-- Trailing quadratic form over coordinates `j, k ≥ m`. -/
def tailQuad {n : ℕ} (P : Fin n → Fin n → ℚ) (m : ℕ) (x : Fin n → ℚ) : ℚ :=
  ∑ j ∈ univ.filter (fun j : Fin n => m ≤ j.1),
    ∑ k ∈ univ.filter (fun k : Fin n => m ≤ k.1), x j * P j k * x k

/-- One-step Schur complement of `P` off coordinate `m`. -/
def schurNext {n : ℕ} (P : Fin n → Fin n → ℚ) (m : ℕ) (hm : m < n)
    (j k : Fin n) : ℚ :=
  P j k - P j ⟨m, hm⟩ * P ⟨m, hm⟩ k / P ⟨m, hm⟩ ⟨m, hm⟩

/-- Exact completion-of-the-square step for a symmetric trailing quadratic form. -/
theorem schur_complete_square {n : ℕ} (P : Fin n → Fin n → ℚ) (m : ℕ) (hm : m < n)
    (x : Fin n → ℚ)
    (hsymm : ∀ j : Fin n, m < j.1 → P j ⟨m, hm⟩ = P ⟨m, hm⟩ j)
    (hpiv : P ⟨m, hm⟩ ⟨m, hm⟩ ≠ 0) :
    tailQuad P m x =
      (P ⟨m, hm⟩ ⟨m, hm⟩ * x ⟨m, hm⟩ +
          ∑ j ∈ univ.filter (fun j : Fin n => m < j.1), P ⟨m, hm⟩ j * x j) ^ 2 /
        P ⟨m, hm⟩ ⟨m, hm⟩ +
      tailQuad (schurNext P m hm) (m + 1) x := by
  let p : Fin n := ⟨m, hm⟩
  let S : Finset (Fin n) := univ.filter (fun j : Fin n => m ≤ j.1)
  let T : Finset (Fin n) := univ.filter (fun j : Fin n => m < j.1)
  have hS : S = insert p T := by
    ext j
    simp only [S, T, mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff, p]
    omega
  have hpT : p ∉ T := by simp [T, p]
  have hT_eq : univ.filter (fun j : Fin n => m + 1 ≤ j.1) = T := by
    ext j; simp only [T, mem_filter, mem_univ, true_and]; omega
  set r : ℚ := ∑ j ∈ T, P p j * x j
  have hcross : ∑ j ∈ T, x j * P j p * x p = x p * r := by
    calc ∑ j ∈ T, x j * P j p * x p
        = ∑ j ∈ T, x p * (P p j * x j) := by
          refine sum_congr rfl fun j hj => ?_
          have hmj : m < j.1 := (mem_filter.mp hj).2
          rw [hsymm j hmj]; ring
      _ = x p * r := by rw [← mul_sum]
  have htop : ∑ k ∈ S, x p * P p k * x k = x p * (P p p * x p + r) := by
    rw [hS, sum_insert hpT]
    have hrest : ∑ k ∈ T, x p * P p k * x k = x p * r := by
      calc ∑ k ∈ T, x p * P p k * x k
          = ∑ k ∈ T, x p * (P p k * x k) := sum_congr rfl fun k _ => by ring
        _ = x p * r := by rw [← mul_sum]
    rw [hrest]; ring
  have hbot : ∑ j ∈ T, ∑ k ∈ S, x j * P j k * x k =
      x p * r + ∑ j ∈ T, ∑ k ∈ T, x j * P j k * x k := by
    have hsplit : ∑ j ∈ T, ∑ k ∈ S, x j * P j k * x k =
        ∑ j ∈ T, (x j * P j p * x p + ∑ k ∈ T, x j * P j k * x k) :=
      sum_congr rfl fun j _ => by rw [hS, sum_insert hpT]
    rw [hsplit, sum_add_distrib, hcross]
  have hschur : ∑ j ∈ T, ∑ k ∈ T, x j * schurNext P m hm j k * x k =
      (∑ j ∈ T, ∑ k ∈ T, x j * P j k * x k) - r ^ 2 / P p p := by
    have hexp : ∀ j ∈ T, ∀ k ∈ T,
        x j * schurNext P m hm j k * x k =
          x j * P j k * x k - (P p j * x j) * (P p k * x k) / P p p := by
      intro j hj k _
      have hmj : m < j.1 := (mem_filter.mp hj).2
      simp only [schurNext, p] at *
      rw [hsymm j hmj]; ring
    calc ∑ j ∈ T, ∑ k ∈ T, x j * schurNext P m hm j k * x k
        = ∑ j ∈ T, ∑ k ∈ T,
            (x j * P j k * x k - (P p j * x j) * (P p k * x k) / P p p) :=
          sum_congr rfl fun j hj => sum_congr rfl fun k hk => hexp j hj k hk
      _ = (∑ j ∈ T, ∑ k ∈ T, x j * P j k * x k) -
          ∑ j ∈ T, ∑ k ∈ T, (P p j * x j) * (P p k * x k) / P p p := by
          simp_rw [sum_sub_distrib]
      _ = (∑ j ∈ T, ∑ k ∈ T, x j * P j k * x k) - r ^ 2 / P p p := by
          congr 1
          calc ∑ j ∈ T, ∑ k ∈ T, (P p j * x j) * (P p k * x k) / P p p
              = (∑ j ∈ T, ∑ k ∈ T, (P p j * x j) * (P p k * x k)) / P p p := by
                simp_rw [← sum_div]
            _ = (r * r) / P p p := by rw [← sum_mul_sum]
            _ = r ^ 2 / P p p := by rw [sq]
  have hsplit_outer :
      ∑ j ∈ S, ∑ k ∈ S, x j * P j k * x k =
        (∑ k ∈ S, x p * P p k * x k) + ∑ j ∈ T, ∑ k ∈ S, x j * P j k * x k := by
    rw [hS, sum_insert hpT]
  change ∑ j ∈ S, ∑ k ∈ S, x j * P j k * x k =
    (P p p * x p + r) ^ 2 / P p p +
    ∑ j ∈ univ.filter (fun j : Fin n => m + 1 ≤ j.1),
      ∑ k ∈ univ.filter (fun k : Fin n => m + 1 ≤ k.1),
        x j * schurNext P m hm j k * x k
  rw [hsplit_outer, htop, hbot, hT_eq, hschur]
  have hpiv' : P p p ≠ 0 := hpiv
  field_simp [hpiv']
  ring

/-- Division-free integer Bareiss certificate for a symmetric matrix `G : Fin n → Fin n → ℤ`. -/
structure BareissCert {n : ℕ} (G : Fin n → Fin n → ℤ) where
  /-- Intermediate Bareiss matrices `A 0, ..., A n` with `A 0 = G`. -/
  A : ℕ → Fin n → Fin n → ℤ
  /-- Pivot sequence with `D 0 = 1` and `D (i + 1) = A i ⟨i, hi⟩ ⟨i, hi⟩`. -/
  D : ℕ → ℤ
  /-- Initial matrix equals `G`. -/
  init : ∀ j k, A 0 j k = G j k
  /-- Base pivot `D_{-1} = 1`. -/
  D_zero : D 0 = 1
  /-- Symmetry of `G`. -/
  symm : ∀ j k, G j k = G k j
  /-- Each pivot equals the leading diagonal entry of the trailing block. -/
  diag : ∀ (i : ℕ) (hi : i < n), D (i + 1) = A i ⟨i, hi⟩ ⟨i, hi⟩
  /-- Strict positivity of every pivot `D (i + 1)`. -/
  pos : ∀ (i : ℕ) (_hi : i < n), 0 < D (i + 1)
  /-- Exact division-free Bareiss recurrence on the trailing block `i < j, k`. -/
  step : ∀ (i : ℕ) (hi : i < n) (j k : Fin n), i < j.1 → i < k.1 →
    D i * A (i + 1) j k = D (i + 1) * A i j k - A i j ⟨i, hi⟩ * A i ⟨i, hi⟩ k

section CertificateProps

variable {n : ℕ} {G : Fin n → Fin n → ℤ} (C : BareissCert G)

/-- Every pivot `D m` (`m ≤ n`) is strictly positive. -/
theorem bareiss_D_pos : ∀ m : ℕ, m ≤ n → 0 < C.D m
  | 0, _ => by rw [C.D_zero]; exact Int.one_pos
  | m + 1, hm => C.pos m (by omega)

/-- Symmetry persists on the trailing block `m ≤ j, k` at every Bareiss step `m ≤ n`. -/
theorem bareiss_symm : ∀ m : ℕ, m ≤ n →
    ∀ j k : Fin n, m ≤ j.1 → m ≤ k.1 → C.A m j k = C.A m k j
  | 0, _, j, k, _, _ => by rw [C.init, C.init, C.symm]
  | m + 1, hm, j, k, hj, hk => by
    have hmn : m < n := by omega
    have hDne : C.D m ≠ 0 := (bareiss_D_pos C m (by omega)).ne'
    have h1 := C.step m hmn j k (by omega) (by omega)
    have h2 := C.step m hmn k j (by omega) (by omega)
    have ih := bareiss_symm m (by omega)
    have hjk := ih j k (by omega) (by omega)
    have hjp := ih j ⟨m, hmn⟩ (by omega) (le_refl m)
    have hpk := ih ⟨m, hmn⟩ k (le_refl m) (by omega)
    have heq : C.D m * C.A (m + 1) j k = C.D m * C.A (m + 1) k j := by
      rw [h1, h2, hjk, hjp, hpk]; ring
    exact mul_left_cancel₀ hDne heq

/-- Exact divisibility and integer-division form of the Bareiss step. -/
theorem bareiss_step_eq_ediv (i : ℕ) (hi : i < n) (j k : Fin n)
    (hj : i < j.1) (hk : i < k.1) :
    C.D i ∣ (C.D (i + 1) * C.A i j k - C.A i j ⟨i, hi⟩ * C.A i ⟨i, hi⟩ k) ∧
    C.A (i + 1) j k =
      (C.D (i + 1) * C.A i j k - C.A i j ⟨i, hi⟩ * C.A i ⟨i, hi⟩ k) / C.D i := by
  have hst := C.step i hi j k hj hk
  have hne : C.D i ≠ 0 := (bareiss_D_pos C i (by omega)).ne'
  refine ⟨⟨C.A (i + 1) j k, hst.symm⟩, ?_⟩
  rw [← hst, Int.mul_ediv_cancel_left _ hne]

/-- Normalized trailing matrix `A_m / D_m` over `ℚ`. -/
def normMat (m : ℕ) (j k : Fin n) : ℚ := (C.A m j k : ℚ) / (C.D m : ℚ)

/-- On the trailing block `m + 1 ≤ j, k`, `normMat (m + 1)` is the Schur complement of
`normMat m`. -/
theorem bareiss_normMat_step (m : ℕ) (hm : m < n) (j k : Fin n)
    (hj : m < j.1) (hk : m < k.1) :
    normMat C (m + 1) j k = schurNext (normMat C m) m hm j k := by
  have hDm : (C.D m : ℚ) ≠ 0 := by
    exact_mod_cast (bareiss_D_pos C m (by omega)).ne'
  have hDm1 : (C.D (m + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (bareiss_D_pos C (m + 1) (by omega)).ne'
  have hst : (C.D m : ℚ) * (C.A (m + 1) j k : ℚ) =
      (C.D (m + 1) : ℚ) * (C.A m j k : ℚ) -
      (C.A m j ⟨m, hm⟩ : ℚ) * (C.A m ⟨m, hm⟩ k : ℚ) := by
    exact_mod_cast C.step m hm j k hj hk
  have hdg : (C.D (m + 1) : ℚ) = (C.A m ⟨m, hm⟩ ⟨m, hm⟩ : ℚ) := by
    exact_mod_cast C.diag m hm
  simp only [normMat, schurNext, ← hdg]
  field_simp [hDm, hDm1]
  linarith [hst]

/-- Saved trailing row dot product `s_i = ∑_{j > i} A_{i, i, j} * x_j`. -/
def tailRow (x : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ j ∈ univ.filter (fun j : Fin n => i.1 < j.1), C.A i.1 i j * x j

/-- Integer Gram-Schmidt numerator `D_{i+1} * x_i + s_i`. -/
def gsNum (x : Fin n → ℤ) (i : Fin n) : ℤ :=
  C.D (i.1 + 1) * x i + tailRow C x i

/-- Rational Gram-Schmidt contribution `(D_{i+1} * x_i + s_i)^2 / (D_{i+1} * D_i)`. -/
def gsTerm (x : Fin n → ℤ) (i : Fin n) : ℚ :=
  (gsNum C x i : ℚ) ^ 2 / ((C.D (i.1 + 1) : ℚ) * (C.D i.1 : ℚ))

/-- Every Gram-Schmidt contribution is nonnegative. -/
theorem gsTerm_nonneg (x : Fin n → ℤ) (i : Fin n) : 0 ≤ gsTerm C x i := by
  have h1 : (0 : ℚ) < (C.D (i.1 + 1) : ℚ) := by
    exact_mod_cast bareiss_D_pos C (i.1 + 1) (by omega)
  have h0 : (0 : ℚ) < (C.D i.1 : ℚ) := by
    exact_mod_cast bareiss_D_pos C i.1 (by omega)
  exact div_nonneg (sq_nonneg _) (mul_pos h1 h0).le

/-- Inductive partial Gram-Schmidt decomposition after `m` Bareiss eliminations. -/
theorem bareiss_tail_quadForm_eq_gs_sum (x : Fin n → ℤ) :
    ∀ m : ℕ, m ≤ n →
      quadForm G x =
        (∑ i ∈ univ.filter (fun i : Fin n => i.1 < m), gsTerm C x i) +
        tailQuad (normMat C m) m (fun j => (x j : ℚ))
  | 0, _ => by
    have hpref : univ.filter (fun i : Fin n => i.1 < 0) = ∅ := by ext i; simp
    have htail : univ.filter (fun j : Fin n => 0 ≤ j.1) = univ := by ext j; simp
    rw [hpref, sum_empty, zero_add]
    simp only [quadForm, tailQuad, htail, normMat, C.init, C.D_zero, Int.cast_one, div_one]
  | m + 1, hm => by
    have hmn : m < n := by omega
    have ih := bareiss_tail_quadForm_eq_gs_sum x m (by omega)
    let p : Fin n := ⟨m, hmn⟩
    have hsym : ∀ j : Fin n, m < j.1 → normMat C m j p = normMat C m p j := fun j hj => by
      simp only [normMat]
      rw [bareiss_symm C m (by omega) j p (by omega) (le_refl m)]
    have hDm : (C.D m : ℚ) ≠ 0 := by
      exact_mod_cast (bareiss_D_pos C m (by omega)).ne'
    have hDm1 : (C.D (m + 1) : ℚ) ≠ 0 := by
      exact_mod_cast (bareiss_D_pos C (m + 1) (by omega)).ne'
    have hpiv_eq : normMat C m p p = (C.D (m + 1) : ℚ) / (C.D m : ℚ) := by
      simp only [normMat, p, ← C.diag m hmn]
    have hpiv_ne : normMat C m p p ≠ 0 := by rw [hpiv_eq]; exact div_ne_zero hDm1 hDm
    have hcs := schur_complete_square (normMat C m) m hmn (fun j => (x j : ℚ)) hsym hpiv_ne
    have hterm :
        (normMat C m p p * (x p : ℚ) +
          ∑ j ∈ univ.filter (fun j : Fin n => m < j.1), normMat C m p j * (x j : ℚ)) ^ 2 /
        normMat C m p p = gsTerm C x p := by
      have hnum : normMat C m p p * (x p : ℚ) +
          ∑ j ∈ univ.filter (fun j : Fin n => m < j.1), normMat C m p j * (x j : ℚ) =
          (gsNum C x p : ℚ) / (C.D m : ℚ) := by
        rw [hpiv_eq]
        simp only [normMat, gsNum, tailRow, p, Int.cast_add, Int.cast_mul, Int.cast_sum]
        have hsum_eq :
            ∑ j ∈ univ.filter (fun j : Fin n => m < j.1),
              (C.A m p j : ℚ) / (C.D m : ℚ) * (x j : ℚ) =
            (∑ j ∈ univ.filter (fun j : Fin n => m < j.1),
              (C.A m p j : ℚ) * (x j : ℚ)) / (C.D m : ℚ) := by
          rw [sum_div]
          exact sum_congr rfl fun j _ => by ring
        rw [hsum_eq]; field_simp [hDm]; rfl
      rw [hnum, hpiv_eq]
      simp only [gsTerm, p]
      field_simp [hDm, hDm1]
    have htail_eq :
        tailQuad (schurNext (normMat C m) m hmn) (m + 1) (fun j => (x j : ℚ)) =
        tailQuad (normMat C (m + 1)) (m + 1) (fun j => (x j : ℚ)) := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
      have hmj : m < j.1 := by have := (mem_filter.mp hj).2; omega
      have hmk : m < k.1 := by have := (mem_filter.mp hk).2; omega
      rw [bareiss_normMat_step C m hmn j k hmj hmk]
    have hpref : univ.filter (fun i : Fin n => i.1 < m + 1) =
        insert p (univ.filter (fun i : Fin n => i.1 < m)) := by
      ext i
      simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff, p]
      omega
    have hp_not : p ∉ univ.filter (fun i : Fin n => i.1 < m) := by simp [p]
    rw [ih, hcs, hterm, htail_eq, hpref, sum_insert hp_not]
    ring

/-- Full exact Gram-Schmidt decomposition of `quadForm G x` across all `n` coordinates. -/
theorem bareiss_quadForm_eq_gs_sum (x : Fin n → ℤ) :
    quadForm G x = ∑ i : Fin n, gsTerm C x i := by
  have h := bareiss_tail_quadForm_eq_gs_sum C x n (le_refl n)
  have hpref : univ.filter (fun i : Fin n => i.1 < n) = univ := by
    ext i; simp
  have htail : univ.filter (fun j : Fin n => n ≤ j.1) = ∅ := by
    ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
  rw [hpref] at h
  simp only [tailQuad, htail, sum_empty, add_zero] at h
  exact h

include C in
/-- A matrix admitting a positive-pivot `BareissCert` is positive definite on `ℤ^n`. -/
theorem bareiss_posDef (x : Fin n → ℤ) :
    quadForm G x = 0 ↔ ∀ i : Fin n, x i = 0 := by
  constructor
  · intro hzero
    rw [bareiss_quadForm_eq_gs_sum C x] at hzero
    have hall : ∀ i : Fin n, gsTerm C x i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun j _ => gsTerm_nonneg C x j)).mp hzero i (mem_univ i)
    have hdesc : ∀ d : ℕ, ∀ i : Fin n, n - 1 - d ≤ i.1 → x i = 0 := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have htail : tailRow C x i = 0 := by
          refine sum_eq_zero fun j hj => ?_
          have hlt := (mem_filter.mp hj).2
          omega
        have h1 : (0 : ℚ) < (C.D (i.1 + 1) : ℚ) := by
          exact_mod_cast bareiss_D_pos C (i.1 + 1) (by omega)
        have h0 : (0 : ℚ) < (C.D i.1 : ℚ) := by
          exact_mod_cast bareiss_D_pos C i.1 (by omega)
        have hnum0 : gsNum C x i = 0 := by
          have hsq : (gsNum C x i : ℚ) ^ 2 = 0 :=
            (div_eq_zero_iff.mp (hall i)).resolve_right (mul_pos h1 h0).ne'
          exact_mod_cast sq_eq_zero_iff.mp hsq
        simp only [gsNum, htail, add_zero] at hnum0
        exact (mul_eq_zero.mp hnum0).resolve_left (bareiss_D_pos C (i.1 + 1) (by omega)).ne'
      | succ d ih =>
        intro i hi
        have htail : tailRow C x i = 0 := by
          refine sum_eq_zero fun j hj => ?_
          have hlt := (mem_filter.mp hj).2
          rw [ih j (by omega), mul_zero]
        have h1 : (0 : ℚ) < (C.D (i.1 + 1) : ℚ) := by
          exact_mod_cast bareiss_D_pos C (i.1 + 1) (by omega)
        have h0 : (0 : ℚ) < (C.D i.1 : ℚ) := by
          exact_mod_cast bareiss_D_pos C i.1 (by omega)
        have hnum0 : gsNum C x i = 0 := by
          have hsq : (gsNum C x i : ℚ) ^ 2 = 0 :=
            (div_eq_zero_iff.mp (hall i)).resolve_right (mul_pos h1 h0).ne'
          exact_mod_cast sq_eq_zero_iff.mp hsq
        simp only [gsNum, htail, add_zero] at hnum0
        exact (mul_eq_zero.mp hnum0).resolve_left (bareiss_D_pos C (i.1 + 1) (by omega)).ne'
    intro i
    exact hdesc (n - 1) i (by omega)
  · intro hz
    simp [quadForm, hz]

/-- If `i` is the last nonzero coordinate of `x`, then `D (i + 1) / D i ≤ quadForm G x`. -/
theorem bareiss_gs_ratio_le_quadForm (x : Fin n → ℤ) (i : Fin n)
    (hxi : x i ≠ 0) (hlast : ∀ j : Fin n, i.1 < j.1 → x j = 0) :
    (C.D (i.1 + 1) : ℚ) / (C.D i.1 : ℚ) ≤ quadForm G x := by
  have htail : tailRow C x i = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [hlast j (mem_filter.mp hj).2, mul_zero]
  have h1 : (0 : ℚ) < (C.D (i.1 + 1) : ℚ) := by
    exact_mod_cast bareiss_D_pos C (i.1 + 1) (by omega)
  have h0 : (0 : ℚ) < (C.D i.1 : ℚ) := by
    exact_mod_cast bareiss_D_pos C i.1 (by omega)
  have hxi_sq : (1 : ℚ) ≤ (x i : ℚ) ^ 2 := by
    have h1z : (1 : ℤ) ≤ x i ^ 2 := by
      have habs : (1 : ℤ) ≤ |x i| := Int.one_le_abs hxi
      nlinarith [sq_abs (x i)]
    exact_mod_cast h1z
  have hterm_ge : (C.D (i.1 + 1) : ℚ) / (C.D i.1 : ℚ) ≤ gsTerm C x i := by
    simp only [gsTerm, gsNum, htail, add_zero]
    have heq : ((C.D (i.1 + 1) * x i : ℤ) : ℚ) ^ 2 / ((C.D (i.1 + 1) : ℚ) * (C.D i.1 : ℚ)) =
        (x i : ℚ) ^ 2 * ((C.D (i.1 + 1) : ℚ) / (C.D i.1 : ℚ)) := by
      push_cast; field_simp [h1.ne', h0.ne']
    rw [heq]
    nlinarith [div_pos h1 h0]
  rw [bareiss_quadForm_eq_gs_sum C x]
  exact hterm_ge.trans (single_le_sum (fun j _ => gsTerm_nonneg C x j) (mem_univ i))

/-- General floor-based separation criterion: if every squared Gram-Schmidt ratio satisfies
`F ≤ D (i + 1) / D i` and `quadForm G x < F`, then `x = 0`. -/
theorem bareiss_zero_of_gs_floor (F : ℤ)
    (hfloor : ∀ i : Fin n, F * C.D i.1 ≤ C.D (i.1 + 1))
    (x : Fin n → ℤ) (hlt : quadForm G x < (F : ℚ)) :
    ∀ i : Fin n, x i = 0 := by
  by_contra hne
  push Not at hne
  let S : Finset (Fin n) := univ.filter (fun i : Fin n => x i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let imax : Fin n := S.max' hS
  have hxi : x imax ≠ 0 := (mem_filter.mp (max'_mem S hS)).2
  have hlast : ∀ j : Fin n, imax.1 < j.1 → x j = 0 := by
    intro j hj
    by_contra hjne
    have hmem : j ∈ S := mem_filter.mpr ⟨mem_univ j, hjne⟩
    have hle : j ≤ imax := le_max' S j hmem
    omega
  have h0 : (0 : ℚ) < (C.D imax.1 : ℚ) := by
    exact_mod_cast bareiss_D_pos C imax.1 (by omega)
  have hF_le : (F : ℚ) ≤ (C.D (imax.1 + 1) : ℚ) / (C.D imax.1 : ℚ) := by
    rw [le_div_iff₀ h0]
    exact_mod_cast hfloor imax
  linarith [bareiss_gs_ratio_le_quadForm C x imax hxi hlast]

/-- Integer branch-and-bound scaled contribution floor
`⌊scale * (D_{i+1} * x_i + s_i)^2 / (D_{i+1} * D_i)⌋`. -/
def bnbStepContrib (scale : ℕ) (x : Fin n → ℤ) (i : Fin n) : ℕ :=
  scale * (gsNum C x i).natAbs ^ 2 / (C.D (i.1 + 1) * C.D i.1).toNat

/-- Floor-rounded contribution is a lower bound on `scale * gsTerm C x i`. -/
theorem bnbStepContrib_le_scaled_gsTerm (scale : ℕ) (x : Fin n → ℤ) (i : Fin n) :
    (bnbStepContrib C scale x i : ℚ) ≤ (scale : ℚ) * gsTerm C x i := by
  have h1 : 0 < C.D (i.1 + 1) := bareiss_D_pos C (i.1 + 1) (by omega)
  have h0 : 0 < C.D i.1 := bareiss_D_pos C i.1 (by omega)
  have hden_pos : 0 < C.D (i.1 + 1) * C.D i.1 := mul_pos h1 h0
  set den : ℕ := (C.D (i.1 + 1) * C.D i.1).toNat
  have hden_cast : (den : ℤ) = C.D (i.1 + 1) * C.D i.1 := Int.toNat_of_nonneg hden_pos.le
  have hden_q : (den : ℚ) = (C.D (i.1 + 1) : ℚ) * (C.D i.1 : ℚ) := by
    exact_mod_cast hden_cast
  have hden_qpos : (0 : ℚ) < (den : ℚ) := by
    rw [hden_q]; exact_mod_cast hden_pos
  have hnum_sq : ((gsNum C x i).natAbs ^ 2 : ℚ) = (gsNum C x i : ℚ) ^ 2 := by simp
  have hnat : bnbStepContrib C scale x i * den ≤ scale * (gsNum C x i).natAbs ^ 2 :=
    Nat.div_mul_le_self _ _
  have hq : (bnbStepContrib C scale x i : ℚ) * (den : ℚ) ≤
      (scale : ℚ) * (gsNum C x i : ℚ) ^ 2 := by
    rw [← hnum_sq]; exact_mod_cast hnat
  simp only [gsTerm, ← hden_q]
  rw [mul_div_assoc', le_div_iff₀ hden_qpos]
  exact hq

/-- Integer pruning interval bound: if `scale * gsTerm C x i ≤ R`, then
`|D_{i+1} * x_i + s_i| ≤ ⌊√(R * (D_{i+1} * D_i) / scale)⌋`. -/
theorem bnb_abs_bound {scale R : ℕ} (hscale : 0 < scale) (x : Fin n → ℤ) (i : Fin n)
    (hR : (scale : ℚ) * gsTerm C x i ≤ (R : ℚ)) :
    (gsNum C x i).natAbs ≤
      Nat.sqrt (R * (C.D (i.1 + 1) * C.D i.1).toNat / scale) := by
  have h1 : 0 < C.D (i.1 + 1) := bareiss_D_pos C (i.1 + 1) (by omega)
  have h0 : 0 < C.D i.1 := bareiss_D_pos C i.1 (by omega)
  have hden_pos : 0 < C.D (i.1 + 1) * C.D i.1 := mul_pos h1 h0
  set den : ℕ := (C.D (i.1 + 1) * C.D i.1).toNat
  have hden_q : (den : ℚ) = (C.D (i.1 + 1) : ℚ) * (C.D i.1 : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hden_pos.le
  have hden_qpos : (0 : ℚ) < (den : ℚ) := by
    rw [hden_q]; exact_mod_cast hden_pos
  have hnum_sq : ((gsNum C x i).natAbs ^ 2 : ℚ) = (gsNum C x i : ℚ) ^ 2 := by simp
  have hq : (scale : ℚ) * ((gsNum C x i).natAbs ^ 2 : ℚ) ≤ (R : ℚ) * (den : ℚ) := by
    rw [hnum_sq]
    have hmul : (scale : ℚ) * (gsNum C x i : ℚ) ^ 2 / (den : ℚ) ≤ (R : ℚ) := by
      simpa only [gsTerm, ← hden_q, mul_div_assoc'] using hR
    exact (div_le_iff₀ hden_qpos).mp hmul
  have hnat : (gsNum C x i).natAbs ^ 2 * scale ≤ R * den := by
    have : scale * (gsNum C x i).natAbs ^ 2 ≤ R * den := by exact_mod_cast hq
    linarith
  have hdiv : (gsNum C x i).natAbs ^ 2 ≤ R * den / scale :=
    (Nat.le_div_iff_mul_le hscale).mpr hnat
  exact Nat.le_sqrt.mpr (by simpa [sq] using hdiv)

/-- Contrapositive pruning safety: exceeding the integer square-root bound strictly violates
`scale * gsTerm C x i ≤ R`. -/
theorem bnb_prune_safe {scale R : ℕ} (hscale : 0 < scale) (x : Fin n → ℤ) (i : Fin n)
    (hgt : Nat.sqrt (R * (C.D (i.1 + 1) * C.D i.1).toNat / scale) < (gsNum C x i).natAbs) :
    (R : ℚ) < (scale : ℚ) * gsTerm C x i := by
  by_contra hle
  push Not at hle
  exact Nat.not_lt_of_ge (bnb_abs_bound C hscale x i hle) hgt

/-- Descending remaining allowance `R` after `d` branch-and-bound assignments from `n - 1`. -/
def bnbRem (scale bound : ℕ) (x : Fin n → ℤ) : ℕ → ℕ
  | 0 => scale * bound
  | d + 1 =>
    if hd : d < n then
      bnbRem scale bound x d - bnbStepContrib C scale x ⟨n - 1 - d, by omega⟩
    else
      bnbRem scale bound x d

/-- Inductive upper-bound invariant: `bnbRem` always dominates the scaled prefix sum. -/
theorem bnb_prefix_le_rem {scale bound : ℕ} (x : Fin n → ℤ)
    (hquad : quadForm G x ≤ (bound : ℚ)) :
    ∀ d : ℕ, d ≤ n →
      (scale : ℚ) *
        (∑ j ∈ univ.filter (fun j : Fin n => j.1 < n - d), gsTerm C x j) ≤
      (bnbRem C scale bound x d : ℚ)
  | 0, _ => by
    have hpref : univ.filter (fun j : Fin n => j.1 < n - 0) = univ := by
      ext j; simp
    rw [hpref, bnbRem, ← bareiss_quadForm_eq_gs_sum C x]
    push_cast
    exact mul_le_mul_of_nonneg_left hquad (Nat.cast_nonneg scale)
  | d + 1, hd => by
    have hdn : d < n := by omega
    have ih := bnb_prefix_le_rem (scale := scale) x hquad d (by omega)
    let i : Fin n := ⟨n - 1 - d, by omega⟩
    have hsplit : univ.filter (fun j : Fin n => j.1 < n - d) =
        insert i (univ.filter (fun j : Fin n => j.1 < n - (d + 1))) := by
      ext j
      simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff, i]
      omega
    have hi_not : i ∉ univ.filter (fun j : Fin n => j.1 < n - (d + 1)) := by
      simp only [mem_filter, mem_univ, true_and, i]; omega
    rw [hsplit, sum_insert hi_not, mul_add] at ih
    have hcont := bnbStepContrib_le_scaled_gsTerm C scale x i
    have hpref_nn : (0 : ℚ) ≤ (scale : ℚ) *
        (∑ j ∈ univ.filter (fun j : Fin n => j.1 < n - (d + 1)), gsTerm C x j) :=
      mul_nonneg (Nat.cast_nonneg scale) (sum_nonneg fun j _ => gsTerm_nonneg C x j)
    have hcont_le : bnbStepContrib C scale x i ≤ bnbRem C scale bound x d := by
      exact_mod_cast (by linarith : (bnbStepContrib C scale x i : ℚ) ≤
        (bnbRem C scale bound x d : ℚ))
    simp only [bnbRem, hdn, dite_true]
    rw [Nat.cast_sub hcont_le]
    linarith

/-- Full branch-and-bound soundness: every eligible vector `quadForm G x ≤ bound` stays inside
every step's integer square-root bound and never underflows the remaining allowance `R`. -/
theorem bnb_soundness {scale bound : ℕ} (hscale : 0 < scale) (x : Fin n → ℤ)
    (hquad : quadForm G x ≤ (bound : ℚ)) (i : Fin n) :
    let d := n - 1 - i.1
    let R := bnbRem C scale bound x d
    bnbStepContrib C scale x i ≤ R ∧
    (gsNum C x i).natAbs ≤ Nat.sqrt (R * (C.D (i.1 + 1) * C.D i.1).toNat / scale) := by
  intro d R
  have hd : d ≤ n := by omega
  have hpref := bnb_prefix_le_rem (scale := scale) C x hquad d hd
  have hmem : i ∈ univ.filter (fun j : Fin n => j.1 < n - d) := by
    simp only [mem_filter, mem_univ, true_and, d]; omega
  have hterm : (scale : ℚ) * gsTerm C x i ≤ (R : ℚ) := by
    have hsingle : gsTerm C x i ≤
        ∑ j ∈ univ.filter (fun j : Fin n => j.1 < n - d), gsTerm C x j :=
      single_le_sum (fun j _ => gsTerm_nonneg C x j) hmem
    exact (mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg scale)).trans hpref
  have hcont_le : bnbStepContrib C scale x i ≤ R := by
    exact_mod_cast (bnbStepContrib_le_scaled_gsTerm C scale x i).trans hterm
  exact ⟨hcont_le, bnb_abs_bound C hscale x i hterm⟩

end CertificateProps

/-- Box squared-norm bound: `|v_j| ≤ B` for all `j : Fin n` implies `∑ v_j^2 ≤ n * B^2`. -/
theorem sum_sq_le_of_abs_le {n : ℕ} (v : Fin n → ℤ) (B : ℤ)
    (hB : ∀ j : Fin n, |v j| ≤ B) :
    ∑ j : Fin n, v j ^ 2 ≤ (n : ℤ) * B ^ 2 := by
  have hterm : ∀ j ∈ (univ : Finset (Fin n)), v j ^ 2 ≤ B ^ 2 := fun j _ => by
    have h1 := hB j
    have h2 : 0 ≤ |v j| := abs_nonneg (v j)
    nlinarith [sq_abs (v j)]
  calc ∑ j : Fin n, v j ^ 2
      ≤ ∑ _j : Fin n, B ^ 2 := sum_le_sum hterm
    _ = (n : ℤ) * B ^ 2 := by simp

/-- BLS dimension-31 separation corollary: if every squared Gram-Schmidt ratio has floor
`≥ 4009` and `x` represents a vector `v` in the box `‖v‖_∞ ≤ 4` (so `‖v‖₂² ≤ 31 * 16 = 496`),
then `x = 0`. -/
theorem dim31_bls_zero_of_floor {G : Fin 31 → Fin 31 → ℤ} (C : BareissCert G)
    (hfloor : ∀ i : Fin 31, (4009 : ℤ) * C.D i.1 ≤ C.D (i.1 + 1))
    (x v : Fin 31 → ℤ)
    (hnorm : quadForm G x = ∑ j : Fin 31, (v j : ℚ) ^ 2)
    (hbox : ∀ j : Fin 31, |v j| ≤ 4) :
    ∀ i : Fin 31, x i = 0 := by
  refine bareiss_zero_of_gs_floor C 4009 hfloor x ?_
  have hsum : ∑ j : Fin 31, v j ^ 2 ≤ 496 := by
    simpa using sum_sq_le_of_abs_le v 4 hbox
  have hsum_q : quadForm G x ≤ (496 : ℚ) := by
    rw [hnorm]; exact_mod_cast hsum
  norm_num; linarith

/-- Cross-profile box bound for dimension 63: differences `δ = d₁ - d₂` of two vectors with
`‖d₁‖₁, ‖d₂‖₁ ≤ 10` and `‖δ‖_∞ ≤ 4` satisfy `∑ δ_j^2 ≤ 80`. -/
theorem delta_l2_sq_le_80 {n : ℕ} (d₁ d₂ : Fin n → ℤ)
    (h1 : ∑ j : Fin n, |d₁ j| ≤ 10)
    (h2 : ∑ j : Fin n, |d₂ j| ≤ 10)
    (hinf : ∀ j : Fin n, |d₁ j - d₂ j| ≤ 4) :
    ∑ j : Fin n, (d₁ j - d₂ j) ^ 2 ≤ 80 := by
  have hstep : ∑ j : Fin n, (d₁ j - d₂ j) ^ 2 ≤ 4 * ∑ j : Fin n, |d₁ j - d₂ j| := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hj := hinf j
    have ha := abs_nonneg (d₁ j - d₂ j)
    nlinarith [sq_abs (d₁ j - d₂ j)]
  have htri : ∑ j : Fin n, |d₁ j - d₂ j| ≤ (∑ j : Fin n, |d₁ j|) + ∑ j : Fin n, |d₂ j| := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => abs_sub (d₁ j) (d₂ j)
  linarith

end ProximityGap.BareissGramSchmidt
