/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# BLS12-381 cutoff structure for order-256 Laurent locators

Standalone Mathlib-only formalization of the algebraic, combinatorial, and norm-threshold lemmas in
`docs/research/proximity-gap/bls-laurent-256.md` (lines `1–165`):

1. **`bls_laurent_attainment_and_budget`:** exact checks for the BLS12-381 cutoff:
   `n - 34 * h + 1 = 931135489`,
   `(255.choose 33 + 255) / 256 = 1345286033375195479436072851227590347643 > 2 ^ 128`,
   and `52572157437349170201508822962495789718 < ⌊P_BLS / 2 ^ 128⌋ / 2`.
2. **`laurent_deg_restriction_dichotomy`:** for `k = 32 * h`, `λ < k`,
   `r = (k - λ + h - 1) / h`, and `0 ≤ a ≤ m`: `1 ≤ r ≤ 32`, and either
   `m ≥ r + 2` (fixing either top two coefficients when `a ≤ 1` or bottom two when `a ≥ 2`) or
   `m ≤ r + 1 ≤ 33 ∧ m * h + λ < 34 * h` (forcing an extra hit outside `T` and zeros of `H`).
3. **`extra_site_coset_eq`:** algebraic recovery `c * L_T(y) = P(y) - y^a * (w - F) / H` and
   uniqueness of `c` whenever the right-hand side is nonzero.
4. **`laurent_norm_thresholds`:** exact cyclotomic norm comparisons
   `156 ^ 32 < P_BLS`, `512 ^ 64 < P_BLS ^ 4`, and `256 ^ 32 < P_BLS ^ 2`.
5. **`signed_diff_l2_le_four_m`, `fold_diff_l2_le_512`, `fold_diff_l2_le_256`:** squared `ℓ²`
   norm caps for pair differences (`4 * m` for `m ≤ 39`, `512` for `128`-fold, `256` for
   `64`-fold).
6. **`interval_has_four_odd_two_even`:** for `m ≥ 40` and any `a : ℤ`, the integer interval
   `Icc (1 - a) (m - 32 - a)` contains at least `4` odd integers and at least `2` integers
   congruent to `2` modulo `4`.
7. **`laurentC` & `laurentC_34_eq`:** exact binomial-sum upper bound `C_m` for fixed-sum supports
   (`m ≤ 39`) and exact kernel check `laurentC 34 = 38485604673039884875767150`.

Note: Standalone structural and arithmetic lemmas. They do not formalize the cyclotomic
Smith-normal-form divisibility theorem, the exact verifier script `bls_laurent_256.py` /
`bls_laurent_256.json` log tables, the extra-site BLS exclusion certificate yielding `(1)`, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.BlsLaurent256

open Finset
open scoped BigOperators

/-- BLS12-381 scalar field modulus. -/
def blsPrime : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

/-- Exact arithmetic checks for the order-256 Laurent cutoff and size-33 attainment family. -/
theorem bls_laurent_attainment_and_budget :
    let h : ℕ := 2 ^ 22
    let n : ℕ := 2 ^ 30
    let B : ℕ := blsPrime / 2 ^ 128
    let bound : ℕ := 52572157437349170201508822962495789718
    let attain : ℕ := (Nat.choose 255 33 + 255) / 256
    n - 34 * h + 1 = 931135489 ∧
    34 * h = 142606336 ∧
    attain = 1345286033375195479436072851227590347643 ∧
    2 ^ 128 < attain ∧
    bound < B / 2 := by
  simp only [blsPrime]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

/-- Coefficient-vs-extra-site dichotomy for `k = 32 * h`, `λ < k`, and
`r = ⌈(k - λ) / h⌉`. -/
theorem laurent_deg_restriction_dichotomy {h lam a m : ℕ}
    (hh : 0 < h) (hlam : lam < 32 * h) :
    let r := (32 * h - lam + h - 1) / h
    1 ≤ r ∧ r ≤ 32 ∧
    (r + 2 ≤ m ∧ ((a ≤ 1 → a + r - 1 ≤ m - 2) ∧ (2 ≤ a → 1 < a)) ∨
      (m ≤ r + 1 ∧ m ≤ 33 ∧ m * h + lam < 34 * h)) := by
  intro r
  have hr_ge : 1 ≤ r := by
    have hnum : h ≤ 32 * h - lam + h - 1 := by omega
    exact (Nat.le_div_iff_mul_le hh).mpr (by omega)
  have hr_le : r ≤ 32 := by
    have hlt : 32 * h - lam + h - 1 < 33 * h := by omega
    have hdiv : (32 * h - lam + h - 1) / h < 33 :=
      (Nat.div_lt_iff_lt_mul hh).mpr hlt
    omega
  refine ⟨hr_ge, hr_le, ?_⟩
  by_cases hm : r + 2 ≤ m
  · left
    exact ⟨hm, fun _ => by omega, fun ha => by omega⟩
  · right
    have hm_le : m ≤ r + 1 := by omega
    have hm_33 : m ≤ 33 := by omega
    have hmul : (r - 1) * h < 32 * h - lam := by
      have hdm := Nat.div_mul_le_self (32 * h - lam + h - 1) h
      have hle : r * h ≤ 32 * h - lam + h - 1 := hdm
      have heq : (r - 1) * h + h = r * h := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
      omega
    have hmh : m * h + lam < 34 * h := by
      have h1 : m * h ≤ (r + 1) * h := Nat.mul_le_mul_right h hm_le
      have h2 : (r + 1) * h = (r - 1) * h + 2 * h := by
        zify [hr_ge]; ring
      omega
    exact ⟨hm_le, hm_33, hmh⟩

/-- Extra-site equation `(2)`: when `w = F + H * Q`, `H ≠ 0`, and `y^a * Q = P - c * L`,
`c * L = P - y^a * (w - F) / H`, and `c` is uniquely determined whenever `c * L ≠ 0`. -/
theorem extra_site_coset_eq {K : Type*} [Field K]
    (w F H Q P y c L : K) (a : ℕ)
    (hH : H ≠ 0)
    (hw : w = F + H * Q)
    (hQ : y ^ a * Q = P - c * L) :
    c * L = P - y ^ a * (w - F) / H ∧
    ∀ c' : K, c' * L = P - y ^ a * (w - F) / H → L ≠ 0 → c' = c := by
  have hQ_eq : Q = (w - F) / H := by
    rw [eq_div_iff hH]
    linear_combination -hw
  have hmain : c * L = P - y ^ a * (w - F) / H := by
    have hmul : y ^ a * ((w - F) / H) = P - c * L := by rwa [← hQ_eq]
    rw [← mul_div_assoc] at hmul
    linear_combination hmul
  refine ⟨hmain, fun c' hc' hL => ?_⟩
  have heq : c' * L = c * L := hc'.trans hmain.symm
  exact mul_right_cancel₀ hL heq

/-- Exact cyclotomic norm thresholds ensuring rigidity at BLS12-381:
`156 ^ 32 < blsPrime`, `512 ^ 64 < blsPrime ^ 4`, and `256 ^ 32 < blsPrime ^ 2`. -/
theorem laurent_norm_thresholds :
    156 ^ 32 < blsPrime ∧
    512 ^ 64 < blsPrime ^ 4 ∧
    256 ^ 32 < blsPrime ^ 2 := by
  simp only [blsPrime]
  norm_num

/-- Squared `ℓ²` norm cap for the signed difference of two size-`m` subsets (`≤ 4 * m`):
if `∀ i ∈ S, |u i| ≤ 2` and `∑ i ∈ S, |u i| ≤ 2 * m`, then `∑ i ∈ S, u i ^ 2 ≤ 4 * m`. -/
theorem signed_diff_l2_le_four_m {α : Type*} (S : Finset α) (u : α → ℤ) (m : ℕ)
    (hinf : ∀ i ∈ S, |u i| ≤ 2) (hl1 : ∑ i ∈ S, |u i| ≤ 2 * (m : ℤ)) :
    ∑ i ∈ S, u i ^ 2 ≤ 4 * (m : ℤ) := by
  have hstep : ∑ i ∈ S, u i ^ 2 ≤ 2 * ∑ i ∈ S, |u i| := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    nlinarith [hinf i hi, sq_abs (u i), abs_nonneg (u i)]
  linarith

/-- Folded difference squared norm over `128` coordinates with entries in `[-2, 2]` is `≤ 512`. -/
theorem fold_diff_l2_le_512 (u : Fin 128 → ℤ) (hu : ∀ i : Fin 128, |u i| ≤ 2) :
    ∑ i : Fin 128, u i ^ 2 ≤ 512 := by
  have h : ∑ i : Fin 128, u i ^ 2 ≤ ∑ _i : Fin 128, (4 : ℤ) :=
    sum_le_sum fun i _ => by nlinarith [hu i, sq_abs (u i), abs_nonneg (u i)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  omega

/-- Folded difference squared norm over `64` coordinates with entries in `[-2, 2]` is `≤ 256`. -/
theorem fold_diff_l2_le_256 (u : Fin 64 → ℤ) (hu : ∀ i : Fin 64, |u i| ≤ 2) :
    ∑ i : Fin 64, u i ^ 2 ≤ 256 := by
  have h : ∑ i : Fin 64, u i ^ 2 ≤ ∑ _i : Fin 64, (4 : ℤ) :=
    sum_le_sum fun i _ => by nlinarith [hu i, sq_abs (u i), abs_nonneg (u i)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  omega

/-- Any integer interval `Icc (1 - a) (m - 32 - a)` with `m ≥ 40` contains at least `4` odd
integers and at least `2` integers congruent to `2` modulo `4`. -/
theorem interval_has_four_odd_two_even {m : ℕ} (hm : 40 ≤ m) (a : ℤ) :
    let I : Finset ℤ := Icc (1 - a) ((m : ℤ) - 32 - a)
    4 ≤ (I.filter (fun j => j % 2 = 1)).card ∧
    2 ≤ (I.filter (fun j => j % 4 = 2)).card := by
  intro I
  have hodd_card : 4 ≤ (I.filter (fun j => j % 2 = 1)).card := by
    let p0 : ℤ := if (1 - a) % 2 = 1 then 1 - a else 2 - a
    let O : Finset ℤ := {p0, p0 + 2, p0 + 4, p0 + 6}
    have hO_sub : O ⊆ I.filter (fun j => j % 2 = 1) := by
      intro z hz
      simp only [O, mem_insert, mem_singleton] at hz
      simp only [mem_filter, I, mem_Icc]
      rcases hz with rfl | rfl | rfl | rfl <;>
        (dsimp only [p0]; split_ifs <;> omega)
    have hO_card : O.card = 4 := by
      simp only [O]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      all_goals simp
    exact hO_card ▸ card_le_card hO_sub
  have heven_card : 2 ≤ (I.filter (fun j => j % 4 = 2)).card := by
    let q0 : ℤ := 1 - a + (2 - (1 - a) % 4) % 4
    let E : Finset ℤ := {q0, q0 + 4}
    have hE_sub : E ⊆ I.filter (fun j => j % 4 = 2) := by
      intro z hz
      simp only [E, mem_insert, mem_singleton] at hz
      simp only [mem_filter, I, mem_Icc]
      rcases hz with rfl | rfl <;> (dsimp only [q0]; omega)
    have hE_card : E.card = 2 := by
      simp only [E]
      rw [card_insert_of_notMem, card_singleton]
      simp
    exact hE_card ▸ card_le_card hE_sub
  exact ⟨hodd_card, heven_card⟩

/-- Fixed-sum support upper bound `C_m` for `m ≤ 39` (`bls-laurent-256.md`, lines `127–132`). -/
def laurentC (m : ℕ) : ℕ :=
  ∑ w ∈ (range (m + 1)).filter (fun w => w % 2 = m % 2),
    Nat.choose (128 - w) ((m - w) / 2) *
      ∑ i ∈ range (w + 1),
        min (2 ^ i * Nat.choose 64 i) (2 ^ (w - i) * Nat.choose 64 (w - i))

/-- Fast tail-recursive binomial coefficient equal to `Nat.choose`. -/
def chooseFast (n k : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ → ℕ
    | 0, _, acc => acc
    | j + 1, cur, acc => go j (cur - 1) (acc * cur)
  go k n 1 / Nat.factorial k

private lemma chooseFast_go_eq : ∀ (k n acc : ℕ),
    chooseFast.go k n acc = acc * n.descFactorial k
  | 0, _, acc => by simp [chooseFast.go]
  | j + 1, 0, acc => by
    rw [chooseFast.go, show 0 - 1 = 0 by omega, mul_zero,
      chooseFast_go_eq j 0 0, zero_mul, Nat.descFactorial_succ]
    simp
  | j + 1, n + 1, acc => by
    rw [chooseFast.go, Nat.add_sub_cancel, chooseFast_go_eq j n (acc * (n + 1)),
      Nat.succ_descFactorial_succ, mul_assoc]

private lemma chooseFast_eq_choose (n k : ℕ) : chooseFast n k = Nat.choose n k := by
  rw [chooseFast, chooseFast_go_eq, one_mul, Nat.choose_eq_descFactorial_div_factorial]

/-- Exact value `C_34 = 38485604673039884875767150` from `bls-laurent-256.md:133`. -/
theorem laurentC_34_eq : laurentC 34 = 38485604673039884875767150 := by
  have hrew : laurentC 34 =
      ∑ w ∈ (range 35).filter (fun w => w % 2 = 0),
        chooseFast (128 - w) ((34 - w) / 2) *
          ∑ i ∈ range (w + 1),
            min (2 ^ i * chooseFast 64 i) (2 ^ (w - i) * chooseFast 64 (w - i)) := by
    simp only [laurentC, chooseFast_eq_choose]
  rw [hrew]
  decide

end ProximityGap.BlsLaurent256
