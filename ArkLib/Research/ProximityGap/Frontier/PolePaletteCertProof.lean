/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import ArkLib.Research.ProximityGap.Frontier.PolePaletteCertData
import ArkLib.Research.ProximityGap.Frontier.PolePaletteTree

/-!
# Soundness of the uniform-base (`BASE = 2^136`) tree-DP certificate (`rmax = 4`)

Zero `TRUNC`, zero `repackR`, zero `sorry`, zero `native_decide`.
Proves:
1. Exact carry-free polynomial encoding for `mergeFast` and `rootPop`;
2. Completeness of `trans0..4` via pigeonhole (`strictSortedKeys` + `countValidTriples`);
3. Exact `Sel k` counts `selCount` represented by `getTab0..5`, exact `DVec k` fiber counts
   represented by `getFreq0..5`, and exact root counts represented by `top256`/`top255`/`topBLS`;
4. Concrete `Finset (DVec 6)` + `Finset FullSel` bundles for all three field cutoffs:
   - `256`: `ds.card = 70,639`, `goodSels.card > 256 * (2^128 - 1)` → `524,287,972`
   - `255`: `ds.card = 18,491`, `goodSels.card > 256 * (2^127 - 1)` → `524,287,888`
   - `BLS`: `ds.card = 15,995`, `goodSels.card > 256 * B_BLS`       → `524,287,870`
-/

namespace ProximityGap.PolePaletteCertProof

open Finset ProximityGap.PolePaletteCert ProximityGap.PolePaletteTree
open scoped BigOperators

set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

/-! ## 1. Carry-free base-`BASE` polynomial encoding (no truncation!) -/

/-- `p` encodes `f : ℕ → ℕ` in base `BASE` supported on `0..MAXS` with every coefficient `< BASE`. -/
def encodes (p : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ s ≤ MAXS, f s < BASE) ∧ (∀ s, MAXS < s → f s = 0) ∧
    p = ∑ s ∈ range (MAXS + 1), f s * BASE ^ s

private theorem hBASE_pos : 0 < BASE := by decide
private theorem hBASE_gt1 : 1 < BASE := by decide
private theorem hMAXS : MAXS = 130 := rfl
private theorem hMAXS4 : MAXS4 = 59 := rfl

private theorem sum_pow_lt {B n : ℕ} (_hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ s < n, f s < B) :
    (∑ s ∈ range n, f s * B ^ s) < B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := ih (fun s hs => hf s (Nat.lt_succ_of_lt hs))
    have h2 : f n + 1 ≤ B := hf n (Nat.lt_succ_self n)
    calc (∑ s ∈ range n, f s * B ^ s) + f n * B ^ n
        < B ^ n + f n * B ^ n := Nat.add_lt_add_right h1 _
      _ = (f n + 1) * B ^ n := by ring
      _ ≤ B * B ^ n := Nat.mul_le_mul_right _ h2
      _ = B ^ n * B := mul_comm _ _

private theorem div_mod_sum_pow {B n : ℕ} (hB : 0 < B) (f : ℕ → ℕ)
    (hf : ∀ s < n, f s < B) :
    ∀ s < n, ((∑ i ∈ range n, f i * B ^ i) / B ^ s) % B = f s := by
  induction n generalizing f with
  | zero => intro s hs; omega
  | succ n ih =>
    intro s hs
    have hsplit : ∑ i ∈ range (n + 1), f i * B ^ i =
        f 0 + B * ∑ i ∈ range n, f (i + 1) * B ^ i := by
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, mul_one, pow_succ']
      rw [add_comm]
      congr 1; apply sum_congr rfl; intro i _; ring
    rw [hsplit]
    cases s with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (Nat.zero_lt_succ n))]
    | succ s =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (f 0 + B * ∑ i ∈ range n, f (i + 1) * B ^ i) / B =
          ∑ i ∈ range n, f (i + 1) * B ^ i := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0 (Nat.zero_lt_succ n)), zero_add]
      rw [hdiv]
      exact ih (fun i => f (i + 1)) (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)) s
        (Nat.lt_of_succ_lt_succ hs)

theorem encodes_coeff {p : ℕ} {f : ℕ → ℕ} (h : encodes p f) {s : ℕ} (hs : s ≤ MAXS) :
    (p / BASE ^ s) % BASE = f s := by
  rw [h.2.2]
  exact div_mod_sum_pow hBASE_pos f (fun i hi => h.1 i (by omega)) s (by omega)

theorem encodes_zero : encodes 0 (fun _ => 0) :=
  ⟨fun _ _ => hBASE_pos, fun _ _ => rfl, by simp⟩

theorem encodes_one : encodes 1 (fun s => if s = 0 then 1 else 0) := by
  refine ⟨fun s _ => by dsimp only; split_ifs <;> first | exact hBASE_gt1 | exact hBASE_pos,
    fun s hs => by dsimp only; rw [if_neg (by omega)], ?_⟩
  rw [sum_range_succ']; simp

theorem encodes_add {p q : ℕ} {f g : ℕ → ℕ} (hp : encodes p f) (hq : encodes q g)
    (hsum : ∀ s ≤ MAXS, f s + g s < BASE) :
    encodes (p + q) (fun s => f s + g s) := by
  refine ⟨hsum, fun s hs => by dsimp only; rw [hp.2.1 s hs, hq.2.1 s hs], ?_⟩
  rw [hp.2.2, hq.2.2, ← sum_add_distrib]
  apply sum_congr rfl; intro s _; ring

theorem encodes_scale {p m : ℕ} {f : ℕ → ℕ} (hp : encodes p f)
    (hm : ∀ s ≤ MAXS, m * f s < BASE) :
    encodes (m * p) (fun s => m * f s) := by
  refine ⟨hm, fun s hs => by dsimp only; rw [hp.2.1 s hs, mul_zero], ?_⟩
  rw [hp.2.2, mul_sum]
  apply sum_congr rfl; intro s _; ring

private theorem nat_eq_sum_digits (B n : ℕ) (hB : 0 < B) :
    ∀ q, q < B ^ n → q = ∑ s ∈ range n, ((q / B ^ s) % B) * B ^ s := by
  induction n with
  | zero => intro q hq; simp only [pow_zero, Nat.lt_one_iff] at hq; simp [hq]
  | succ n ih =>
    intro q hq
    rw [sum_range_succ']
    have hq' : q / B < B ^ n := (Nat.div_lt_iff_lt_mul hB).mpr (by rwa [← pow_succ])
    have hrec := ih (q / B) hq'
    have hrew : ∑ s ∈ range n, (q / B ^ (s + 1) % B) * B ^ (s + 1) =
        B * ∑ s ∈ range n, (q / B / B ^ s % B) * B ^ s := by
      rw [mul_sum]
      apply sum_congr rfl; intro s _
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [hrew, ← hrec, pow_zero, Nat.div_one, mul_one, add_comm]
    exact (Nat.mod_add_div q B).symm

private theorem encodes_of_lt_gen (B m1 m2 p : ℕ) (hB : 0 < B) (hm : m1 ≤ m2)
    (hp : p < B ^ (m1 + 1)) :
    (∀ s ≤ m2, (if s ≤ m1 then (p / B ^ s) % B else 0) < B) ∧
    (∀ s, m2 < s → (if s ≤ m1 then (p / B ^ s) % B else 0) = 0) ∧
    p = ∑ s ∈ range (m2 + 1), (if s ≤ m1 then (p / B ^ s) % B else 0) * B ^ s := by
  refine ⟨fun s _ => by split_ifs; exact Nat.mod_lt _ hB; exact hB,
    fun s hs => if_neg (by omega), ?_⟩
  calc p = ∑ s ∈ range (m1 + 1), ((p / B ^ s) % B) * B ^ s := nat_eq_sum_digits B (m1 + 1) hB p hp
    _ = ∑ s ∈ range (m1 + 1), (if s ≤ m1 then (p / B ^ s) % B else 0) * B ^ s :=
          sum_congr rfl fun s hs => by rw [mem_range] at hs; rw [if_pos (by omega)]
    _ = ∑ s ∈ range (m2 + 1), (if s ≤ m1 then (p / B ^ s) % B else 0) * B ^ s :=
          sum_subset (range_mono (by omega : m1 + 1 ≤ m2 + 1)) fun s _ hs => by
            rw [mem_range] at hs; rw [if_neg (by omega), zero_mul]

theorem encodes_of_lt4 {p : ℕ} (hp : p < TRUNC4) :
    encodes p (fun s => if s ≤ MAXS4 then coeff p s else 0) :=
  encodes_of_lt_gen BASE MAXS4 MAXS p hBASE_pos (by rw [hMAXS4, hMAXS]; omega) hp

/-- Exact convolution of two functions. -/
def conv (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range (k + 1), f i * g (k - i)

private theorem conv_le_mul_sum_gen (M : ℕ) (f g : ℕ → ℕ) (k : ℕ)
    (hf : ∀ s, M < s → f s = 0) (hg : ∀ s, M < s → g s = 0) :
    conv f g k ≤ (∑ i ∈ range (M + 1), f i) * (∑ j ∈ range (M + 1), g j) := by
  unfold conv
  calc ∑ i ∈ range (k + 1), f i * g (k - i)
      ≤ ∑ i ∈ range (k + 1), f i * (∑ j ∈ range (M + 1), g j) := by
          apply sum_le_sum; intro i _
          by_cases h : k - i ≤ M
          · exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))
          · rw [hg (k - i) (by omega), mul_zero]; exact Nat.zero_le _
    _ = (∑ i ∈ range (k + 1), f i) * (∑ j ∈ range (M + 1), g j) := by rw [← sum_mul]
    _ ≤ (∑ i ∈ range (M + 1), f i) * (∑ j ∈ range (M + 1), g j) := by
          apply Nat.mul_le_mul_right
          by_cases hk : k ≤ M
          · exact sum_le_sum_of_subset (range_mono (by omega))
          · exact le_of_eq (sum_subset (range_mono (by omega)) fun i _ hi => by
              rw [mem_range] at hi; exact hf i (by omega)).symm

theorem conv_le_mul_sum (f g : ℕ → ℕ) (k : ℕ)
    (hf : ∀ s, MAXS < s → f s = 0) (hg : ∀ s, MAXS < s → g s = 0) :
    conv f g k ≤ (∑ i ∈ range (MAXS + 1), f i) * (∑ j ∈ range (MAXS + 1), g j) :=
  conv_le_mul_sum_gen MAXS f g k hf hg

private theorem conv_eq_zero_of_gt {f g : ℕ → ℕ} {d1 d2 k : ℕ}
    (hf : ∀ s, d1 < s → f s = 0) (hg : ∀ s, d2 < s → g s = 0) (hk : d1 + d2 < k) :
    conv f g k = 0 := by
  apply sum_eq_zero; intro i _
  by_cases hi : d1 < i
  · rw [hf i hi, zero_mul]
  · rw [hg (k - i) (by omega), mul_zero]

private theorem mul_eq_sum_conv_gen (B M lp rp : ℕ) (fl fr : ℕ → ℕ) (d1 d2 : ℕ)
    (hl : lp = ∑ s ∈ range (M + 1), fl s * B ^ s)
    (hr : rp = ∑ s ∈ range (M + 1), fr s * B ^ s)
    (hsuppL : ∀ s, d1 < s → fl s = 0) (hsuppR : ∀ s, d2 < s → fr s = 0)
    (hd : d1 + d2 ≤ M) :
    lp * rp = ∑ k ∈ range (M + 1), conv fl fr k * B ^ k := by
  rw [hl, hr, sum_mul_sum, ← Finset.sum_product']
  have h1 : ∀ p ∈ range (M + 1) ×ˢ range (M + 1),
      fl p.1 * B ^ p.1 * (fr p.2 * B ^ p.2) =
        ∑ k ∈ range (M + 1), (if p.1 + p.2 = k then fl p.1 * fr p.2 else 0) * B ^ k := by
    intro ⟨i, j⟩ _
    by_cases hij : i + j ≤ M
    · rw [sum_eq_single (i + j)]
      · rw [if_pos rfl, pow_add]; ring
      · intro k _ hk; rw [if_neg (Ne.symm hk), zero_mul]
      · intro h; exact (h (mem_range.mpr (by omega))).elim
    · have hzero : fl i * fr j = 0 := by
        by_cases hi : d1 < i
        · rw [hsuppL i hi, zero_mul]
        · rw [hsuppR j (by omega), mul_zero]
      have : fl i * B ^ i * (fr j * B ^ j) = 0 := by
        calc fl i * B ^ i * (fr j * B ^ j) = (fl i * fr j) * (B ^ i * B ^ j) := by ring
          _ = 0 := by rw [hzero, zero_mul]
      rw [this]; symm; apply sum_eq_zero; intro k hk
      rw [mem_range] at hk; rw [if_neg (by omega), zero_mul]
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl; intro k hk
  rw [mem_range] at hk
  rw [← sum_mul]; congr 1
  rw [Finset.sum_product (range (M + 1)) (range (M + 1)) _]
  unfold conv
  trans ∑ i ∈ range (k + 1), ∑ j ∈ range (M + 1), if i + j = k then fl i * fr j else 0
  · apply (sum_subset (range_mono (by omega : k + 1 ≤ M + 1)) ?_).symm
    intro i _ hi; rw [mem_range] at hi
    apply sum_eq_zero; intro j _; rw [if_neg (by omega)]
  · apply sum_congr rfl; intro i hi; rw [mem_range] at hi
    rw [sum_eq_single (k - i)]
    · rw [if_pos (by omega)]
    · intro j _ hj; rw [if_neg (by omega)]
    · intro h; exact (h (mem_range.mpr (by omega))).elim

private theorem mul_eq_sum_conv {lp rp : ℕ} {fl fr : ℕ → ℕ} {d1 d2 : ℕ}
    (hl : encodes lp fl) (hr : encodes rp fr)
    (hsuppL : ∀ s, d1 < s → fl s = 0) (hsuppR : ∀ s, d2 < s → fr s = 0)
    (hd : d1 + d2 ≤ MAXS) :
    lp * rp = ∑ k ∈ range (MAXS + 1), conv fl fr k * BASE ^ k :=
  mul_eq_sum_conv_gen BASE MAXS lp rp fl fr d1 d2 hl.2.2 hr.2.2 hsuppL hsuppR hd

theorem encodes_mul_shift {lp rp sh : ℕ} {fl fr : ℕ → ℕ} {d1 d2 : ℕ}
    (hl : encodes lp fl) (hr : encodes rp fr)
    (hsuppL : ∀ s, d1 < s → fl s = 0) (hsuppR : ∀ s, d2 < s → fr s = 0)
    (hd : d1 + d2 + sh ≤ MAXS)
    (hprod : (∑ i ∈ range (MAXS + 1), fl i) * (∑ j ∈ range (MAXS + 1), fr j) < BASE) :
    encodes ((lp * rp) * BASE ^ sh)
      (fun s => if sh ≤ s then conv fl fr (s - sh) else 0) := by
  refine ⟨fun s _ => ?_, fun s hs => ?_, ?_⟩
  · dsimp only; split_ifs with hsh
    · exact lt_of_le_of_lt (conv_le_mul_sum fl fr (s - sh) hl.2.1 hr.2.1) hprod
    · exact hBASE_pos
  · dsimp only; rw [if_pos (by omega)]
    exact conv_eq_zero_of_gt hsuppL hsuppR (by omega)
  · rw [mul_eq_sum_conv hl hr hsuppL hsuppR (by omega), sum_mul]
    have hbij : ∑ k ∈ range (MAXS + 1), conv fl fr k * BASE ^ k * BASE ^ sh =
        ∑ k ∈ range (MAXS + 1 - sh), conv fl fr k * BASE ^ (k + sh) := by
      apply (sum_subset (range_mono (by omega : MAXS + 1 - sh ≤ MAXS + 1)) ?_).symm.trans
      · apply sum_congr rfl; intro k _; rw [pow_add]; ring
      · intro k _ hk; rw [mem_range] at hk
        rw [conv_eq_zero_of_gt hsuppL hsuppR (by omega), zero_mul, zero_mul]
    rw [hbij]
    trans ∑ s ∈ Ico sh (MAXS + 1), conv fl fr (s - sh) * BASE ^ s
    · refine sum_bij (fun k _ => k + sh) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk; rw [mem_Ico]; omega
      · intro a _ b _ h; omega
      · intro s hs; rw [mem_Ico] at hs; exact ⟨s - sh, mem_range.mpr (by omega), by omega⟩
      · intro k _; rw [show k + sh - sh = k by omega]
    · trans ∑ s ∈ Ico sh (MAXS + 1), (if sh ≤ s then conv fl fr (s - sh) else 0) * BASE ^ s
      · apply sum_congr rfl; intro s hs; rw [mem_Ico] at hs; rw [if_pos hs.1]
      · apply sum_subset (by intro s hs; rw [mem_Ico] at hs; exact mem_range.mpr hs.2)
        intro s hs hns; rw [mem_range] at hs; rw [mem_Ico] at hns
        rw [if_neg (by omega), zero_mul]

private theorem mul_coeff_at_gen (B M lp rp ts : ℕ) (fl fr : ℕ → ℕ)
    (hB : 0 < B)
    (hl : lp = ∑ s ∈ range (M + 1), fl s * B ^ s)
    (hr : rp = ∑ s ∈ range (M + 1), fr s * B ^ s)
    (hts : ts ≤ M)
    (hprod : (∑ i ∈ range (M + 1), fl i) * (∑ j ∈ range (M + 1), fr j) < B) :
    ((lp * rp) / B ^ ts) % B = conv fl fr ts := by
  let convT (k : ℕ) : ℕ :=
    ∑ i ∈ range (M + 1), ∑ j ∈ range (M + 1), if i + j = k then fl i * fr j else 0
  have hconvT_le (k : ℕ) : convT k < B := by
    refine lt_of_le_of_lt ?_ hprod
    rw [sum_mul]; apply sum_le_sum; intro i _
    rw [mul_sum]; apply sum_le_sum; intro j _
    split_ifs <;> omega
  have hconvT_eq : convT ts = conv fl fr ts := by
    dsimp only [convT, conv]
    trans ∑ i ∈ range (ts + 1), ∑ j ∈ range (M + 1), if i + j = ts then fl i * fr j else 0
    · apply (sum_subset (range_mono (by omega : ts + 1 ≤ M + 1)) ?_).symm
      intro i _ hi; rw [mem_range] at hi
      apply sum_eq_zero; intro j _; rw [if_neg (by omega)]
    · apply sum_congr rfl; intro i hi; rw [mem_range] at hi
      rw [sum_eq_single (ts - i)]
      · rw [if_pos (by omega)]
      · intro j _ hj; rw [if_neg (by omega)]
      · intro h; exact (h (mem_range.mpr (by omega))).elim
  have hmul : lp * rp = ∑ k ∈ range (2 * M + 1), convT k * B ^ k := by
    rw [hl, hr, sum_mul_sum, ← Finset.sum_product']
    have h1 : ∀ p ∈ range (M + 1) ×ˢ range (M + 1),
        fl p.1 * B ^ p.1 * (fr p.2 * B ^ p.2) =
          ∑ k ∈ range (2 * M + 1), (if p.1 + p.2 = k then fl p.1 * fr p.2 else 0) * B ^ k := by
      intro ⟨i, j⟩ hp
      rw [mem_product, mem_range, mem_range] at hp
      rw [sum_eq_single (i + j)]
      · rw [if_pos rfl, pow_add]; ring
      · intro k _ hk; rw [if_neg (Ne.symm hk), zero_mul]
      · intro h; exact (h (mem_range.mpr (by omega))).elim
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl; intro k _
    rw [← sum_mul]; congr 1
    exact Finset.sum_product (range (M + 1)) (range (M + 1)) _
  rw [hmul, div_mod_sum_pow hB convT (fun k _ => hconvT_le k) ts (by omega), hconvT_eq]

theorem mul_coeff_at {lp rp ts : ℕ} {fl fr : ℕ → ℕ}
    (hl : encodes lp fl) (hr : encodes rp fr)
    (hts : ts ≤ MAXS)
    (hprod : (∑ i ∈ range (MAXS + 1), fl i) * (∑ j ∈ range (MAXS + 1), fr j) < BASE) :
    ((lp * rp) / BASE ^ ts) % BASE = conv fl fr ts :=
  mul_coeff_at_gen BASE MAXS lp rp ts fl fr hBASE_pos hl.2.2 hr.2.2 hts hprod

/-! ## 2. Correctness of `polySum4` and `checkTabBound4` -/

private theorem polySum4_go_eq (k q acc : ℕ) :
    polySum4.go k q acc = acc + ∑ s ∈ range k, coeff q s := by
  induction k generalizing q acc with
  | zero => simp [polySum4.go]
  | succ k ih =>
    rw [polySum4.go]
    by_cases hq : q == 0
    · have hz : q = 0 := beq_iff_eq.mp hq
      subst hz; simp [coeff]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      rw [ih, sum_range_succ']
      have hshift : ∀ s, coeff (q / BASE) s = coeff q (s + 1) := by
        intro s; simp only [coeff, pow_succ', Nat.div_div_eq_div_mul]
      simp_rw [hshift]
      have h0 : coeff q 0 = q % BASE := by simp [coeff]
      rw [h0]; ring

theorem polySum4_eq (p : ℕ) : polySum4 p = ∑ s ∈ range (MAXS4 + 1), coeff p s := by
  simpa [polySum4] using polySum4_go_eq (MAXS4 + 1) p 0

theorem checkPolyBound4_sound {p bound : ℕ} (h : checkPolyBound4 p bound = true) :
    ∃ f : ℕ → ℕ, encodes p f ∧ (∀ s, MAXS4 < s → f s = 0) ∧
      ∑ s ∈ range (MAXS + 1), f s ≤ bound := by
  simp only [checkPolyBound4, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun s => if s ≤ MAXS4 then coeff p s else 0, encodes_of_lt4 h.1,
    fun s hs => if_neg (by omega), ?_⟩
  rw [polySum4_eq] at h
  have hle : MAXS4 + 1 ≤ MAXS + 1 := by rw [hMAXS4, hMAXS]; omega
  calc ∑ s ∈ range (MAXS + 1), (if s ≤ MAXS4 then coeff p s else 0)
      = ∑ s ∈ range (MAXS4 + 1), (if s ≤ MAXS4 then coeff p s else 0) :=
          (sum_subset (range_mono hle) fun s _ hs => by
            rw [mem_range] at hs; rw [if_neg (by omega)]).symm
    _ = ∑ s ∈ range (MAXS4 + 1), coeff p s :=
          sum_congr rfl fun s hs => by rw [mem_range] at hs; rw [if_pos (by omega)]
    _ ≤ bound := h.2

/-! ## 3. Exact semantics of `mergeFast`, `rootPop`, and `selCount` -/

open Classical in
/-- Tabulated selection count for a fixed difference vector `d` below a height-`k` node. -/
noncomputable def selCount {k : ℕ} (d : DVec k) (u s : ℕ) : ℕ :=
  (univ.filter fun x : Sel k => selD x = d ∧ hasPSum x u ∧ selSize x = s).card

theorem card_bool_subsets_eq (a : ℕ) :
    (univ.filter fun p : Finset Bool => p.card = a).card = wgt a := by
  cases a with
  | zero => decide
  | succ a => cases a with
    | zero => decide
    | succ a => cases a with
      | zero => decide
      | succ a =>
        have : (univ.filter fun p : Finset Bool => p.card = a + 3) = ∅ := by
          ext p; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          have : p.card ≤ 2 := (card_le_univ p).trans_eq (by decide)
          omega
        simp [this, wgt]

theorem selCount_zero_support (d : DVec 0) (u s : ℕ) :
    selCount d u s = if u = 0 ∧ s = 0 then 1 else 0 := by
  unfold selCount
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    apply Finset.card_eq_one.mpr
    refine ⟨(() : Sel 0), ?_⟩
    ext x
    constructor
    · intro _; exact mem_singleton.mpr (Subsingleton.elim (α := Unit) x ())
    · intro _; exact mem_filter.mpr ⟨mem_univ _, Subsingleton.elim (α := Unit) _ _, rfl, rfl⟩
  · apply Finset.card_eq_zero.mpr
    ext x
    constructor
    · intro hx
      have ⟨_, hu, hs⟩ := (mem_filter.mp hx).2
      have hx0 : x = (() : Sel 0) := Subsingleton.elim (α := Unit) x ()
      rw [hx0] at hu hs
      dsimp only [hasPSum, selSize] at hu hs
      exact (h ⟨hu, hs.symm⟩).elim
    · intro hx; exact (notMem_empty _ hx).elim

/-- Maximum subtree selection size `selSize` is `2 * (2^k - 1)`. -/
theorem selSize_le : ∀ {k : ℕ} (x : Sel k), selSize x ≤ 4 * 2 ^ k - 4
  | 0, () => by simp [selSize]
  | k + 1, (pL, pR, sL, sR) => by
    have hL : pL.card ≤ 2 := (card_le_univ pL).trans_eq (by decide)
    have hR : pR.card ≤ 2 := (card_le_univ pR).trans_eq (by decide)
    have iL := selSize_le sL
    have iR := selSize_le sR
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [selSize, pow_succ]; omega

theorem selCount_eq_zero_of_gt {k : ℕ} (d : DVec k) (u s : ℕ) (hs : 4 * 2 ^ k - 4 < s) :
    selCount d u s = 0 := by
  unfold selCount
  apply card_eq_zero.mpr
  ext x
  simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  rintro ⟨_, _, rfl⟩
  exact absurd (selSize_le x) (by omega)

/-- Exact fiber decomposition of `selCount` at `k + 1` in terms of `(a, b, mult) ∈ choices d.val`. -/
theorem selCount_succ {k : ℕ} (d : Fin 5) (dL dR : DVec k) (u s : ℕ) :
    selCount (k := k + 1) (d, dL, dR) u s =
      ((choices d.val).map fun (a, b, mult) =>
        if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
          mult * conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b)
        else 0).sum := by
  classical
  have hpart (pL pR : Finset Bool) (sL sR : Sel k) :
      (selD (k := k + 1) (pL, pR, sL, sR) = (d, dL, dR) ∧
        hasPSum (k := k + 1) (pL, pR, sL, sR) u ∧ selSize (k := k + 1) (pL, pR, sL, sR) = s) ↔
      (pL.card + 2 - pR.card = d.val ∧ selD sL = dL ∧ selD sR = dR) ∧
      (pL.card ≤ u ∧ pR.card ≤ u ∧ hasPSum sL (u - pL.card) ∧ hasPSum sR (u - pR.card)) ∧
      (pL.card + pR.card ≤ s ∧ selSize sL + selSize sR = s - pL.card - pR.card) := by
    constructor
    · rintro ⟨hd, hp, hsz⟩
      have hd' := Prod.mk.inj hd
      have hd'' := Prod.mk.inj hd'.2
      have hd0 : pL.card + 2 - pR.card = d.val := congrArg Fin.val hd'.1
      obtain ⟨uL, uR, hpl, hpr, h1, h2⟩ := hp
      exact ⟨⟨hd0, hd''.1, hd''.2⟩,
        ⟨by omega, by omega, by rwa [show u - pL.card = uL by omega],
          by rwa [show u - pR.card = uR by omega]⟩,
        ⟨by simp only [selSize] at hsz; omega, by simp only [selSize] at hsz; omega⟩⟩
    · rintro ⟨⟨hd0, hdl, hdr⟩, ⟨h1, h2, hpl, hpr⟩, ⟨hsz1, hsz2⟩⟩
      refine ⟨Prod.ext (Fin.ext hd0) (Prod.ext hdl hdr),
        ⟨u - pL.card, u - pR.card, hpl, hpr, by omega, by omega⟩, ?_⟩
      simp only [selSize]; omega
  let S : Finset (Sel (k + 1)) :=
    univ.filter fun x => selD (k := k + 1) x = (d, dL, dR) ∧ hasPSum x u ∧ selSize x = s
  let T : Finset (Fin 3 × Fin 3) :=
    univ.filter fun ab => ab.1.val + 2 - ab.2.val = d.val
  let key : Sel (k + 1) → Fin 3 × Fin 3 := fun (pL, pR, _, _) =>
    (⟨pL.card, Nat.lt_succ_of_le ((card_le_univ pL).trans_eq (by decide))⟩,
     ⟨pR.card, Nat.lt_succ_of_le ((card_le_univ pR).trans_eq (by decide))⟩)
  have hfib : S.card = ∑ ab ∈ T,
      (S.filter fun (pL, pR, _, _) => (pL.card, pR.card) = (ab.1.val, ab.2.val)).card := by
    rw [card_eq_sum_card_fiberwise (f := key) (t := T)]
    · apply sum_congr rfl; intro ab _
      refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
      · rintro ⟨pL, pR, sL, sR⟩ hx
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨h1, ?_⟩
        exact Prod.ext (congrArg (fun z => z.1.val) h2) (congrArg (fun z => z.2.val) h2)
      · rintro ⟨pL, pR, sL, sR⟩ hy
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
        refine ⟨(pL, pR, sL, sR), Finset.mem_filter.mpr ⟨h1, ?_⟩, rfl⟩
        exact Prod.ext (Fin.ext (congrArg Prod.fst h2)) (Fin.ext (congrArg Prod.snd h2))
    · rintro ⟨pL, pR, sL, sR⟩ hx
      have h := (hpart pL pR sL sR).mp (mem_filter.mp hx).2
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h.1.1⟩)
  have hcell (a b : ℕ) (hcond : a + 2 - b = d.val) :
      (S.filter fun (pL, pR, _, _) => (pL.card, pR.card) = (a, b)).card =
        if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
          (wgt a * wgt b) * conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b)
        else 0 := by
    split_ifs with hab
    · obtain ⟨hau, hbu, habs⟩ := hab
      let PL := univ.filter fun p : Finset Bool => p.card = a
      let PR := univ.filter fun p : Finset Bool => p.card = b
      let SL (i : ℕ) := univ.filter fun sL : Sel k => selD sL = dL ∧ hasPSum sL (u - a) ∧ selSize sL = i
      let SR (i : ℕ) := univ.filter fun sR : Sel k => selD sR = dR ∧ hasPSum sR (u - b) ∧ selSize sR = s - a - b - i
      let Pairs : Finset (Sel k × Sel k) := (range (s - a - b + 1)).biUnion fun i => SL i ×ˢ SR i
      have hbij : (S.filter fun (pL, pR, _, _) => (pL.card, pR.card) = (a, b)).card =
          (PL ×ˢ PR ×ˢ Pairs).card := by
        refine card_bij (fun x _ => (x.1, x.2.1, x.2.2.1, x.2.2.2)) ?_ ?_ ?_
        · rintro ⟨pL, pR, sL, sR⟩ hx
          have h1 := (mem_filter.mp hx).1
          have h2 := Prod.mk.inj (mem_filter.mp hx).2
          have h := (hpart pL pR sL sR).mp (mem_filter.mp h1).2
          have hae : pL.card = a := h2.1
          have hbe : pR.card = b := h2.2
          have hsz1 := h.2.2.1
          have hsz2 := h.2.2.2
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hae⟩,
            mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hbe⟩,
              mem_biUnion.mpr ⟨selSize sL, mem_range.mpr (show selSize sL < s - a - b + 1 by omega),
                mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h.1.2.1,
                    hae ▸ h.2.1.2.2.1, rfl⟩,
                  mem_filter.mpr ⟨mem_univ _, h.1.2.2,
                    hbe ▸ h.2.1.2.2.2,
                    show selSize sR = s - a - b - selSize sL by omega⟩⟩⟩⟩⟩
        · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ h
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        · rintro ⟨pL, pR, sL, sR⟩ hy
          simp only [mem_product, PL, PR, Pairs, mem_biUnion, mem_range, SL, SR, mem_filter,
            mem_univ, true_and] at hy
          obtain ⟨hae, hbe, i, hi, ⟨hdl, hpl, hsi⟩, ⟨hdr, hpr, hsr⟩⟩ := hy
          refine ⟨(pL, pR, sL, sR), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            (hpart pL pR sL sR).mpr ⟨⟨by omega, hdl, hdr⟩,
              ⟨by omega, by omega, by rwa [hae], by rwa [hbe]⟩, ⟨by omega, by omega⟩⟩⟩,
            by simp [hae, hbe]⟩, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑(range (s - a - b + 1))) (fun i => SL i ×ˢ SR i) := by
        intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun ⟨sL, sR⟩ h1 h2 => by
          simp only [mem_product, SL, SR, mem_filter, mem_univ, true_and] at h1 h2
          exact hij (h1.1.2.2.symm.trans h2.1.2.2)
      rw [hbij, card_product, card_product, card_bool_subsets_eq a, card_bool_subsets_eq b,
        card_biUnion hdisj]
      simp only [card_product, SL, SR, selCount, conv, mul_assoc]
    · apply card_eq_zero.mpr
      ext ⟨pL, pR, sL, sR⟩
      constructor
      · intro hx
        obtain ⟨h1, h2⟩ := mem_filter.mp hx
        have h := (hpart pL pR sL sR).mp (mem_filter.mp h1).2
        have hae : pL.card = a := (Prod.mk.inj h2).1
        have hbe : pR.card = b := (Prod.mk.inj h2).2
        exact (hab ⟨hae ▸ h.2.1.1, hbe ▸ h.2.1.2.1, hae ▸ hbe ▸ h.2.2.1⟩).elim
      · intro hx; exact (notMem_empty _ hx).elim
  have hS_eq : (univ.filter fun x : Sel (k + 1) =>
      selD (k := k + 1) x = (d, dL, dR) ∧ hasPSum x u ∧ selSize x = s) = S := by
    ext x; simp only [S, mem_filter, mem_univ, true_and]
  have hsum_eq : (∑ ab ∈ T,
      (S.filter fun (pL, pR, _, _) => (pL.card, pR.card) = (ab.1.val, ab.2.val)).card) =
      ((choices d.val).map fun (a, b, mult) =>
        if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
          mult * conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b)
        else 0).sum := by
    clear hpart hfib hS_eq
    have := d.isLt
    interval_cases hd : d.val
    · have hT : T = {(⟨0, by decide⟩, ⟨2, by decide⟩)} := by dsimp [T]; rw [hd]; decide
      rw [hT, sum_singleton, hcell 0 2 (by omega)]; simp [choices, wgt]
    · have hT : T = {(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩)} := by
        dsimp [T]; rw [hd]; decide
      rw [hT, sum_pair (by decide), hcell 0 1 (by omega), hcell 1 2 (by omega)]; simp [choices, wgt]
    · have hT : T = {(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩),
          (⟨2, by decide⟩, ⟨2, by decide⟩)} := by dsimp [T]; rw [hd]; decide
      rw [hT, sum_insert (by decide), sum_pair (by decide), hcell 0 0 (by omega),
        hcell 1 1 (by omega), hcell 2 2 (by omega)]; simp [choices, wgt]
    · have hT : T = {(⟨1, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩)} := by
        dsimp [T]; rw [hd]; decide
      rw [hT, sum_pair (by decide), hcell 1 0 (by omega), hcell 2 1 (by omega)]; simp [choices, wgt]
    · have hT : T = {(⟨2, by decide⟩, ⟨0, by decide⟩)} := by dsimp [T]; rw [hd]; decide
      rw [hT, sum_singleton, hcell 2 0 (by omega)]; simp [choices, wgt]
  have hcard_eq : selCount (k := k + 1) (d, dL, dR) u s = S.card := by
    unfold selCount
    convert rfl
  exact (hcard_eq.trans hfib).trans hsum_eq

/-- `Tab` encodes `selCount d` on `u ∈ [0, 7]`. -/
def encodesTab {k : ℕ} (t : Tab) (d : DVec k) : Prop :=
  ∀ u < 8, encodes (t.get u) (selCount d u)

private theorem mulSh_eq (lp rp sh : ℕ) : mulSh lp rp sh = (lp * rp) * sh := by
  unfold mulSh
  split_ifs with h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> simp
  · rfl

private theorem B_pows : B1 = BASE ^ 1 ∧ B2 = BASE ^ 2 ∧ B3 = BASE ^ 3 ∧ B4 = BASE ^ 4 := by
  simp only [B1, B2, B3, B4, pow_succ, pow_zero, one_mul, and_self]

/-- Exact carry-free encoding of `mergeFast` at any height `k ≤ 4` (`6 * B^2 < BASE`). -/
theorem encodes_mergeFast {k : ℕ} {tL tR : Tab} {dL dR : DVec k} (d : Fin 5) {bound : ℕ}
    (hk : k ≤ 4)
    (hL : encodesTab tL dL) (hR : encodesTab tR dR)
    (hbL : ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount dL u s ≤ bound)
    (hbR : ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount dR u s ≤ bound)
    (hcap : 6 * (bound * bound) < BASE) :
    encodesTab (k := k + 1) (mergeFast tL tR d.val) (d, dL, dR) := by
  have hd_le : 4 * 2 ^ k - 4 ≤ 60 := by
    have : 2 ^ k ≤ 16 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk; simpa using this
    omega
  have hsuppL (u s : ℕ) (hs : 60 < s) : selCount dL u s = 0 :=
    selCount_eq_zero_of_gt dL u s (by omega)
  have hsuppR (u s : ℕ) (hs : 60 < s) : selCount dR u s = 0 :=
    selCount_eq_zero_of_gt dR u s (by omega)
  have hterm (a b mult u : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hm : mult ≤ 6) (hu : u < 8) :
      encodes (if u ≥ a ∧ u - a < 8 then
        mult * (if (u - a) + a ≥ b ∧ (u - a) + a - b < 8 then
          mulSh (tL.get (u - a)) (tR.get ((u - a) + a - b)) (BASE ^ (a + b)) else 0) else 0)
        (fun s => if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
          mult * conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b) else 0) := by
    by_cases hcond : a ≤ u ∧ b ≤ u
    · have h1 : u ≥ a ∧ u - a < 8 := ⟨hcond.1, by omega⟩
      have h2 : (u - a) + a ≥ b ∧ (u - a) + a - b < 8 := by omega
      rw [if_pos h1, if_pos h2, mulSh_eq, show (u - a) + a - b = u - b by omega]
      have hle_m : 60 + 60 + (a + b) ≤ MAXS := by rw [hMAXS]; omega
      have hmul := encodes_mul_shift (hL (u - a) (by omega)) (hR (u - b) (by omega))
        (hsuppL (u - a)) (hsuppR (u - b)) hle_m
        (lt_of_le_of_lt (Nat.mul_le_mul (hbL (u - a) (by omega)) (hbR (u - b) (by omega)))
          (by omega))
      have hsc := encodes_scale hmul (m := mult) (fun s _ => by
        split_ifs with hsh
        · have hc := conv_le_mul_sum (selCount dL (u - a)) (selCount dR (u - b)) (s - (a + b))
            (hL (u - a) (by omega)).2.1 (hR (u - b) (by omega)).2.1
          have hbprod := Nat.mul_le_mul (hbL (u - a) (by omega)) (hbR (u - b) (by omega))
          have := Nat.mul_le_mul hm (hc.trans hbprod)
          omega
        · omega)
      have hfeq : (fun s => mult * (if a + b ≤ s then
          conv (selCount dL (u - a)) (selCount dR (u - b)) (s - (a + b)) else 0)) =
          (fun s => if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
          mult * conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b) else 0) := by
        ext s; by_cases hs : a + b ≤ s
        · rw [if_pos hs, if_pos ⟨hcond.1, hcond.2, hs⟩, Nat.sub_sub]
        · rw [if_neg hs, mul_zero, if_neg (fun h => hs h.2.2)]
      rwa [hfeq] at hsc
    · have hf : (fun s => if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
          mult * conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b) else 0) =
          (fun _ => 0) := by ext s; rw [if_neg (fun h => hcond ⟨h.1, h.2.1⟩)]
      have hl : (if u ≥ a ∧ u - a < 8 then
          mult * (if (u - a) + a ≥ b ∧ (u - a) + a - b < 8 then
            mulSh (tL.get (u - a)) (tR.get ((u - a) + a - b)) (BASE ^ (a + b)) else 0) else 0) = 0 := by
        split_ifs <;> first | rfl | omega
      rw [hl, hf]; exact encodes_zero
  intro u hu
  have hsum_eq := selCount_succ d dL dR u
  have hget_mp (a b mult sh : ℕ) (acc : Tab) :
      (mergePair tL tR a b mult sh acc).get u =
        acc.get u + (if u ≥ a ∧ u - a < 8 then
          mult * (if (u - a) + a ≥ b ∧ (u - a) + a - b < 8 then
            mulSh (tL.get (u - a)) (tR.get ((u - a) + a - b)) sh else 0) else 0) := by
    interval_cases u <;> simp [mergePair, Tab.get, Bool.and_eq_true, decide_eq_true_eq]
  have hbound_c (a b s : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
      (if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
        conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b) else 0) ≤ bound * bound := by
    split_ifs with h
    · exact (conv_le_mul_sum _ _ _ (hL (u - a) (by omega)).2.1 (hR (u - b) (by omega)).2.1).trans
        (Nat.mul_le_mul (hbL (u - a) (by omega)) (hbR (u - b) (by omega)))
    · exact Nat.zero_le _
  have := d.isLt
  obtain ⟨hB1, hB2, hB3, hB4⟩ := B_pows
  have hget0 : ({} : Tab).get u = 0 := by interval_cases u <;> rfl
  interval_cases hd : d.val
  · simp only [mergeFast, show B2 = BASE ^ (0 + 2) from hB2, hget_mp, hget0, zero_add]
    have hfe : (fun s => if 0 ≤ u ∧ 2 ≤ u ∧ 0 + 2 ≤ s then
          1 * conv (selCount dL (u - 0)) (selCount dR (u - 2)) (s - 0 - 2) else 0) =
        selCount (k := k + 1) (d, dL, dR) u := by
      ext s; rw [hsum_eq s]; simp only [hd, choices, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
    rw [← hfe]; exact hterm 0 2 1 u (by decide) (by decide) (by decide) hu
  · simp only [mergeFast, show B1 = BASE ^ (0 + 1) from hB1, show B3 = BASE ^ (1 + 2) from hB3,
      hget_mp, hget0, zero_add]
    have ha := encodes_add
      (hterm 0 1 2 u (by decide) (by decide) (by decide) hu)
      (hterm 1 2 2 u (by decide) (by decide) (by decide) hu)
      (fun s _ => by
        have c1 := hbound_c 0 1 s (by decide) (by decide)
        have c2 := hbound_c 1 2 s (by decide) (by decide)
        split_ifs at c1 c2 ⊢ <;> omega)
    have hfe : (fun s => (if 0 ≤ u ∧ 1 ≤ u ∧ 0 + 1 ≤ s then
          2 * conv (selCount dL (u - 0)) (selCount dR (u - 1)) (s - 0 - 1) else 0) +
        (if 1 ≤ u ∧ 2 ≤ u ∧ 1 + 2 ≤ s then
          2 * conv (selCount dL (u - 1)) (selCount dR (u - 2)) (s - 1 - 2) else 0)) =
        selCount (k := k + 1) (d, dL, dR) u := by
      ext s; rw [hsum_eq s]; simp only [hd, choices, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
    rw [← hfe]; exact ha
  · simp only [mergeFast, show (1 : ℕ) = BASE ^ (0 + 0) by simp,
      show B2 = BASE ^ (1 + 1) from hB2, show B4 = BASE ^ (2 + 2) from hB4,
      hget_mp, hget0, zero_add]
    have h01 := encodes_add
      (hterm 0 0 1 u (by decide) (by decide) (by decide) hu)
      (hterm 1 1 4 u (by decide) (by decide) (by decide) hu)
      (fun s _ => by
        have c1 := hbound_c 0 0 s (by decide) (by decide)
        have c2 := hbound_c 1 1 s (by decide) (by decide)
        split_ifs at c1 c2 ⊢ <;> omega)
    have h012 := encodes_add h01
      (hterm 2 2 1 u (by decide) (by decide) (by decide) hu)
      (fun s _ => by
        have c1 := hbound_c 0 0 s (by decide) (by decide)
        have c2 := hbound_c 1 1 s (by decide) (by decide)
        have c3 := hbound_c 2 2 s (by decide) (by decide)
        split_ifs at c1 c2 c3 ⊢ <;> omega)
    have hfe : (fun s => ((if 0 ≤ u ∧ 0 ≤ u ∧ 0 + 0 ≤ s then
            1 * conv (selCount dL (u - 0)) (selCount dR (u - 0)) (s - 0 - 0) else 0) +
          (if 1 ≤ u ∧ 1 ≤ u ∧ 1 + 1 ≤ s then
            4 * conv (selCount dL (u - 1)) (selCount dR (u - 1)) (s - 1 - 1) else 0)) +
        (if 2 ≤ u ∧ 2 ≤ u ∧ 2 + 2 ≤ s then
            1 * conv (selCount dL (u - 2)) (selCount dR (u - 2)) (s - 2 - 2) else 0)) =
        selCount (k := k + 1) (d, dL, dR) u := by
      ext s; rw [hsum_eq s]; simp only [hd, choices, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, add_assoc]
    rw [← hfe]; exact h012
  · simp only [mergeFast, show B1 = BASE ^ (1 + 0) from hB1, show B3 = BASE ^ (2 + 1) from hB3,
      hget_mp, hget0, zero_add]
    have ha := encodes_add
      (hterm 1 0 2 u (by decide) (by decide) (by decide) hu)
      (hterm 2 1 2 u (by decide) (by decide) (by decide) hu)
      (fun s _ => by
        have c1 := hbound_c 1 0 s (by decide) (by decide)
        have c2 := hbound_c 2 1 s (by decide) (by decide)
        split_ifs at c1 c2 ⊢ <;> omega)
    have hfe : (fun s => (if 1 ≤ u ∧ 0 ≤ u ∧ 1 + 0 ≤ s then
          2 * conv (selCount dL (u - 1)) (selCount dR (u - 0)) (s - 1 - 0) else 0) +
        (if 2 ≤ u ∧ 1 ≤ u ∧ 2 + 1 ≤ s then
          2 * conv (selCount dL (u - 2)) (selCount dR (u - 1)) (s - 2 - 1) else 0)) =
        selCount (k := k + 1) (d, dL, dR) u := by
      ext s; rw [hsum_eq s]; simp only [hd, choices, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
    rw [← hfe]; exact ha
  · simp only [mergeFast, show B2 = BASE ^ (2 + 0) from hB2, hget_mp, hget0, zero_add]
    have hfe : (fun s => if 2 ≤ u ∧ 0 ≤ u ∧ 2 + 0 ≤ s then
          1 * conv (selCount dL (u - 2)) (selCount dR (u - 0)) (s - 2 - 0) else 0) =
        selCount (k := k + 1) (d, dL, dR) u := by
      ext s; rw [hsum_eq s]; simp only [hd, choices, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
    rw [← hfe]; exact hterm 2 0 1 u (by decide) (by decide) (by decide) hu

open Classical in
/-- Number of full tree selections with difference vector `d`, path sum `7`, and size `130`. -/
noncomputable def fullCount (d : DVec 6) : ℕ :=
  (univ.filter fun fs : FullSel =>
    selD fs.2 = d ∧ (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧
      fs.1.card + selSize fs.2 = 130).card

theorem rootPop_eq_fullCount {tL tR : Tab} {dL dR : DVec 5} (d : Fin 5) {bound : ℕ}
    (hL : encodesTab tL dL) (hR : encodesTab tR dR)
    (hbL : ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount dL u s ≤ bound)
    (hbR : ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount dR u s ≤ bound)
    (hcap : bound * bound < BASE) :
    rootPop tL tR d.val = fullCount (d, dL, dR) := by
  classical
  have hroot_sum_gen : ∀ {m : ℕ} (d0 : DVec m),
      (univ.filter fun fs : Finset Bool × Sel m =>
        selD fs.2 = d0 ∧ (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧
        fs.1.card + selSize fs.2 = 130).card =
      ∑ r ∈ range 3, wgt r * selCount d0 (7 - r) (130 - r) := by
    intro m d0
    rw [card_eq_sum_card_fiberwise (f := fun fs : Finset Bool × Sel m => fs.1.card) (t := range 3)]
    · apply sum_congr rfl; intro r hr
      rw [mem_range] at hr
      let PR := univ.filter fun p : Finset Bool => p.card = r
      let SS := univ.filter fun s : Sel m =>
        selD s = d0 ∧ hasPSum s (7 - r) ∧ selSize s = 130 - r
      have hbij : ((univ.filter fun fs : Finset Bool × Sel m =>
          selD fs.2 = d0 ∧ (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧
          fs.1.card + selSize fs.2 = 130).filter fun fs => fs.1.card = r).card =
          (PR ×ˢ SS).card := by
        refine card_bij (fun (fs : Finset Bool × Sel m) _ => (fs.1, fs.2)) ?_ ?_ ?_
        · intro fs hfs
          rw [Finset.mem_filter, Finset.mem_filter] at hfs
          obtain ⟨⟨_, hd, ⟨u, hp, hut⟩, hsz⟩, hpr⟩ := hfs
          have hp' : hasPSum fs.2 (7 - r) := by rwa [show 7 - r = u by omega]
          have hsz' : selSize fs.2 = 130 - r := by omega
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨mem_univ _, hpr⟩, ⟨mem_univ _, hd, hp', hsz'⟩⟩
        · intro a _ b _ h
          exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
        · intro y hy
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hy
          obtain ⟨⟨_, hpr'⟩, ⟨_, hd, hp, hsz⟩⟩ := hy
          refine ⟨(y.1, y.2), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨mem_univ _, hd, ⟨7 - r, hp, by rw [hpr']; omega⟩, by rw [hpr', hsz]; omega⟩, hpr'⟩
      rw [hbij, card_product, card_bool_subsets_eq r]; rfl
    · intro fs _; have : fs.1.card ≤ 2 := (card_le_univ fs.1).trans_eq (by decide)
      exact mem_coe.mpr (mem_range.mpr (show fs.1.card < 3 by omega))
  let d0 : DVec 6 := (d, dL, dR)
  have hroot_sum : fullCount d0 = ∑ r ∈ range 3, wgt r * selCount d0 (7 - r) (130 - r) :=
    hroot_sum_gen d0
  have hrt' (a b mult : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
      rootTerm tL tR a b mult =
        ∑ u ∈ range 8,
          if u + a ≤ 7 ∧ 7 - u - a ≤ 2 ∧ b ≤ u + a then
            wgt (7 - u - a) * mult *
              conv (selCount dL u) (selCount dR (u + a - b)) (MAXS - (7 - u - a) - a - b)
          else 0 := by
    let g (u : ℕ) : ℕ :=
      if u + a ≤ 7 then
        let root := 7 - u - a
        if root ≤ 2 && root + b ≤ 7 then
          let lp := tL.get u
          let rp := tR.get (7 - root - b)
          if lp == 0 || rp == 0 then 0
          else wgt root * mult * (((lp * rp) / BASE ^ (MAXS - root - a - b)) % BASE)
        else 0
      else 0
    have hg_sum : rootTerm tL tR a b mult = ∑ u ∈ range 8, g u := by
      simp only [rootTerm, g, sum_range_succ, range_zero, sum_empty, zero_add]
    rw [hg_sum]
    apply sum_congr rfl; intro u hu
    rw [mem_range] at hu
    dsimp only [g]
    by_cases h1 : u + a ≤ 7
    · set root := 7 - u - a
      by_cases h2 : root ≤ 2 ∧ root + b ≤ 7
      · have h3 : b ≤ u + a := by omega
        simp only [h1, h2.1, h2.2, h3, decide_true, Bool.and_self, and_self, ↓reduceIte,
          show 7 - root - b = u + a - b by omega]
        by_cases hzero : tL.get u == 0 || tR.get (u + a - b) == 0
        · simp only [hzero, ↓reduceIte]
          simp only [Bool.or_eq_true, beq_iff_eq] at hzero
          have hcz : conv (selCount dL u) (selCount dR (u + a - b)) (MAXS - root - a - b) = 0 := by
            rcases hzero with hL0 | hR0
            · apply sum_eq_zero; intro i _
              have hcL : selCount dL u i = 0 := by
                by_cases hi : i ≤ MAXS
                · have := encodes_coeff (hL u hu) hi; rw [hL0] at this; simpa using this.symm
                · exact (hL u hu).2.1 i (by omega)
              rw [hcL, zero_mul]
            · apply sum_eq_zero; intro i _
              have hcR : selCount dR (u + a - b) (MAXS - root - a - b - i) = 0 := by
                by_cases hi : MAXS - root - a - b - i ≤ MAXS
                · have := encodes_coeff (hR (u + a - b) (by omega)) hi
                  rw [hR0] at this; simpa using this.symm
                · exact (hR (u + a - b) (by omega)).2.1 _ (by omega)
              rw [hcR, mul_zero]
          rw [hcz, mul_zero]
        · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
          rw [mul_coeff_at (hL u hu) (hR (u + a - b) (by omega)) (by omega)
            (lt_of_le_of_lt (Nat.mul_le_mul (hbL u hu) (hbR _ (by omega))) hcap)]
      · rw [if_pos h1, if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2),
          if_neg (by dsimp only [root] at h2; intro ⟨_, ha', hb'⟩; exact h2 ⟨ha', by omega⟩)]
    · rw [if_neg h1, if_neg (fun ⟨h1', _, _⟩ => h1 h1')]
  have hswap (a b mult : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
      (∑ r ∈ range 3, wgt r * (if a ≤ 7 - r ∧ b ≤ 7 - r ∧ a + b ≤ 130 - r then
        mult * conv (selCount dL (7 - r - a)) (selCount dR (7 - r - b)) (130 - r - a - b) else 0)) =
      rootTerm tL tR a b mult := by
    rw [hrt' a b mult ha hb]
    have hL_eq : ∑ r ∈ range 3, wgt r * (if a ≤ 7 - r ∧ b ≤ 7 - r ∧ a + b ≤ 130 - r then
          mult * conv (selCount dL (7 - r - a)) (selCount dR (7 - r - b)) (130 - r - a - b) else 0) =
        ∑ r ∈ range 3,
          wgt r * mult * conv (selCount dL (7 - r - a)) (selCount dR (7 - r - b))
            (MAXS - r - a - b) := by
      apply sum_congr rfl; intro r hr; rw [mem_range] at hr
      rw [if_pos (by simp only [MAXS] at *; omega : a ≤ 7 - r ∧ b ≤ 7 - r ∧ a + b ≤ 130 - r)]
      simp only [MAXS]; ring
    rw [hL_eq]
    symm
    let S := (range 8).filter fun u => u + a ≤ 7 ∧ 7 - u - a ≤ 2 ∧ b ≤ u + a
    calc ∑ u ∈ range 8, (if u + a ≤ 7 ∧ 7 - u - a ≤ 2 ∧ b ≤ u + a then
            wgt (7 - u - a) * mult *
              conv (selCount dL u) (selCount dR (u + a - b)) (MAXS - (7 - u - a) - a - b) else 0)
        = ∑ u ∈ S, wgt (7 - u - a) * mult *
            conv (selCount dL u) (selCount dR (u + a - b)) (MAXS - (7 - u - a) - a - b) := by
            rw [← sum_filter]
      _ = ∑ r ∈ range 3, wgt r * mult *
            conv (selCount dL (7 - r - a)) (selCount dR (7 - r - b)) (MAXS - r - a - b) := by
            refine sum_bij (fun u _ => 7 - u - a) ?_ ?_ ?_ ?_
            · intro u hu; simp only [S, mem_filter, mem_range] at hu ⊢; omega
            · intro u1 h1 u2 h2 he; simp only [S, mem_filter, mem_range] at h1 h2; omega
            · intro r hr; rw [mem_range] at hr
              exact ⟨7 - r - a, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega, by omega⟩, by omega⟩
            · intro u hu; simp only [S, mem_filter, mem_range] at hu
              rw [show 7 - (7 - u - a) - a = u by omega, show 7 - (7 - u - a) - b = u + a - b by omega]
  change rootPop tL tR d.val = fullCount d0
  rw [hroot_sum]
  simp_rw [show ∀ u s, selCount d0 u s =
    ((choices d.val).map fun (a, b, mult) =>
      if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
        mult * conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b)
      else 0).sum from fun u s => selCount_succ d dL dR u s]
  have := d.isLt
  interval_cases hd : d.val
  · simp only [rootPop, choices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact (hswap 0 2 1 (by decide) (by decide)).symm
  · simp only [rootPop, choices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, mul_add, sum_add_distrib]
    rw [hswap 0 1 2 (by decide) (by decide), hswap 1 2 2 (by decide) (by decide)]
  · simp only [rootPop, choices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, mul_add, sum_add_distrib]
    rw [hswap 0 0 1 (by decide) (by decide), hswap 1 1 4 (by decide) (by decide),
      hswap 2 2 1 (by decide) (by decide)]
    ring
  · simp only [rootPop, choices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, mul_add, sum_add_distrib]
    rw [hswap 1 0 2 (by decide) (by decide), hswap 2 1 2 (by decide) (by decide)]
  · simp only [rootPop, choices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact (hswap 2 0 1 (by decide) (by decide)).symm

/-! ## 4. Soundness of `strictSortedKeys`, `countValidTriples`, `checkFreqEq`, and levels `0..5` -/

theorem strictSortedKeys_nodup : ∀ xs : List (ℕ × ℕ × ℕ × ℕ),
    strictSortedKeys xs = true → (xs.map fun (i, j, d, _) => (i, j, d)).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | (i1, j1, d1, w1) :: (i2, j2, d2, w2) :: rest, h => by
    have h' := h
    simp only [strictSortedKeys, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h'
    have hlt_lex : ∀ xs : List (ℕ × ℕ × ℕ × ℕ), strictSortedKeys xs = true →
        ∀ a b c w, (a, b, c, w) ∈ xs →
          ∀ x, x = (a, b, c) → True := fun _ _ _ _ _ _ _ _ _ => trivial
    -- Prove strict monotonicity of lex order!
    have hmono : ∀ (i0 j0 d0 : ℕ) (ys : List (ℕ × ℕ × ℕ × ℕ)),
        strictSortedKeys ((i0, j0, d0, 0) :: ys) = true →
        ∀ t ∈ ys, i0 < t.1 ∨ (i0 = t.1 ∧ (j0 < t.2.1 ∨ (j0 = t.2.1 ∧ d0 < t.2.2.1))) := by
      intro i0 j0 d0 ys
      induction ys generalizing i0 j0 d0 with
      | nil => intro _ t ht; cases ht
      | cons hd tl ih =>
        rcases hd with ⟨a, b, c, w⟩
        intro hs t ht
        simp only [strictSortedKeys, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hs
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hs.1
        · have hnext := ih a b c (by
            cases tl with
            | nil => simp [strictSortedKeys]
            | cons e es =>
              simpa [strictSortedKeys] using hs.2) t ht'
          rcases hs.1 with h1 | ⟨rfl, h2 | ⟨rfl, h3⟩⟩ <;>
          rcases hnext with h4 | ⟨h5, h6 | ⟨h7, h8⟩⟩ <;> omega
    refine List.nodup_cons.mpr ⟨?_, strictSortedKeys_nodup _ (by cases rest with | nil => simp [strictSortedKeys] | cons _ _ => exact h'.2)⟩
    intro hm
    obtain ⟨⟨a, b, c, w⟩, hmem, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    obtain ⟨ha, hb, hc⟩ := heq
    have hstrict := hmono i1 j1 d1 ((i2, j2, d2, w2) :: rest)
      (by simp only [strictSortedKeys, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            decide_eq_true_eq]; exact h')
      (a, b, c, w) hmem
    dsimp only at hstrict
    rw [ha, hb, hc] at hstrict
    omega

theorem strictSortedKeys_nodup_of_mem : ∀ {xs : List (ℕ × ℕ × ℕ × ℕ)},
    strictSortedKeys xs = true →
    ∀ {i j d w1 w2}, (i, j, d, w1) ∈ xs → (i, j, d, w2) ∈ xs → w1 = w2 := by
  intro xs hs
  induction xs with
  | nil => intro _ _ _ _ _ h; cases h
  | cons hd tl ih =>
    have hnd := strictSortedKeys_nodup (hd :: tl) hs
    simp only [List.map_cons, List.nodup_cons] at hnd
    have htl : strictSortedKeys tl = true := by
      cases tl with
      | nil => simp [strictSortedKeys]
      | cons e es => simpa [strictSortedKeys] using (Bool.and_eq_true _ _).mp hs |>.2
    intro i j d w1 w2 h1 h2
    rcases List.mem_cons.mp h1 with h1 | h1
    · rcases List.mem_cons.mp h2 with h2 | h2
      · exact congrArg (fun x => x.2.2.2) (h1.trans h2.symm)
      · exact (hnd.1 (by rw [← h1]; exact List.mem_map.mpr ⟨(i, j, d, w2), h2, rfl⟩)).elim
    · rcases List.mem_cons.mp h2 with h2 | h2
      · exact (hnd.1 (by rw [← h2]; exact List.mem_map.mpr ⟨(i, j, d, w1), h1, rfl⟩)).elim
      · exact ih htl h1 h2

theorem strictSortedNat_nodup : ∀ xs : List ℕ, strictSortedNat xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    simp only [strictSortedNat, Bool.and_eq_true, decide_eq_true_eq] at h
    have hmono : ∀ (x : ℕ) (ys : List ℕ), strictSortedNat (x :: ys) = true → ∀ y ∈ ys, x < y := by
      intro x ys
      induction ys generalizing x with
      | nil => intro _ y hy; cases hy
      | cons c cs ih =>
        intro hs y hy
        simp only [strictSortedNat, Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hs.1
        · have := ih c (by
            cases cs with
            | nil => simp [strictSortedNat]
            | cons e es => simpa [strictSortedNat] using hs.2) y hy'
          omega
    exact List.nodup_cons.mpr
      ⟨fun hm => Nat.lt_irrefl a (hmono a (b :: rest)
        (by simp only [strictSortedNat, Bool.and_eq_true, decide_eq_true_eq]; exact h) a hm),
       strictSortedNat_nodup _ h.2⟩

/-- Exact cardinality of valid triples `(i, j, d)` with `cost[i] + cost[j] + |d - 2| ≤ 4`. -/
theorem card_validTriples_eq (sz : ℕ) (gc : ℕ → ℕ) (cs : List ℕ)
    (hlen : cs.length = sz)
    (hget : ∀ i < sz, cs.getD i 99 = gc i)
    (hle : ∀ i < sz, gc i ≤ 4) :
    ((univ : Finset (Fin sz × Fin sz × Fin 5)).filter
      fun t => gc t.1.val + gc t.2.1.val + PolePaletteCert.absDiff t.2.2.val ≤ 4).card =
    countValidTriples cs := by
  let b (c : ℕ) : ℕ := (univ.filter fun i : Fin sz => gc i.val = c).card
  let dm : ℕ → ℕ | 0 => 1 | 1 => 2 | 2 => 2 | _ => 0
  have hcount : ∀ (L : List ℕ) (a0 a1 a2 a3 a4 : ℕ),
      L.foldl (fun (p0, p1, p2, p3, p4) c =>
        match c with
        | 0 => (p0 + 1, p1, p2, p3, p4)
        | 1 => (p0, p1 + 1, p2, p3, p4)
        | 2 => (p0, p1, p2 + 1, p3, p4)
        | 3 => (p0, p1, p2, p3 + 1, p4)
        | 4 => (p0, p1, p2, p3, p4 + 1)
        | _ => (p0, p1, p2, p3, p4)) (a0, a1, a2, a3, a4) =
      (a0 + L.count 0, a1 + L.count 1, a2 + L.count 2, a3 + L.count 3, a4 + L.count 4) := by
    intro L
    induction L with
    | nil => intros; simp
    | cons x xs ih =>
      intro a0 a1 a2 a3 a4
      simp only [List.foldl_cons, List.count_cons]
      match x with
      | 0 => simp [ih]; omega
      | 1 => simp [ih]; omega
      | 2 => simp [ih]; omega
      | 3 => simp [ih]; omega
      | 4 => simp [ih]; omega
      | x + 5 => simp [ih]
  have hb_eq (c : ℕ) : cs.count c = b c := by
    unfold b
    rw [List.count_eq_length_filter]
    have hmap : cs = (List.finRange sz).map fun i => gc i.val := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        have hi : i < sz := by omega
        have := hget i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
        simpa [List.getElem_finRange] using this
    rw [hmap, List.filter_map, List.length_map]
    have : (univ.filter fun i : Fin sz => gc i.val = c).card =
        ((List.finRange sz).filter fun i => decide (gc i.val = c)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange sz).filter _)]
      congr 1; ext i; rw [List.mem_toFinset, List.mem_filter, Finset.mem_filter]
      simp [List.mem_finRange, decide_eq_true_eq]
    have hfilt : ((List.finRange sz).filter ((fun x => x == c) ∘ fun i => gc i.val)) =
        (List.finRange sz).filter fun i => decide (gc i.val = c) := by
      congr 1
    rw [hfilt, ← this]
  have hsum_eq : ((univ : Finset (Fin sz × Fin sz × Fin 5)).filter
      fun t => gc t.1.val + gc t.2.1.val + PolePaletteCert.absDiff t.2.2.val ≤ 4).card =
      ∑ x ∈ range 5, ∑ y ∈ range 5, ∑ d ∈ range 3,
        if x + y + d ≤ 4 then b x * b y * dm d else 0 := by
    let S := (univ : Finset (Fin sz × Fin sz × Fin 5)).filter
      fun t => gc t.1.val + gc t.2.1.val + PolePaletteCert.absDiff t.2.2.val ≤ 4
    rw [card_eq_sum_card_fiberwise (f := fun t : Fin sz × Fin sz × Fin 5 =>
      (gc t.1.val, gc t.2.1.val, PolePaletteCert.absDiff t.2.2.val)) (t := range 5 ×ˢ range 5 ×ˢ range 3)]
    · rw [show (∑ x ∈ range 5, ∑ y ∈ range 5, ∑ d ∈ range 3,
          if x + y + d ≤ 4 then b x * b y * dm d else 0) =
          ∑ p ∈ range 5 ×ˢ range 5 ×ˢ range 3,
            if p.1 + p.2.1 + p.2.2 ≤ 4 then b p.1 * b p.2.1 * dm p.2.2 else 0 by
        rw [sum_product]; apply sum_congr rfl; intro x _; rw [sum_product]]
      apply sum_congr rfl; rintro ⟨x, y, d⟩ hp
      rw [mem_product, mem_product, mem_range, mem_range, mem_range] at hp
      obtain ⟨hx, hy, hd⟩ := hp
      by_cases hxy : x + y + d ≤ 4
      · rw [if_pos hxy]
        let FX := univ.filter fun i : Fin sz => gc i.val = x
        let FY := univ.filter fun j : Fin sz => gc j.val = y
        let FD := univ.filter fun z : Fin 5 => PolePaletteCert.absDiff z.val = d
        have hfd : FD.card = dm d := by
          dsimp [FD, dm]
          rcases d with _ | _ | _ | d
          · decide
          · decide
          · decide
          · exact absurd hd (Nat.not_lt_of_ge (Nat.le_add_left 3 d))
        have hcard : (S.filter fun t => (gc t.1.val, gc t.2.1.val, PolePaletteCert.absDiff t.2.2.val) = (x, y, d)).card =
            (FX ×ˢ FY ×ˢ FD).card := by
          congr 1; ext ⟨i, j, z⟩
          simp only [S, FX, FY, FD, mem_filter, mem_univ, true_and, mem_product, Prod.mk.injEq]
          constructor
          · rintro ⟨_, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
          · rintro ⟨rfl, rfl, rfl⟩; exact ⟨hxy, rfl, rfl, rfl⟩
        rw [hcard, card_product, card_product, hfd]; simp [FX, FY, b, mul_assoc]
      · rw [if_neg hxy]
        apply card_eq_zero.mpr; ext ⟨i, j, z⟩
        simp only [S, mem_filter, mem_univ, true_and, Prod.mk.injEq, notMem_empty, iff_false]
        rintro ⟨h1, rfl, rfl, rfl⟩; exact hxy h1
    · rintro ⟨i, j, z⟩ _
      have hi := hle i.val i.isLt
      have hj := hle j.val j.isLt
      have hz : PolePaletteCert.absDiff z.val < 3 := by
        have := z.isLt; unfold PolePaletteCert.absDiff; split_ifs <;> omega
      exact mem_coe.mpr (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),
        mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj), mem_range.mpr hz⟩⟩)
  rw [hsum_eq]
  unfold countValidTriples
  have hmatch_eq : ∀ res : ℕ × ℕ × ℕ × ℕ × ℕ, res = (b 0, b 1, b 2, b 3, b 4) →
      (∑ x ∈ range 5, ∑ y ∈ range 5, ∑ d ∈ range 3,
        if x + y + d ≤ 4 then b x * b y * dm d else 0) =
      (match res with
      | (b0, b1, b2, b3, b4) =>
        let c := fun | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => 0
        let dm' := fun | 0 => 1 | 1 => 2 | 2 => 2 | _ => 0
        (List.range 5).foldl (fun acc x =>
          (List.range 5).foldl (fun acc2 y =>
            (List.range 3).foldl (fun acc3 d =>
              if x + y + d ≤ 4 then acc3 + c x * c y * dm' d else acc3) acc2) acc) 0) := by
    rintro _ rfl
    dsimp only
    simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
      sum_range_succ, range_zero, sum_empty, zero_add, dm, reduceCtorEq, ↓reduceIte,
      show 0 + 0 + 0 ≤ 4 by decide, show 0 + 0 + 1 ≤ 4 by decide, show 0 + 0 + 2 ≤ 4 by decide,
      show 0 + 1 + 0 ≤ 4 by decide, show 0 + 1 + 1 ≤ 4 by decide, show 0 + 1 + 2 ≤ 4 by decide,
      show 0 + 2 + 0 ≤ 4 by decide, show 0 + 2 + 1 ≤ 4 by decide, show 0 + 2 + 2 ≤ 4 by decide,
      show 0 + 3 + 0 ≤ 4 by decide, show 0 + 3 + 1 ≤ 4 by decide, show ¬(0 + 3 + 2 ≤ 4) by decide,
      show 0 + 4 + 0 ≤ 4 by decide, show ¬(0 + 4 + 1 ≤ 4) by decide, show ¬(0 + 4 + 2 ≤ 4) by decide,
      show 1 + 0 + 0 ≤ 4 by decide, show 1 + 0 + 1 ≤ 4 by decide, show 1 + 0 + 2 ≤ 4 by decide,
      show 1 + 1 + 0 ≤ 4 by decide, show 1 + 1 + 1 ≤ 4 by decide, show 1 + 1 + 2 ≤ 4 by decide,
      show 1 + 2 + 0 ≤ 4 by decide, show 1 + 2 + 1 ≤ 4 by decide, show ¬(1 + 2 + 2 ≤ 4) by decide,
      show 1 + 3 + 0 ≤ 4 by decide, show ¬(1 + 3 + 1 ≤ 4) by decide, show ¬(1 + 3 + 2 ≤ 4) by decide,
      show ¬(1 + 4 + 0 ≤ 4) by decide, show ¬(1 + 4 + 1 ≤ 4) by decide, show ¬(1 + 4 + 2 ≤ 4) by decide,
      show 2 + 0 + 0 ≤ 4 by decide, show 2 + 0 + 1 ≤ 4 by decide, show 2 + 0 + 2 ≤ 4 by decide,
      show 2 + 1 + 0 ≤ 4 by decide, show 2 + 1 + 1 ≤ 4 by decide, show ¬(2 + 1 + 2 ≤ 4) by decide,
      show 2 + 2 + 0 ≤ 4 by decide, show ¬(2 + 2 + 1 ≤ 4) by decide, show ¬(2 + 2 + 2 ≤ 4) by decide,
      show ¬(2 + 3 + 0 ≤ 4) by decide, show ¬(2 + 3 + 1 ≤ 4) by decide, show ¬(2 + 3 + 2 ≤ 4) by decide,
      show ¬(2 + 4 + 0 ≤ 4) by decide, show ¬(2 + 4 + 1 ≤ 4) by decide, show ¬(2 + 4 + 2 ≤ 4) by decide,
      show 3 + 0 + 0 ≤ 4 by decide, show 3 + 0 + 1 ≤ 4 by decide, show ¬(3 + 0 + 2 ≤ 4) by decide,
      show 3 + 1 + 0 ≤ 4 by decide, show ¬(3 + 1 + 1 ≤ 4) by decide, show ¬(3 + 1 + 2 ≤ 4) by decide,
      show ¬(3 + 2 + 0 ≤ 4) by decide, show ¬(3 + 2 + 1 ≤ 4) by decide, show ¬(3 + 2 + 2 ≤ 4) by decide,
      show ¬(3 + 3 + 0 ≤ 4) by decide, show ¬(3 + 3 + 1 ≤ 4) by decide, show ¬(3 + 3 + 2 ≤ 4) by decide,
      show ¬(3 + 4 + 0 ≤ 4) by decide, show ¬(3 + 4 + 1 ≤ 4) by decide, show ¬(3 + 4 + 2 ≤ 4) by decide,
      show 4 + 0 + 0 ≤ 4 by decide, show ¬(4 + 0 + 1 ≤ 4) by decide, show ¬(4 + 0 + 2 ≤ 4) by decide,
      show ¬(4 + 1 + 0 ≤ 4) by decide, show ¬(4 + 1 + 1 ≤ 4) by decide, show ¬(4 + 1 + 2 ≤ 4) by decide,
      show ¬(4 + 2 + 0 ≤ 4) by decide, show ¬(4 + 2 + 1 ≤ 4) by decide, show ¬(4 + 2 + 2 ≤ 4) by decide,
      show ¬(4 + 3 + 0 ≤ 4) by decide, show ¬(4 + 3 + 1 ≤ 4) by decide, show ¬(4 + 3 + 2 ≤ 4) by decide,
      show ¬(4 + 4 + 0 ≤ 4) by decide, show ¬(4 + 4 + 1 ≤ 4) by decide, show ¬(4 + 4 + 2 ≤ 4) by decide]
    ring
  exact hmatch_eq _ (by
    have h0 := hcount cs 0 0 0 0 0
    simp only [zero_add, hb_eq] at h0
    exact (congrArg (fun f => cs.foldl f (0, 0, 0, 0, 0)) (by
      funext ⟨a0, a1, a2, a3, a4⟩ c
      rcases c with _ | _ | _ | _ | _ | _ <;> rfl)).trans h0)

/-! ## 5. Soundness of `checkFreqEq`, `checkTransMeta`, `sumVol`, `sumPop`, and `cutoffs` -/

theorem sum_foldl_set!_eq {szN : ℕ} (gfP : ℕ → ℕ)
    (tbl : List (ℕ × ℕ × ℕ × ℕ)) (htbl : ∀ t ∈ tbl, t.2.2.2 < szN)
    (oid : ℕ) (hoid : oid < szN) :
    (tbl.foldl (fun a (i, j, _, o) => a.set! o (a.getD o 0 + gfP i * gfP j))
      (Array.replicate szN 0)).getD oid 0 =
    (tbl.map fun (i, j, _, o) => if o = oid then gfP i * gfP j else 0).sum := by
  suffices ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (acc : Array ℕ),
      acc.size = szN → (∀ t ∈ L, t.2.2.2 < szN) →
      (L.foldl (fun a (i, j, _, o) => a.set! o (a.getD o 0 + gfP i * gfP j)) acc).getD oid 0 =
      acc.getD oid 0 + (L.map fun (i, j, _, o) => if o = oid then gfP i * gfP j else 0).sum by
    have h0 := this tbl (Array.replicate szN 0) (Array.size_replicate) htbl
    have hget0 : (Array.replicate szN 0).getD oid 0 = 0 := by
      simp [Array.getD, hoid]
    simpa [hget0] using h0
  intro L
  induction L with
  | nil => intro acc _ _; simp
  | cons hd tl ih =>
    rcases hd with ⟨i, j, d, o⟩
    intro acc hsz hL
    have ho : o < szN := hL (i, j, d, o) (List.mem_cons_self)
    have hsz' : (acc.set! o (acc.getD o 0 + gfP i * gfP j)).size = szN := by
      simp [Array.set!_eq_setIfInBounds, hsz]
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ hsz' (fun t ht => hL t (List.mem_cons_of_mem _ ht))]
    have hget : (acc.set! o (acc.getD o 0 + gfP i * gfP j)).getD oid 0 =
        acc.getD oid 0 + (if o = oid then gfP i * gfP j else 0) := by
      simp only [Array.set!_eq_setIfInBounds, Array.getD, Array.size_setIfInBounds]
      by_cases he : o = oid
      · subst he; simp [hsz, hoid]
      · simp [he, hsz, hoid]
    rw [hget]; ring

theorem checkFreqEq_sound {szN : ℕ} {gfP gfN : ℕ → ℕ} {tbl : List (ℕ × ℕ × ℕ × ℕ)}
    (h : checkFreqEq gfP gfN szN tbl = true)
    (htbl : ∀ t ∈ tbl, t.2.2.2 < szN)
    {oid : ℕ} (hoid : oid < szN) :
    gfN oid = (tbl.map fun (i, j, _, o) => if o = oid then gfP i * gfP j else 0).sum := by
  simp only [checkFreqEq, List.all_eq_true, beq_iff_eq] at h
  have := h oid (List.mem_range.mpr hoid)
  rw [sum_foldl_set!_eq gfP tbl htbl oid hoid] at this
  exact this.symm

/-- Helper turning `checkBoundRange` into pointwise `encodes` + `sum ≤ bound`. -/
theorem checkBoundRange_sound {gt : ℕ → Tab} {lo hi bound : ℕ}
    (h : checkBoundRange gt lo hi bound = true) {i : ℕ} (h1 : lo ≤ i) (h2 : i < hi) :
    checkTabBound4 (gt i) bound = true := by
  have hgo : ∀ k a, (checkBoundRange.go gt bound k a = true) →
      ∀ j, a ≤ j → j < a + k → checkTabBound4 (gt j) bound = true := by
    intro k
    induction k with
    | zero => intro a _ j hja hj; omega
    | succ k ih =>
      intro a hk j hja hj
      rw [checkBoundRange.go] at hk
      simp only [Bool.and_eq_true] at hk
      by_cases he : j = a
      · subst he; exact hk.1
      · exact ih (a + 1) hk.2 j (by omega) (by omega)
  unfold checkBoundRange at h
  exact hgo (hi - lo) lo h i h1 (by omega)

theorem sum_encodes_le_of_tabBound {k : ℕ} {t : Tab} {d : DVec k} {bound : ℕ}
    (ht : checkTabBound4 t bound = true) (he : encodesTab t d) :
    ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount d u s ≤ bound := by
  intro u hu
  simp only [checkTabBound4, Bool.and_eq_true] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  have hp : checkPolyBound4 (t.get u) bound = true := by
    interval_cases u <;> dsimp only [Tab.get] <;> assumption
  obtain ⟨f, hfe, _, hsum⟩ := checkPolyBound4_sound hp
  have heq : ∀ s ∈ range (MAXS + 1), selCount d u s = f s := fun s hs => by
    have hs' : s ≤ MAXS := by rw [mem_range] at hs; omega
    rw [← encodes_coeff (he u hu) hs', encodes_coeff hfe hs']
  rwa [sum_congr rfl heq]

/-- Soundness of the level-5 `getTab5` bound directly from `LevelSpec 4` (`6 * (2^31)^2 < 2^65`). -/
theorem sum_mergeFast_le {tL tR : Tab} {dL dR : DVec 4} (d : Fin 5) {bound : ℕ}
    (hL : encodesTab tL dL) (hR : encodesTab tR dR)
    (hbL : ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount dL u s ≤ bound)
    (hbR : ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount dR u s ≤ bound)
    (hcap : 6 * (bound * bound) < BASE) :
    ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount (k := 5) (d, dL, dR) u s ≤ 6 * (bound * bound) := by
  intro u hu
  have hconv_sum (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
      (∑ s ∈ range (MAXS + 1),
        if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
          conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b) else 0) ≤ bound * bound := by
    by_cases hcond : a ≤ u ∧ b ≤ u
    · calc ∑ s ∈ range (MAXS + 1), (if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
              conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b) else 0)
          ≤ ∑ k ∈ range (MAXS + 1), conv (selCount dL (u - a)) (selCount dR (u - b)) k := by
              calc _ ≤ ∑ s ∈ Ico (a + b) (MAXS + 1),
                        conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b) := by
                      apply le_of_eq
                      rw [← sum_filter]; apply sum_congr _ (fun _ _ => rfl)
                      ext s; simp only [mem_filter, mem_range, mem_Ico, hcond, true_and]; omega
                _ = ∑ k ∈ range (MAXS + 1 - (a + b)),
                        conv (selCount dL (u - a)) (selCount dR (u - b)) k := by
                      refine sum_bij (fun s _ => s - a - b) ?_ ?_ ?_ ?_
                      · intro s hs; rw [mem_Ico] at hs; rw [mem_range]; omega
                      · intro s1 h1 s2 h2 he; rw [mem_Ico] at h1 h2; omega
                      · intro k hk; rw [mem_range] at hk
                        exact ⟨k + a + b, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                      · intro _ _; rfl
                _ ≤ ∑ k ∈ range (MAXS + 1),
                        conv (selCount dL (u - a)) (selCount dR (u - b)) k :=
                      sum_le_sum_of_subset (range_mono (by omega))
        _ ≤ (∑ i ∈ range (MAXS + 1), selCount dL (u - a) i) *
            (∑ j ∈ range (MAXS + 1), selCount dR (u - b) j) := by
              have hsc : ∀ (M : ℕ) (f g : ℕ → ℕ),
                  ∑ k ∈ range (M + 1), conv f g k ≤
                    (∑ i ∈ range (M + 1), f i) * (∑ j ∈ range (M + 1), g j) := by
                intro M f g
                rw [sum_mul_sum]
                calc ∑ k ∈ range (M + 1), ∑ i ∈ range (k + 1), f i * g (k - i)
                    = ∑ p ∈ (range (M + 1)).sigma (fun k => range (k + 1)), f p.2 * g (p.1 - p.2) := by
                        rw [sum_sigma]
                  _ = ∑ q ∈ ((range (M + 1)).sigma (fun k => range (k + 1))).image
                        (fun p => (p.2, p.1 - p.2)), f q.1 * g q.2 := by
                        rw [sum_image]
                        rintro ⟨k1, i1⟩ h1 ⟨k2, i2⟩ h2 he
                        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at h1 h2
                        obtain ⟨hi, hd⟩ := Prod.mk.inj he
                        exact Sigma.ext (by omega) (heq_of_eq hi)
                  _ ≤ ∑ q ∈ range (M + 1) ×ˢ range (M + 1), f q.1 * g q.2 := by
                        apply sum_le_sum_of_subset
                        intro q hq; obtain ⟨⟨k, i⟩, hki, rfl⟩ := mem_image.mp hq
                        have hk1 : k < M + 1 := mem_range.mp (mem_sigma.mp hki).1
                        have hi1 : i < k + 1 := mem_range.mp (mem_sigma.mp hki).2
                        dsimp only
                        exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
                  _ = ∑ i ∈ range (M + 1), ∑ j ∈ range (M + 1), f i * g j := by rw [sum_product]
              exact hsc MAXS (selCount dL (u - a)) (selCount dR (u - b))
        _ ≤ bound * bound := Nat.mul_le_mul (hbL (u - a) (by omega)) (hbR (u - b) (by omega))
    · simp only [show ∀ s, ¬(a ≤ u ∧ b ≤ u ∧ a + b ≤ s) from fun _ h => hcond ⟨h.1, h.2.1⟩,
        ↓reduceIte, sum_const_zero, Nat.zero_le]
  simp_rw [selCount_succ d dL dR u]
  have hterm_le (a b m : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
      (∑ s ∈ range (MAXS + 1),
        if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
          m * conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b) else 0) ≤
        m * (bound * bound) := by
    have hrew : (∑ s ∈ range (MAXS + 1),
        if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
          m * conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b) else 0) =
        m * (∑ s ∈ range (MAXS + 1),
        if a ≤ u ∧ b ≤ u ∧ a + b ≤ s then
          conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b) else 0) := by
      rw [mul_sum]; apply sum_congr rfl; intro s _; split_ifs <;> simp
    rw [hrew]
    exact Nat.mul_le_mul_left m (hconv_sum a b ha hb)
  have := d.isLt
  interval_cases hd : d.val
  · simp only [choices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact (hterm_le 0 2 1 (by decide) (by decide)).trans (by omega)
  · simp only [choices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sum_add_distrib]
    have c1 := hterm_le 0 1 2 (by decide) (by decide)
    have c2 := hterm_le 1 2 2 (by decide) (by decide)
    omega
  · simp only [choices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sum_add_distrib]
    have c1 := hterm_le 0 0 1 (by decide) (by decide)
    have c2 := hterm_le 1 1 4 (by decide) (by decide)
    have c3 := hterm_le 2 2 1 (by decide) (by decide)
    have hadd3 : ∀ {x y z a b c : ℕ}, x ≤ a → y ≤ b → z ≤ c → x + (y + z) ≤ a + (b + c) :=
      fun hx hy hz => Nat.add_le_add hx (Nat.add_le_add hy hz)
    have h := hadd3 c1 c2 c3
    rw [show 1 * (bound * bound) + (4 * (bound * bound) + 1 * (bound * bound)) =
      6 * (bound * bound) by ring] at h
    exact h
  · simp only [choices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sum_add_distrib]
    have c1 := hterm_le 1 0 2 (by decide) (by decide)
    have c2 := hterm_le 2 1 2 (by decide) (by decide)
    exact (add_le_add c1 c2).trans (by
      rw [show 2 * (bound * bound) + 2 * (bound * bound) = 4 * (bound * bound) by ring]
      exact Nat.mul_le_mul_right _ (by decide))
  · simp only [choices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact (hterm_le 2 0 1 (by decide) (by decide)).trans (by omega)

/-! ## 6. Concrete level specs `0..5` and root bundles (`top256`, `top255`, `topBLS`) -/

private theorem cost0_len : cost0List.length = sz0 := by decide
private theorem cost1_len : cost1List.length = sz1 := by decide
private theorem cost2_len : cost2List.length = sz2 := by decide
private theorem cost3_len : cost3List.length = sz3 := by decide
private theorem cost4_len : cost4List.length = sz4 := by decide

private theorem cost0_get : ∀ i < sz0, cost0List.getD i 99 = getCost0 i := by decide +kernel
private theorem cost1_get : ∀ i < sz1, cost1List.getD i 99 = getCost1 i := by decide +kernel
private theorem cost2_get : ∀ i < sz2, cost2List.getD i 99 = getCost2 i := by decide +kernel
private theorem cost3_get : ∀ i < sz3, cost3List.getD i 99 = getCost3 i := by decide +kernel
private theorem cost4_get : ∀ i < sz4, cost4List.getD i 99 = getCost4 i := by decide +kernel

private theorem costs_le4_all :
    (∀ i < sz0, getCost0 i ≤ 4) ∧ (∀ i < sz1, getCost1 i ≤ 4) ∧
    (∀ i < sz2, getCost2 i ≤ 4) ∧ (∀ i < sz3, getCost3 i ≤ 4) ∧
    (∀ i < sz4, getCost4 i ≤ 4) ∧ (∀ i < sz5, getCost5 i ≤ 4) := by
  have h := ok_costs_le4
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hg (L : List ℕ) (sz : ℕ) (gc : ℕ → ℕ) (hl : L.length = sz)
      (hget : ∀ i < sz, L.getD i 99 = gc i) (hall : ∀ x ∈ L, x ≤ 4) :
      ∀ i < sz, gc i ≤ 4 := by
    intro i hi
    rw [← hget i hi]
    have hlt : i < L.length := by omega
    have : L.getD i 99 = L[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [this]; exact hall _ (List.getElem_mem hlt)
  refine ⟨hg _ _ _ cost0_len cost0_get h.1.1.1.1.1,
    hg _ _ _ cost1_len cost1_get h.1.1.1.1.2,
    hg _ _ _ cost2_len cost2_get h.1.1.1.2,
    hg _ _ _ cost3_len cost3_get h.1.1.2,
    hg _ _ _ cost4_len cost4_get h.1.2, ?_⟩
  intro i hi
  have hc5 := ok_trans4_cre_meta
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc5
  exact (hc5 i (List.mem_range.mpr hi)).2

/-- Weaker, exact `LevelSpec`: maps every `d` with `dCost d ≤ 4` to `Option (Fin sz)`:
`none` means `selCount d u s = 0` everywhere, `some oid` means `getTab oid` encodes `selCount d`! -/
structure LevelSpecOpt (k sz : ℕ) (gc gf : ℕ → ℕ) (gt : ℕ → Tab) (bound : ℕ) : Type where
  rep : DVec k → Option ℕ
  rep_lt : ∀ d oid, dCost d ≤ 4 → rep d = some oid → oid < sz
  rep_none : ∀ d, dCost d ≤ 4 → rep d = none → ∀ u < 8, ∀ s, selCount d u s = 0
  cost_eq : ∀ d oid, dCost d ≤ 4 → rep d = some oid → gc oid = dCost d
  enc : ∀ d oid, dCost d ≤ 4 → rep d = some oid → encodesTab (gt oid) d
  bound_le : ∀ d oid, dCost d ≤ 4 → rep d = some oid →
    ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount d u s ≤ bound
  freq_eq : ∀ oid < sz,
    ((univ : Finset (DVec k)).filter fun d => dCost d ≤ 4 ∧ rep d = some oid).card = gf oid

/-- Projection helpers on `DVec (k + 1)` that avoid invalid tuple projections on the recursive `DVec`. -/
private def dHead {k : ℕ} : DVec (k + 1) → Fin 5 | (d, _, _) => d
private def dLeft {k : ℕ} : DVec (k + 1) → DVec k | (_, l, _) => l
private def dRight {k : ℕ} : DVec (k + 1) → DVec k | (_, _, r) => r
private def dMk {k : ℕ} (d : Fin 5) (l r : DVec k) : DVec (k + 1) := (d, l, r)

private theorem checkTransEq_mem {gtP gtN : ℕ → Tab} {tbl : List (ℕ × ℕ × ℕ × ℕ)}
    (h : checkTransEq gtP gtN tbl = true) :
    ∀ t ∈ tbl, mergeFast (gtP t.1) (gtP t.2.1) t.2.2.1 = gtN t.2.2.2 := by
  intro ⟨i, j, d, oid⟩ hm
  simp only [checkTransEq, List.all_eq_true, beq_iff_eq] at h
  exact h (i, j, d, oid) hm

/-- Step lemma for `LevelSpecOpt` when `trans` covers ALL nonempty pairs (for `k ≥ 1`, all valid
pairs are nonempty; for `k = 0`, the 4 missing pairs have `mergeFast = {}`). -/
noncomputable def levelSpecOpt_step {k szP szN bP bN : ℕ}
    {gcP gfP : ℕ → ℕ} {gtP : ℕ → Tab}
    {gcN gfN : ℕ → ℕ} {gtN : ℕ → Tab}
    {tbl : List (ℕ × ℕ × ℕ × ℕ)}
    (hk : k ≤ 4)
    (hprev : LevelSpecOpt k szP gcP gfP gtP bP)
    (hcap : 6 * (bP * bP) < BASE)
    (hsort : strictSortedKeys tbl = true)
    (hmeta : checkTransMeta szP szN gcP gcN tbl = true)
    (hcov : ∀ i j d, i < szP → j < szP → d < 5 → gcP i + gcP j + PolePaletteCert.absDiff d ≤ 4 →
      (∃ oid, (i, j, d, oid) ∈ tbl) ∨ mergeFast (gtP i) (gtP j) d = {})
    (heq : ∀ t ∈ tbl, mergeFast (gtP t.1) (gtP t.2.1) t.2.2.1 = gtN t.2.2.2)
    (hfreq : checkFreqEq gfP gfN szN tbl = true)
    (hbN : ∀ (dd : Fin 5) (dL dR : DVec k) (i j oid : ℕ), dCost (k := k + 1) (dd, dL, dR) ≤ 4 →
      hprev.rep dL = some i → hprev.rep dR = some j →
      (i, j, dd.val, oid) ∈ tbl → oid < szN →
      encodesTab (gtN oid) (k := k + 1) (dd, dL, dR) →
      ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount (k := k + 1) (dd, dL, dR) u s ≤ bN) :
    LevelSpecOpt (k + 1) szN gcN gfN gtN bN := by
  classical
  have hmeta_mem : ∀ t ∈ tbl, t.1 < szP ∧ t.2.1 < szP ∧ t.2.2.2 < szN ∧ t.2.2.1 < 5 ∧
      gcP t.1 + gcP t.2.1 + PolePaletteCert.absDiff t.2.2.1 ≤ 4 ∧
      gcN t.2.2.2 = gcP t.1 + gcP t.2.1 + PolePaletteCert.absDiff t.2.2.1 := by
    intro ⟨i, j, d, oid⟩ hm
    simp only [checkTransMeta, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hmeta
    have := hmeta (i, j, d, oid) hm
    exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  have hnd : (tbl.map fun t => (t.1, t.2.1, t.2.2.1)).Nodup := strictSortedKeys_nodup tbl hsort
  have hsel_zero_of_none (d : Fin 5) (dL dR : DVec k)
      (h : (∀ u < 8, ∀ s, selCount dL u s = 0) ∨ (∀ u < 8, ∀ s, selCount dR u s = 0)) :
      ∀ u < 8, ∀ s, selCount (k := k + 1) (d, dL, dR) u s = 0 := by
    intro u hu s
    rw [selCount_succ]
    apply List.sum_eq_zero; intro x hx
    obtain ⟨⟨a, b, mult⟩, _, rfl⟩ := List.mem_map.mp hx
    dsimp only
    by_cases hcond : a ≤ u ∧ b ≤ u ∧ a + b ≤ s
    · rw [if_pos hcond]
      have : conv (selCount dL (u - a)) (selCount dR (u - b)) (s - a - b) = 0 := by
        apply sum_eq_zero; intro i _
        rcases h with hL | hR
        · rw [hL (u - a) (by omega), zero_mul]
        · rw [hR (u - b) (by omega), mul_zero]
      rw [this, mul_zero]
    · exact if_neg hcond
  let repN (dVec : DVec (k + 1)) : Option ℕ :=
    match dVec with
    | (d, dL, dR) =>
      match hprev.rep dL, hprev.rep dR with
      | some i, some j =>
        if h : ∃ oid, (i, j, d.val, oid) ∈ tbl then some h.choose else none
      | _, _ => none
  have hmem_of_some : ∀ (dd : Fin 5) (dL dR : DVec k) oid,
      dCost (k := k + 1) (dd, dL, dR) ≤ 4 → repN (dd, dL, dR) = some oid →
      ∃ i j, hprev.rep dL = some i ∧ hprev.rep dR = some j ∧
        (i, j, dd.val, oid) ∈ tbl := by
    intro dd dL dR oid _ hr
    dsimp only [repN] at hr
    cases hL : hprev.rep dL with
    | none => simp [hL] at hr
    | some i =>
      cases hR : hprev.rep dR with
      | none => simp [hL, hR] at hr
      | some j =>
        simp only [hL, hR] at hr
        split_ifs at hr with hex
        · have he := Option.some.inj hr; subst he
          exact ⟨i, j, rfl, rfl, hex.choose_spec⟩
  have hrep_lt : ∀ dVec oid, dCost dVec ≤ 4 → repN dVec = some oid → oid < szN := by
    rintro ⟨dd, dL, dR⟩ oid hc hr
    obtain ⟨_, _, _, _, hm⟩ := hmem_of_some dd dL dR oid hc hr
    exact (hmeta_mem _ hm).2.2.1
  have hcost_eq : ∀ dVec oid, dCost dVec ≤ 4 → repN dVec = some oid → gcN oid = dCost dVec := by
    rintro ⟨dd, dL, dR⟩ oid hc hr
    simp only [dCost] at hc ⊢
    obtain ⟨i, j, hL, hR, hm⟩ := hmem_of_some dd dL dR oid hc hr
    have h := (hmeta_mem _ hm).2.2.2.2.2
    rw [hprev.cost_eq dL i (by omega) hL, hprev.cost_eq dR j (by omega) hR] at h
    exact h
  have henc : ∀ dVec oid, dCost dVec ≤ 4 → repN dVec = some oid → encodesTab (gtN oid) dVec := by
    rintro ⟨dd, dL, dR⟩ oid hc hr
    simp only [dCost] at hc
    obtain ⟨i, j, hL, hR, hm⟩ := hmem_of_some dd dL dR oid hc hr
    rw [← heq _ hm]
    exact encodes_mergeFast dd hk (hprev.enc dL i (by omega) hL) (hprev.enc dR j (by omega) hR)
      (hprev.bound_le dL i (by omega) hL) (hprev.bound_le dR j (by omega) hR) hcap
  have hbound : ∀ dVec oid, dCost dVec ≤ 4 → repN dVec = some oid →
      ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount dVec u s ≤ bN := by
    rintro ⟨dd, dL, dR⟩ oid hc hr
    obtain ⟨i, j, hL, hR, hm⟩ := hmem_of_some dd dL dR oid hc hr
    exact hbN dd dL dR i j oid hc hL hR hm (hrep_lt (dd, dL, dR) oid hc hr)
      (henc (dd, dL, dR) oid hc hr)
  have hnone : ∀ dVec, dCost dVec ≤ 4 → repN dVec = none → ∀ u < 8, ∀ s, selCount dVec u s = 0 := by
    rintro ⟨d, dL, dR⟩ hc hr
    simp only [dCost] at hc
    dsimp only [repN] at hr
    cases hL : hprev.rep dL with
    | none => exact hsel_zero_of_none d dL dR (Or.inl (hprev.rep_none dL (by omega) hL))
    | some i =>
      cases hR : hprev.rep dR with
      | none => exact hsel_zero_of_none d dL dR (Or.inr (hprev.rep_none dR (by omega) hR))
      | some j =>
        simp only [hL, hR] at hr
        split_ifs at hr with hex
        · have hcost : gcP i + gcP j + PolePaletteCert.absDiff d.val ≤ 4 := by
            rw [hprev.cost_eq dL i (by omega) hL, hprev.cost_eq dR j (by omega) hR]
            change dCost dL + dCost dR + PolePaletteTree.absDiff d.val ≤ 4 at hc ⊢
            exact hc
          have hm_empty : mergeFast (gtP i) (gtP j) d.val = {} :=
            (hcov i j d.val (hprev.rep_lt dL i (by omega) hL) (hprev.rep_lt dR j (by omega) hR)
              d.isLt hcost).resolve_left hex
          have he := encodes_mergeFast d hk (hprev.enc dL i (by omega) hL)
            (hprev.enc dR j (by omega) hR) (hprev.bound_le dL i (by omega) hL)
            (hprev.bound_le dR j (by omega) hR) hcap
          intro u hu s
          by_cases hs : s ≤ MAXS
          · have hz := encodes_coeff (he u hu) hs
            rw [hm_empty] at hz
            have : ({} : Tab).get u = 0 := by interval_cases u <;> rfl
            rw [this] at hz; simpa using hz.symm
          · exact (he u hu).2.1 s (by omega)
  refine ⟨repN, hrep_lt, hnone, hcost_eq, henc, hbound, ?_⟩
  intro oid hoid
  have hsum_tbl : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)), (∀ t ∈ L, t ∈ tbl) →
      (L.map fun t => (t.1, t.2.1, t.2.2.1)).Nodup →
      ((univ : Finset (DVec (k + 1))).filter fun dVec =>
        dCost dVec ≤ 4 ∧ ∃ i j, hprev.rep (dLeft dVec) = some i ∧ hprev.rep (dRight dVec) = some j ∧
          (i, j, (dHead dVec).val, oid) ∈ L).card =
      (L.map fun (i, j, _, o) => if o = oid then gfP i * gfP j else 0).sum := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons hd tl ih =>
      rcases hd with ⟨i, j, d, o⟩
      intro hsub' hnd'
      simp only [List.map_cons, List.nodup_cons] at hnd'
      have hmt := hmeta_mem _ (hsub' (i, j, d, o) List.mem_cons_self)
      have hsub_tl : ∀ t ∈ tl, t ∈ tbl := fun t ht => hsub' t (List.mem_cons_of_mem _ ht)
      let A := (univ : Finset (DVec (k + 1))).filter fun dVec =>
        dCost dVec ≤ 4 ∧ hprev.rep (dLeft dVec) = some i ∧ hprev.rep (dRight dVec) = some j ∧
          (dHead dVec).val = d ∧ o = oid
      let B := (univ : Finset (DVec (k + 1))).filter fun dVec =>
        dCost dVec ≤ 4 ∧ ∃ i' j', hprev.rep (dLeft dVec) = some i' ∧ hprev.rep (dRight dVec) = some j' ∧
          (i', j', (dHead dVec).val, oid) ∈ tl
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro dVec h1 h2
        obtain ⟨_, hi, hj, hd', _⟩ := (mem_filter.mp h1).2
        obtain ⟨_, i', j', hi', hj', hm'⟩ := (mem_filter.mp h2).2
        have h1i : i' = i := Option.some.inj (hi'.symm.trans hi)
        have h1j : j' = j := Option.some.inj (hj'.symm.trans hj)
        subst h1i; subst h1j; rw [hd'] at hm'
        exact hnd'.1 (List.mem_map.mpr ⟨_, hm', rfl⟩)
      have hunion : ((univ : Finset (DVec (k + 1))).filter fun dVec =>
          dCost dVec ≤ 4 ∧ ∃ i' j', hprev.rep (dLeft dVec) = some i' ∧ hprev.rep (dRight dVec) = some j' ∧
            (i', j', (dHead dVec).val, oid) ∈ (i, j, d, o) :: tl) = A ∪ B := by
        ext dVec
        simp only [A, B, mem_union, mem_filter, mem_univ, true_and, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ⟨hc, i', j', hi', hj', ⟨rfl, rfl, hd', ho'⟩ | htl'⟩
          · exact Or.inl ⟨hc, hi', hj', hd', ho'.symm⟩
          · exact Or.inr ⟨hc, i', j', hi', hj', htl'⟩
        · rintro (⟨hc, hi', hj', hd', ho'⟩ | ⟨hc, i', j', hi', hj', htl'⟩)
          · exact ⟨hc, i, j, hi', hj', Or.inl ⟨rfl, rfl, hd', ho'.symm⟩⟩
          · exact ⟨hc, i', j', hi', hj', Or.inr htl'⟩
      have hA : A.card = if o = oid then gfP i * gfP j else 0 := by
        split_ifs with ho
        · let Fi := (univ : Finset (DVec k)).filter fun dL => dCost dL ≤ 4 ∧ hprev.rep dL = some i
          let Fj := (univ : Finset (DVec k)).filter fun dR => dCost dR ≤ 4 ∧ hprev.rep dR = some j
          have hbij : A.card = (Fi ×ˢ Fj).card := by
            refine card_bij (fun p _ => (dLeft p, dRight p)) ?_ ?_ ?_
            · intro dVec h1
              obtain ⟨hc, hi, hj, _, _⟩ := (mem_filter.mp h1).2
              rcases dVec with ⟨dd, dL, dR⟩
              change dCost dL + dCost dR + PolePaletteTree.absDiff dd.val ≤ 4 at hc
              have hcL : dCost dL ≤ 4 := by omega
              have hcR : dCost dR ≤ 4 := by omega
              dsimp only [dLeft, dRight] at hi hj ⊢
              exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcL, hi⟩,
                mem_filter.mpr ⟨mem_univ _, hcR, hj⟩⟩
            · intro a1 h1 a2 h2 heq'
              have hd1 := (mem_filter.mp h1).2.2.2.2.1
              have hd2 := (mem_filter.mp h2).2.2.2.2.1
              rcases a1 with ⟨d1, l1, r1⟩
              rcases a2 with ⟨d2, l2, r2⟩
              dsimp only [dHead, dLeft, dRight] at hd1 hd2 heq'
              obtain ⟨hl, hr⟩ := Prod.mk.inj heq'
              exact Prod.ext (Fin.ext (hd1.trans hd2.symm)) (Prod.ext hl hr)
            · rintro ⟨dL, dR⟩ hy
              obtain ⟨hL', hR'⟩ := mem_product.mp hy
              obtain ⟨hcL, hrL⟩ := (mem_filter.mp hL').2
              obtain ⟨hcR, hrR⟩ := (mem_filter.mp hR').2
              have hcl := hprev.cost_eq dL i hcL hrL
              have hcr := hprev.cost_eq dR j hcR hrR
              refine ⟨dMk ⟨d, hmt.2.2.2.1⟩ dL dR, mem_filter.mpr ⟨mem_univ _, ?_, hrL, hrR, rfl, ho⟩, rfl⟩
              change dCost dL + dCost dR + PolePaletteCert.absDiff d ≤ 4
              rw [← hcl, ← hcr]
              exact hmt.2.2.2.2.1
          rw [hbij, card_product, hprev.freq_eq i hmt.1, hprev.freq_eq j hmt.2.1]
        · apply card_eq_zero.mpr; ext dVec
          constructor
          · intro hx; exact (ho (mem_filter.mp hx).2.2.2.2.2).elim
          · intro hx; exact (notMem_empty _ hx).elim
      rw [hunion, card_union_of_disjoint hdisj, hA, ih hsub_tl hnd'.2]
      simp only [List.map_cons, List.sum_cons]
  have heq_f : ((univ : Finset (DVec (k + 1))).filter fun dVec => dCost dVec ≤ 4 ∧ repN dVec = some oid) =
      ((univ : Finset (DVec (k + 1))).filter fun dVec =>
        dCost dVec ≤ 4 ∧ ∃ i j, hprev.rep (dLeft dVec) = some i ∧ hprev.rep (dRight dVec) = some j ∧
          (i, j, (dHead dVec).val, oid) ∈ tbl) := by
    ext dVec; rw [mem_filter, mem_filter]
    refine and_congr_right fun _ => ?_
    rcases dVec with ⟨dd, dL, dR⟩
    dsimp only [dHead, dLeft, dRight]
    constructor
    · rintro ⟨hc, hr⟩; exact ⟨hc, hmem_of_some dd dL dR oid hc hr⟩
    · rintro ⟨hc, i, j, hL, hR, hm⟩
      refine ⟨hc, ?_⟩
      dsimp only [repN]
      simp only [hL, hR]
      have hex : ∃ o, (i, j, dd.val, o) ∈ tbl := ⟨oid, hm⟩
      rw [dif_pos hex]
      exact congrArg some (strictSortedKeys_nodup_of_mem hsort hex.choose_spec hm)
  rw [heq_f, hsum_tbl tbl (fun _ h => h) hnd,
    ← checkFreqEq_sound hfreq (fun t ht => (hmeta_mem t ht).2.2.1) hoid]

private theorem cov_of_complete {szP szN : ℕ} {gcP gcN : ℕ → ℕ} {csP : List ℕ}
    {tbl : List (ℕ × ℕ × ℕ × ℕ)}
    (hcsLen : csP.length = szP)
    (hcsGet : ∀ i < szP, csP.getD i 99 = gcP i)
    (hcsLe : ∀ i < szP, gcP i ≤ 4)
    (hsort : strictSortedKeys tbl = true)
    (hlen : tbl.length = countValidTriples csP)
    (hmeta : checkTransMeta szP szN gcP gcN tbl = true) :
    ∀ i j d, i < szP → j < szP → d < 5 → gcP i + gcP j + PolePaletteCert.absDiff d ≤ 4 →
      ∃ oid, (i, j, d, oid) ∈ tbl := by
  have hmeta_mem : ∀ t ∈ tbl, t.1 < szP ∧ t.2.1 < szP ∧ t.2.2.2 < szN ∧ t.2.2.1 < 5 ∧
      gcP t.1 + gcP t.2.1 + PolePaletteCert.absDiff t.2.2.1 ≤ 4 := by
    intro ⟨i, j, d, oid⟩ hm
    simp only [checkTransMeta, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hmeta
    have := hmeta (i, j, d, oid) hm
    exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2⟩
  let keyOf (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1, t.2.1, t.2.2.1)
  have hnd : (tbl.map keyOf).Nodup := strictSortedKeys_nodup tbl hsort
  let validSet : Finset (Fin szP × Fin szP × Fin 5) :=
    univ.filter fun t => gcP t.1.val + gcP t.2.1.val + PolePaletteCert.absDiff t.2.2.val ≤ 4
  let keySet : Finset (Fin szP × Fin szP × Fin 5) :=
    univ.filter fun t => (t.1.val, t.2.1.val, t.2.2.val) ∈ tbl.map keyOf
  have hsub : keySet ⊆ validSet := by
    intro ⟨i, j, d⟩ hk'
    simp only [keySet, validSet, mem_filter, mem_univ, true_and, List.mem_map] at hk' ⊢
    obtain ⟨t, ht, hkeq⟩ := hk'
    have hm := hmeta_mem t ht
    have h1 : t.1 = i.val := congrArg Prod.fst hkeq
    have h2 : t.2.1 = j.val := congrArg (fun x => x.2.1) hkeq
    have h3 : t.2.2.1 = d.val := congrArg (fun x => x.2.2) hkeq
    rw [← h1, ← h2, ← h3]; exact hm.2.2.2.2
  have hcard_key : keySet.card = tbl.length := by
    have : keySet.card = (tbl.map keyOf).toFinset.card := by
      refine card_bij (fun (t : Fin szP × Fin szP × Fin 5) _ => (t.1.val, t.2.1.val, t.2.2.val)) ?_ ?_ ?_
      · intro t ht; simp only [keySet, mem_filter, mem_univ, true_and] at ht
        exact List.mem_toFinset.mpr ht
      · intro ⟨i1, j1, d1⟩ _ ⟨i2, j2, d2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
      · intro ⟨a, b, c⟩ hy
        obtain ⟨t, ht, hkeq⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        have hmt := hmeta_mem t ht
        have h1 : t.1 = a := congrArg Prod.fst hkeq
        have h2 : t.2.1 = b := congrArg (fun x => x.2.1) hkeq
        have h3 : t.2.2.1 = c := congrArg (fun x => x.2.2) hkeq
        exact ⟨(⟨a, h1 ▸ hmt.1⟩, ⟨b, h2 ▸ hmt.2.1⟩, ⟨c, h3 ▸ hmt.2.2.2.1⟩),
          mem_filter.mpr ⟨mem_univ _, List.mem_toFinset.mp hy⟩, rfl⟩
    rw [this, List.toFinset_card_of_nodup hnd, List.length_map]
  have heq : keySet = validSet := eq_of_subset_of_card_le hsub (by
    rw [hcard_key, hlen, card_validTriples_eq szP gcP csP hcsLen hcsGet hcsLe])
  intro i j d hi hj hd hcost
  have hv : (⟨i, hi⟩, ⟨j, hj⟩, ⟨d, hd⟩) ∈ keySet := by
    rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hcost⟩
  simp only [keySet, mem_filter, mem_univ, true_and, List.mem_map] at hv
  obtain ⟨⟨a, b, c, oid⟩, ht, heq'⟩ := hv
  simp only [keyOf, Prod.mk.injEq] at heq'
  obtain ⟨rfl, rfl, rfl⟩ := heq'
  exact ⟨oid, ht⟩

private def level0_opt : LevelSpecOpt 0 sz0 getCost0 getFreq0 getTab0 1 where
  rep := fun _ => some 0
  rep_lt := fun _ _ _ h => by cases h; decide
  rep_none := fun _ _ h => by cases h
  cost_eq := fun d oid _ h => by cases h; rcases d with ⟨⟩; decide
  enc := fun d oid _ h u hu => by
    cases h; interval_cases u
    · change encodes 1 (selCount d 0)
      rw [show selCount d 0 = fun s => if s = 0 then 1 else 0 by
        ext s; simp [selCount_zero_support]]
      exact encodes_one
    all_goals
      simp only [getTab0, Tab.get]
      rw [show selCount d _ = fun _ => 0 by
        ext s; simp [selCount_zero_support]]
      exact encodes_zero
  bound_le := fun d oid _ h u hu => by
    cases h
    rw [show ∑ s ∈ range (MAXS + 1), selCount d u s = if u = 0 then 1 else 0 by
      simp_rw [selCount_zero_support]
      by_cases h0 : u = 0
      · subst h0; simp
      · simp [h0]]
    split_ifs <;> decide
  freq_eq := fun oid hoid => by
    have : oid = 0 := by simp [sz0] at hoid; omega
    subst this
    have : ((univ : Finset (DVec 0)).filter fun d => dCost d ≤ 4 ∧ some 0 = some 0) = {()} := by
      ext d; rcases d with ⟨⟩
      constructor
      · intro _; exact mem_singleton.mpr rfl
      · intro _; exact mem_filter.mpr ⟨mem_univ _, by decide, rfl⟩
    change ((univ : Finset (DVec 0)).filter fun d => dCost d ≤ 4 ∧ some 0 = some 0).card = getFreq0 0
    rw [this]; rfl

private theorem bound_ok_step {k szP szN bP bN : ℕ}
    {gcP gfP : ℕ → ℕ} {gtP : ℕ → Tab} {gtN : ℕ → Tab}
    {tbl : List (ℕ × ℕ × ℕ × ℕ)} {prev : LevelSpecOpt k szP gcP gfP gtP bP}
    (hb : checkBoundRange gtN 0 szN bN = true) :
    ∀ (dd : Fin 5) (dL dR : DVec k) (i j oid : ℕ), dCost (k := k + 1) (dd, dL, dR) ≤ 4 →
      prev.rep dL = some i → prev.rep dR = some j →
      (i, j, dd.val, oid) ∈ tbl → oid < szN →
      encodesTab (gtN oid) (k := k + 1) (dd, dL, dR) →
      ∀ u < 8, ∑ s ∈ range (MAXS + 1), selCount (k := k + 1) (dd, dL, dR) u s ≤ bN := by
  intro dd dL dR _ _ oid _ _ _ _ hoid he u hu
  exact sum_encodes_le_of_tabBound (checkBoundRange_sound hb (Nat.zero_le oid) hoid) he u hu

private noncomputable def level1_opt : LevelSpecOpt 1 sz1 getCost1 getFreq1 getTab1 4 := by
  refine levelSpecOpt_step (by decide) level0_opt (by decide) (by decide) ok_trans0_meta ?_
    (checkTransEq_mem ok_trans0_eq) ok_freq1 (bound_ok_step ok_bounds1)
  intro i j d hi hj hd _
  have : i = 0 := by simp [sz0] at hi; omega
  have : j = 0 := by simp [sz0] at hj; omega
  subst_vars
  interval_cases d
  · exact Or.inr ok_trans0_empty.1
  · exact Or.inr ok_trans0_empty.2.1
  · exact Or.inl ⟨0, by decide⟩
  · exact Or.inr ok_trans0_empty.2.2.1
  · exact Or.inr ok_trans0_empty.2.2.2

private noncomputable def level2_opt : LevelSpecOpt 2 sz2 getCost2 getFreq2 getTab2 66 := by
  have hc := ok_trans1_complete
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact levelSpecOpt_step (by decide) level1_opt (by decide) hc.1.1 hc.2
    (fun i j d hi hj hd hcost => Or.inl (cov_of_complete cost1_len cost1_get
      costs_le4_all.2.1 hc.1.1 hc.1.2 hc.2 i j d hi hj hd hcost))
    (checkTransEq_mem ok_trans1_eq) ok_freq2 (bound_ok_step ok_bounds2)

private noncomputable def level3_opt : LevelSpecOpt 3 sz3 getCost3 getFreq3 getTab3 18224 := by
  have hc := ok_trans2_complete
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact levelSpecOpt_step (by decide) level2_opt (by decide) hc.1.1 hc.2
    (fun i j d hi hj hd hcost => Or.inl (cov_of_complete cost2_len cost2_get
      costs_le4_all.2.2.1 hc.1.1 hc.1.2 hc.2 i j d hi hj hd hcost))
    (checkTransEq_mem ok_trans2_eq) ok_freq3 (bound_ok_step ok_bounds3)

private noncomputable def level4_opt : LevelSpecOpt 4 sz4 getCost4 getFreq4 getTab4 (2 ^ 31) := by
  have hc := ok_trans3_complete
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact levelSpecOpt_step (by decide) level3_opt (by decide) hc.1.1 hc.2
    (fun i j d hi hj hd hcost => Or.inl (cov_of_complete cost3_len cost3_get
      costs_le4_all.2.2.2.1 hc.1.1 hc.1.2 hc.2 i j d hi hj hd hcost))
    (checkTransEq_mem ok_trans3_eq) ok_freq4 (bound_ok_step ok_bounds4)

private noncomputable def level5_opt : LevelSpecOpt 5 sz5 getCost5 getFreq5 getTab5 (6 * (2 ^ 31 * 2 ^ 31)) := by
  have hc := ok_trans4_complete
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have heq5 : ∀ t ∈ trans4, mergeFast (getTab4 t.1) (getTab4 t.2.1) t.2.2.1 = getTab5 t.2.2.2 := by
    have h := ok_trans4_eq
    simp only [checkTransEq5, List.all_eq_true] at h
    rintro ⟨i, j, d, oid⟩ hm
    have ht := h (i, j, d, oid) hm
    dsimp only at ht ⊢
    unfold getTab5
    cases hcre : getCre5 oid with
    | mk a p =>
      rcases p with ⟨b, cd⟩
      simp only [hcre] at ht ⊢
      split_ifs at ht with hself
      · simp only [Bool.and_eq_true, beq_iff_eq] at hself
        rw [hself.1.1, hself.1.2, hself.2]
      · exact beq_iff_eq.mp ht
  exact levelSpecOpt_step (by decide) level4_opt (by decide) hc.1.1 hc.2
    (fun i j d hi hj hd hcost => Or.inl (cov_of_complete cost4_len cost4_get
      costs_le4_all.2.2.2.2.1 hc.1.1 hc.1.2 hc.2 i j d hi hj hd hcost))
    heq5 ok_freq5 (by
      intro dd dL dR i j _ hc' hL hR _ _ _
      simp only [dCost] at hc'
      exact sum_mergeFast_le dd (level4_opt.enc dL i (by omega) hL)
        (level4_opt.enc dR j (by omega) hR) (level4_opt.bound_le dL i (by omega) hL)
        (level4_opt.bound_le dR j (by omega) hR) (by decide))

/-- Helper: `getTab5R i = getTab5 i` whenever `i ∈ s5Needed`. -/
theorem getTab5R_eq_getTab5 {i : ℕ} (hi : i ∈ s5Needed) : getTab5R i = getTab5 i := by
  have h := hi; simp only [s5Needed, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show getTab5R 42 = s5_42 by simp [getTab5R],
        show getTab5 42 = mergeFast t4_23 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 67 = s5_67 by simp [getTab5R],
        show getTab5 67 = mergeFast t4_27 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 72 = s5_72 by simp [getTab5R],
        show getTab5 72 = mergeFast t4_27 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 75 = s5_75 by simp [getTab5R],
        show getTab5 75 = mergeFast t4_27 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 76 = s5_76 by simp [getTab5R],
        show getTab5 76 = mergeFast t4_27 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 77 = s5_77 by simp [getTab5R],
        show getTab5 77 = mergeFast t4_27 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 83 = s5_83 by simp [getTab5R],
        show getTab5 83 = mergeFast t4_28 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 100 = s5_100 by simp [getTab5R],
        show getTab5 100 = mergeFast t4_39 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 105 = s5_105 by simp [getTab5R],
        show getTab5 105 = mergeFast t4_40 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 115 = s5_115 by simp [getTab5R],
        show getTab5 115 = mergeFast t4_45 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 125 = s5_125 by simp [getTab5R],
        show getTab5 125 = mergeFast t4_50 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 132 = s5_132 by simp [getTab5R],
        show getTab5 132 = mergeFast t4_53 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 133 = s5_133 by simp [getTab5R],
        show getTab5 133 = mergeFast t4_53 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 141 = s5_141 by simp [getTab5R],
        show getTab5 141 = mergeFast t4_54 t4_93 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 149 = s5_149 by simp [getTab5R],
        show getTab5 149 = mergeFast t4_54 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 154 = s5_154 by simp [getTab5R],
        show getTab5 154 = mergeFast t4_54 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 157 = s5_157 by simp [getTab5R],
        show getTab5 157 = mergeFast t4_54 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 158 = s5_158 by simp [getTab5R],
        show getTab5 158 = mergeFast t4_54 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 159 = s5_159 by simp [getTab5R],
        show getTab5 159 = mergeFast t4_54 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 165 = s5_165 by simp [getTab5R],
        show getTab5 165 = mergeFast t4_55 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 175 = s5_175 by simp [getTab5R],
        show getTab5 175 = mergeFast t4_60 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 178 = s5_178 by simp [getTab5R],
        show getTab5 178 = mergeFast t4_62 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 179 = s5_179 by simp [getTab5R],
        show getTab5 179 = mergeFast t4_63 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 184 = s5_184 by simp [getTab5R],
        show getTab5 184 = mergeFast t4_64 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 189 = s5_189 by simp [getTab5R],
        show getTab5 189 = mergeFast t4_68 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 194 = s5_194 by simp [getTab5R],
        show getTab5 194 = mergeFast t4_69 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 196 = s5_196 by simp [getTab5R],
        show getTab5 196 = mergeFast t4_70 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 198 = s5_198 by simp [getTab5R],
        show getTab5 198 = mergeFast t4_72 t4_93 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 199 = s5_199 by simp [getTab5R],
        show getTab5 199 = mergeFast t4_72 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 200 = s5_200 by simp [getTab5R],
        show getTab5 200 = mergeFast t4_72 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 201 = s5_201 by simp [getTab5R],
        show getTab5 201 = mergeFast t4_72 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 202 = s5_202 by simp [getTab5R],
        show getTab5 202 = mergeFast t4_72 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 203 = s5_203 by simp [getTab5R],
        show getTab5 203 = mergeFast t4_72 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 204 = s5_204 by simp [getTab5R],
        show getTab5 204 = mergeFast t4_73 t4_73 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 209 = s5_209 by simp [getTab5R],
        show getTab5 209 = mergeFast t4_73 t4_93 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 215 = s5_215 by simp [getTab5R],
        show getTab5 215 = mergeFast t4_73 t4_123 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 217 = s5_217 by simp [getTab5R],
        show getTab5 217 = mergeFast t4_73 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 222 = s5_222 by simp [getTab5R],
        show getTab5 222 = mergeFast t4_73 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 223 = s5_223 by simp [getTab5R],
        show getTab5 223 = mergeFast t4_73 t4_128 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 225 = s5_225 by simp [getTab5R],
        show getTab5 225 = mergeFast t4_73 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 226 = s5_226 by simp [getTab5R],
        show getTab5 226 = mergeFast t4_73 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 227 = s5_227 by simp [getTab5R],
        show getTab5 227 = mergeFast t4_73 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 232 = s5_232 by simp [getTab5R],
        show getTab5 232 = mergeFast t4_74 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 233 = s5_233 by simp [getTab5R],
        show getTab5 233 = mergeFast t4_74 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 241 = s5_241 by simp [getTab5R],
        show getTab5 241 = mergeFast t4_77 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 247 = s5_247 by simp [getTab5R],
        show getTab5 247 = mergeFast t4_78 t4_93 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 255 = s5_255 by simp [getTab5R],
        show getTab5 255 = mergeFast t4_78 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 260 = s5_260 by simp [getTab5R],
        show getTab5 260 = mergeFast t4_78 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 263 = s5_263 by simp [getTab5R],
        show getTab5 263 = mergeFast t4_78 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 264 = s5_264 by simp [getTab5R],
        show getTab5 264 = mergeFast t4_78 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 265 = s5_265 by simp [getTab5R],
        show getTab5 265 = mergeFast t4_78 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 272 = s5_272 by simp [getTab5R],
        show getTab5 272 = mergeFast t4_80 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 281 = s5_281 by simp [getTab5R],
        show getTab5 281 = mergeFast t4_84 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 288 = s5_288 by simp [getTab5R],
        show getTab5 288 = mergeFast t4_87 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 289 = s5_289 by simp [getTab5R],
        show getTab5 289 = mergeFast t4_87 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 294 = s5_294 by simp [getTab5R],
        show getTab5 294 = mergeFast t4_88 t4_93 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 302 = s5_302 by simp [getTab5R],
        show getTab5 302 = mergeFast t4_88 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 307 = s5_307 by simp [getTab5R],
        show getTab5 307 = mergeFast t4_88 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 310 = s5_310 by simp [getTab5R],
        show getTab5 310 = mergeFast t4_88 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 311 = s5_311 by simp [getTab5R],
        show getTab5 311 = mergeFast t4_88 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 312 = s5_312 by simp [getTab5R],
        show getTab5 312 = mergeFast t4_88 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 317 = s5_317 by simp [getTab5R],
        show getTab5 317 = mergeFast t4_89 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 318 = s5_318 by simp [getTab5R],
        show getTab5 318 = mergeFast t4_89 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 325 = s5_325 by simp [getTab5R],
        show getTab5 325 = mergeFast t4_91 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 329 = s5_329 by simp [getTab5R],
        show getTab5 329 = mergeFast t4_92 t4_93 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 336 = s5_336 by simp [getTab5R],
        show getTab5 336 = mergeFast t4_92 t4_124 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 337 = s5_337 by simp [getTab5R],
        show getTab5 337 = mergeFast t4_92 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 341 = s5_341 by simp [getTab5R],
        show getTab5 341 = mergeFast t4_92 t4_128 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 342 = s5_342 by simp [getTab5R],
        show getTab5 342 = mergeFast t4_92 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 345 = s5_345 by simp [getTab5R],
        show getTab5 345 = mergeFast t4_92 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 346 = s5_346 by simp [getTab5R],
        show getTab5 346 = mergeFast t4_92 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 347 = s5_347 by simp [getTab5R],
        show getTab5 347 = mergeFast t4_92 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 350 = s5_350 by simp [getTab5R],
        show getTab5 350 = mergeFast t4_93 t4_93 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 351 = s5_351 by simp [getTab5R],
        show getTab5 351 = mergeFast t4_93 t4_93 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 353 = s5_353 by simp [getTab5R],
        show getTab5 353 = mergeFast t4_93 t4_94 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 359 = s5_359 by simp [getTab5R],
        show getTab5 359 = mergeFast t4_93 t4_103 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 366 = s5_366 by simp [getTab5R],
        show getTab5 366 = mergeFast t4_93 t4_116 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 371 = s5_371 by simp [getTab5R],
        show getTab5 371 = mergeFast t4_93 t4_121 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 375 = s5_375 by simp [getTab5R],
        show getTab5 375 = mergeFast t4_93 t4_123 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 376 = s5_376 by simp [getTab5R],
        show getTab5 376 = mergeFast t4_93 t4_123 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 378 = s5_378 by simp [getTab5R],
        show getTab5 378 = mergeFast t4_93 t4_124 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 379 = s5_379 by simp [getTab5R],
        show getTab5 379 = mergeFast t4_93 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 380 = s5_380 by simp [getTab5R],
        show getTab5 380 = mergeFast t4_93 t4_124 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 383 = s5_383 by simp [getTab5R],
        show getTab5 383 = mergeFast t4_93 t4_125 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 387 = s5_387 by simp [getTab5R],
        show getTab5 387 = mergeFast t4_93 t4_127 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 390 = s5_390 by simp [getTab5R],
        show getTab5 390 = mergeFast t4_93 t4_128 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 391 = s5_391 by simp [getTab5R],
        show getTab5 391 = mergeFast t4_93 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 392 = s5_392 by simp [getTab5R],
        show getTab5 392 = mergeFast t4_93 t4_128 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 394 = s5_394 by simp [getTab5R],
        show getTab5 394 = mergeFast t4_93 t4_129 0 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 395 = s5_395 by simp [getTab5R],
        show getTab5 395 = mergeFast t4_93 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 396 = s5_396 by simp [getTab5R],
        show getTab5 396 = mergeFast t4_93 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 397 = s5_397 by simp [getTab5R],
        show getTab5 397 = mergeFast t4_93 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 398 = s5_398 by simp [getTab5R],
        show getTab5 398 = mergeFast t4_93 t4_129 4 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 405 = s5_405 by simp [getTab5R],
        show getTab5 405 = mergeFast t4_94 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 410 = s5_410 by simp [getTab5R],
        show getTab5 410 = mergeFast t4_94 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 411 = s5_411 by simp [getTab5R],
        show getTab5 411 = mergeFast t4_94 t4_128 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 413 = s5_413 by simp [getTab5R],
        show getTab5 413 = mergeFast t4_94 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 414 = s5_414 by simp [getTab5R],
        show getTab5 414 = mergeFast t4_94 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 415 = s5_415 by simp [getTab5R],
        show getTab5 415 = mergeFast t4_94 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 420 = s5_420 by simp [getTab5R],
        show getTab5 420 = mergeFast t4_95 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 428 = s5_428 by simp [getTab5R],
        show getTab5 428 = mergeFast t4_99 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 430 = s5_430 by simp [getTab5R],
        show getTab5 430 = mergeFast t4_100 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 434 = s5_434 by simp [getTab5R],
        show getTab5 434 = mergeFast t4_102 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 435 = s5_435 by simp [getTab5R],
        show getTab5 435 = mergeFast t4_102 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 442 = s5_442 by simp [getTab5R],
        show getTab5 442 = mergeFast t4_103 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 447 = s5_447 by simp [getTab5R],
        show getTab5 447 = mergeFast t4_103 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 448 = s5_448 by simp [getTab5R],
        show getTab5 448 = mergeFast t4_103 t4_128 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 450 = s5_450 by simp [getTab5R],
        show getTab5 450 = mergeFast t4_103 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 451 = s5_451 by simp [getTab5R],
        show getTab5 451 = mergeFast t4_103 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 452 = s5_452 by simp [getTab5R],
        show getTab5 452 = mergeFast t4_103 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 456 = s5_456 by simp [getTab5R],
        show getTab5 456 = mergeFast t4_104 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 457 = s5_457 by simp [getTab5R],
        show getTab5 457 = mergeFast t4_104 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 465 = s5_465 by simp [getTab5R],
        show getTab5 465 = mergeFast t4_108 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 473 = s5_473 by simp [getTab5R],
        show getTab5 473 = mergeFast t4_112 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 486 = s5_486 by simp [getTab5R],
        show getTab5 486 = mergeFast t4_116 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 491 = s5_491 by simp [getTab5R],
        show getTab5 491 = mergeFast t4_116 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 494 = s5_494 by simp [getTab5R],
        show getTab5 494 = mergeFast t4_116 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 495 = s5_495 by simp [getTab5R],
        show getTab5 495 = mergeFast t4_116 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 496 = s5_496 by simp [getTab5R],
        show getTab5 496 = mergeFast t4_116 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 501 = s5_501 by simp [getTab5R],
        show getTab5 501 = mergeFast t4_117 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 505 = s5_505 by simp [getTab5R],
        show getTab5 505 = mergeFast t4_120 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 506 = s5_506 by simp [getTab5R],
        show getTab5 506 = mergeFast t4_120 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 507 = s5_507 by simp [getTab5R],
        show getTab5 507 = mergeFast t4_120 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 508 = s5_508 by simp [getTab5R],
        show getTab5 508 = mergeFast t4_120 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 511 = s5_511 by simp [getTab5R],
        show getTab5 511 = mergeFast t4_121 t4_123 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 513 = s5_513 by simp [getTab5R],
        show getTab5 513 = mergeFast t4_121 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 518 = s5_518 by simp [getTab5R],
        show getTab5 518 = mergeFast t4_121 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 519 = s5_519 by simp [getTab5R],
        show getTab5 519 = mergeFast t4_121 t4_128 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 521 = s5_521 by simp [getTab5R],
        show getTab5 521 = mergeFast t4_121 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 522 = s5_522 by simp [getTab5R],
        show getTab5 522 = mergeFast t4_121 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 523 = s5_523 by simp [getTab5R],
        show getTab5 523 = mergeFast t4_121 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 528 = s5_528 by simp [getTab5R],
        show getTab5 528 = mergeFast t4_122 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 530 = s5_530 by simp [getTab5R],
        show getTab5 530 = mergeFast t4_123 t4_123 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 531 = s5_531 by simp [getTab5R],
        show getTab5 531 = mergeFast t4_123 t4_124 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 532 = s5_532 by simp [getTab5R],
        show getTab5 532 = mergeFast t4_123 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 534 = s5_534 by simp [getTab5R],
        show getTab5 534 = mergeFast t4_123 t4_125 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 536 = s5_536 by simp [getTab5R],
        show getTab5 536 = mergeFast t4_123 t4_128 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 537 = s5_537 by simp [getTab5R],
        show getTab5 537 = mergeFast t4_123 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 538 = s5_538 by simp [getTab5R],
        show getTab5 538 = mergeFast t4_123 t4_128 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 540 = s5_540 by simp [getTab5R],
        show getTab5 540 = mergeFast t4_123 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 541 = s5_541 by simp [getTab5R],
        show getTab5 541 = mergeFast t4_123 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 542 = s5_542 by simp [getTab5R],
        show getTab5 542 = mergeFast t4_123 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 545 = s5_545 by simp [getTab5R],
        show getTab5 545 = mergeFast t4_124 t4_124 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 546 = s5_546 by simp [getTab5R],
        show getTab5 546 = mergeFast t4_124 t4_124 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 548 = s5_548 by simp [getTab5R],
        show getTab5 548 = mergeFast t4_124 t4_125 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 549 = s5_549 by simp [getTab5R],
        show getTab5 549 = mergeFast t4_124 t4_125 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 552 = s5_552 by simp [getTab5R],
        show getTab5 552 = mergeFast t4_124 t4_127 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 555 = s5_555 by simp [getTab5R],
        show getTab5 555 = mergeFast t4_124 t4_128 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 556 = s5_556 by simp [getTab5R],
        show getTab5 556 = mergeFast t4_124 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 557 = s5_557 by simp [getTab5R],
        show getTab5 557 = mergeFast t4_124 t4_128 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 559 = s5_559 by simp [getTab5R],
        show getTab5 559 = mergeFast t4_124 t4_129 0 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 560 = s5_560 by simp [getTab5R],
        show getTab5 560 = mergeFast t4_124 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 561 = s5_561 by simp [getTab5R],
        show getTab5 561 = mergeFast t4_124 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 562 = s5_562 by simp [getTab5R],
        show getTab5 562 = mergeFast t4_124 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 563 = s5_563 by simp [getTab5R],
        show getTab5 563 = mergeFast t4_124 t4_129 4 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 566 = s5_566 by simp [getTab5R],
        show getTab5 566 = mergeFast t4_125 t4_128 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 567 = s5_567 by simp [getTab5R],
        show getTab5 567 = mergeFast t4_125 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 568 = s5_568 by simp [getTab5R],
        show getTab5 568 = mergeFast t4_125 t4_128 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 570 = s5_570 by simp [getTab5R],
        show getTab5 570 = mergeFast t4_125 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 571 = s5_571 by simp [getTab5R],
        show getTab5 571 = mergeFast t4_125 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 572 = s5_572 by simp [getTab5R],
        show getTab5 572 = mergeFast t4_125 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 576 = s5_576 by simp [getTab5R],
        show getTab5 576 = mergeFast t4_126 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 580 = s5_580 by simp [getTab5R],
        show getTab5 580 = mergeFast t4_127 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 583 = s5_583 by simp [getTab5R],
        show getTab5 583 = mergeFast t4_127 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 584 = s5_584 by simp [getTab5R],
        show getTab5 584 = mergeFast t4_127 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 585 = s5_585 by simp [getTab5R],
        show getTab5 585 = mergeFast t4_127 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 588 = s5_588 by simp [getTab5R],
        show getTab5 588 = mergeFast t4_128 t4_128 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 589 = s5_589 by simp [getTab5R],
        show getTab5 589 = mergeFast t4_128 t4_128 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 590 = s5_590 by simp [getTab5R],
        show getTab5 590 = mergeFast t4_128 t4_129 0 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 591 = s5_591 by simp [getTab5R],
        show getTab5 591 = mergeFast t4_128 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 592 = s5_592 by simp [getTab5R],
        show getTab5 592 = mergeFast t4_128 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 593 = s5_593 by simp [getTab5R],
        show getTab5 593 = mergeFast t4_128 t4_129 3 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 594 = s5_594 by simp [getTab5R],
        show getTab5 594 = mergeFast t4_128 t4_129 4 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 595 = s5_595 by simp [getTab5R],
        show getTab5 595 = mergeFast t4_129 t4_129 0 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 596 = s5_596 by simp [getTab5R],
        show getTab5 596 = mergeFast t4_129 t4_129 1 by simp [getTab5, getCre5, getTab4]]; rfl
  · rw [show getTab5R 597 = s5_597 by simp [getTab5R],
        show getTab5 597 = mergeFast t4_129 t4_129 2 by simp [getTab5, getCre5, getTab4]]; rfl

/-- Build concrete `(ds, goodSels)` from any verified root list (`top256`, `top255`, `topBLS`).
Generic in `k` so Lean never unfolds `DVec 6` / `Sel 6` during elaboration. -/
theorem bundle_of_rootList_gen {k sz b : ℕ} {gc gf : ℕ → ℕ} {gt : ℕ → Tab}
    (hk : k = 5)
    (h5 : LevelSpecOpt k sz gc gf gt b)
    (hcap : b * b < BASE)
    (hsz : sz = sz5) (hgc : gc = getCost5) (hgf : gf = getFreq5) (hgt : gt = getTab5)
    (lst : List (ℕ × ℕ × ℕ × ℕ))
    (hsort : strictSortedKeys lst = true)
    (hin : (lst.all fun (i, j, _, _) => s5Needed.contains i && s5Needed.contains j) = true)
    (hroots : checkRootList lst = true) :
    ∃ (ds : Finset (DVec (k + 1))) (goodSels : Finset (Finset Bool × Sel (k + 1))),
      (∀ fs ∈ goodSels, selD fs.2 ∈ ds) ∧
      (∀ fs ∈ goodSels,
        (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧ fs.1.card + selSize fs.2 = 130) ∧
      ds.card = sumVol lst ∧
      goodSels.card = sumPop lst := by
  classical
  let keyOf (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1, t.2.1, t.2.2.1)
  have hnd : (lst.map keyOf).Nodup := strictSortedKeys_nodup lst hsort
  let ds : Finset (DVec (k + 1)) := univ.filter fun dVec =>
    dCost dVec ≤ 4 ∧ ∃ i j w, h5.rep (dLeft dVec) = some i ∧ h5.rep (dRight dVec) = some j ∧
      (i, j, (dHead dVec).val, w) ∈ lst
  let goodSels : Finset (Finset Bool × Sel (k + 1)) := univ.filter fun fs =>
    selD fs.2 ∈ ds ∧ (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧
      fs.1.card + selSize fs.2 = 130
  have hfold_vol : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ),
      L.foldl (fun acc (i, j, _, _) => acc + gf i * gf j) a =
      a + (L.map fun (i, j, _, _) => gf i * gf j).sum := by
    intro L; induction L with
    | nil => intro a; simp
    | cons hd tl ih => rcases hd with ⟨i, j, d, w⟩; intro a; simp [ih, add_assoc]
  have hfold_pop : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ),
      L.foldl (fun acc (i, j, _, w) => acc + gf i * gf j * w) a =
      a + (L.map fun (i, j, _, w) => gf i * gf j * w).sum := by
    intro L; induction L with
    | nil => intro a; simp
    | cons hd tl ih => rcases hd with ⟨i, j, d, w⟩; intro a; simp [ih, add_assoc]
  have hmem_info : ∀ t ∈ lst, t.1 < sz ∧ t.2.1 < sz ∧ t.2.2.1 < 5 ∧
      gc t.1 + gc t.2.1 + PolePaletteCert.absDiff t.2.2.1 ≤ 4 ∧
      t.1 ∈ s5Needed ∧ t.2.1 ∈ s5Needed ∧
      rootPop (gt t.1) (gt t.2.1) t.2.2.1 = t.2.2.2 := by
    rintro ⟨i, j, d, w⟩ hm
    simp only [checkRootList, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hroots
    simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hin
    have hr := hroots (i, j, d, w) hm
    have hs := hin (i, j, d, w) hm
    subst hsz; subst hgc; subst hgt
    refine ⟨hr.1.1.1.1, hr.1.1.1.2, hr.1.1.2, hr.1.2, hs.1, hs.2, ?_⟩
    rw [← getTab5R_eq_getTab5 hs.1, ← getTab5R_eq_getTab5 hs.2]
    exact hr.2
  have hvol_eq : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)), (∀ t ∈ L, t ∈ lst) →
      (L.map keyOf).Nodup →
      ((univ : Finset (DVec (k + 1))).filter fun dVec =>
        dCost dVec ≤ 4 ∧ ∃ i j w, h5.rep (dLeft dVec) = some i ∧ h5.rep (dRight dVec) = some j ∧
          (i, j, (dHead dVec).val, w) ∈ L).card =
      (L.map fun (i, j, _, _) => gf i * gf j).sum := by
    intro L; induction L with
    | nil => intro _ _; simp
    | cons hd tl ih =>
      rcases hd with ⟨i, j, d, w⟩
      intro hsub hnd'
      simp only [List.map_cons, List.nodup_cons] at hnd'
      have hmt := hmem_info (i, j, d, w) (hsub _ List.mem_cons_self)
      let A := (univ : Finset (DVec (k + 1))).filter fun dVec =>
        dCost dVec ≤ 4 ∧ h5.rep (dLeft dVec) = some i ∧ h5.rep (dRight dVec) = some j ∧
          (dHead dVec).val = d
      let B := (univ : Finset (DVec (k + 1))).filter fun dVec =>
        dCost dVec ≤ 4 ∧ ∃ i' j' w', h5.rep (dLeft dVec) = some i' ∧ h5.rep (dRight dVec) = some j' ∧
          (i', j', (dHead dVec).val, w') ∈ tl
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro dVec h1 h2
        obtain ⟨_, hi, hj, hd'⟩ := (mem_filter.mp h1).2
        obtain ⟨_, i', j', w', hi', hj', hm'⟩ := (mem_filter.mp h2).2
        have e1 := Option.some.inj (hi'.symm.trans hi)
        have e2 := Option.some.inj (hj'.symm.trans hj)
        subst e1; subst e2; rw [hd'] at hm'
        exact hnd'.1 (List.mem_map.mpr ⟨_, hm', rfl⟩)
      have hunion : ((univ : Finset (DVec (k + 1))).filter fun dVec =>
          dCost dVec ≤ 4 ∧ ∃ i' j' w', h5.rep (dLeft dVec) = some i' ∧ h5.rep (dRight dVec) = some j' ∧
            (i', j', (dHead dVec).val, w') ∈ (i, j, d, w) :: tl) = A ∪ B := by
        ext dVec; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, List.mem_cons,
          Prod.mk.injEq]
        constructor
        · rintro ⟨hc, i', j', w', hi', hj', ⟨rfl, rfl, hd', _⟩ | ht⟩
          · exact Or.inl ⟨hc, hi', hj', hd'⟩
          · exact Or.inr ⟨hc, i', j', w', hi', hj', ht⟩
        · rintro (⟨hc, hi', hj', hd'⟩ | ⟨hc, i', j', w', hi', hj', ht⟩)
          · exact ⟨hc, i, j, w, hi', hj', Or.inl ⟨rfl, rfl, hd', rfl⟩⟩
          · exact ⟨hc, i', j', w', hi', hj', Or.inr ht⟩
      have hA : A.card = gf i * gf j := by
        let Fi := (univ : Finset (DVec k)).filter fun dL => dCost dL ≤ 4 ∧ h5.rep dL = some i
        let Fj := (univ : Finset (DVec k)).filter fun dR => dCost dR ≤ 4 ∧ h5.rep dR = some j
        have hbij : A.card = (Fi ×ˢ Fj).card := by
          refine card_bij (fun dVec _ => (dLeft dVec, dRight dVec)) ?_ ?_ ?_
          · intro dVec h1
            obtain ⟨hc, hi, hj, _⟩ := (mem_filter.mp h1).2
            rcases dVec with ⟨dd, dL, dR⟩
            change dCost dL + dCost dR + PolePaletteTree.absDiff dd.val ≤ 4 at hc
            have hcL : dCost dL ≤ 4 := by omega
            have hcR : dCost dR ≤ 4 := by omega
            dsimp only [dLeft, dRight] at hi hj ⊢
            exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcL, hi⟩,
              mem_filter.mpr ⟨mem_univ _, hcR, hj⟩⟩
          · intro a1 h1 a2 h2 heq'
            have hd1 := (mem_filter.mp h1).2.2.2.2
            have hd2 := (mem_filter.mp h2).2.2.2.2
            rcases a1 with ⟨d1, l1, r1⟩
            rcases a2 with ⟨d2, l2, r2⟩
            dsimp only [dHead, dLeft, dRight] at hd1 hd2 heq'
            obtain ⟨hl, hr⟩ := Prod.mk.inj heq'
            exact Prod.ext (Fin.ext (hd1.trans hd2.symm)) (Prod.ext hl hr)
          · rintro ⟨dL, dR⟩ hy
            obtain ⟨hL', hR'⟩ := mem_product.mp hy
            obtain ⟨hcL, hrL⟩ := (mem_filter.mp hL').2
            obtain ⟨hcR, hrR⟩ := (mem_filter.mp hR').2
            have hcl := h5.cost_eq dL i hcL hrL
            have hcr := h5.cost_eq dR j hcR hrR
            refine ⟨dMk ⟨d, hmt.2.2.1⟩ dL dR, mem_filter.mpr ⟨mem_univ _, ?_, hrL, hrR, rfl⟩, rfl⟩
            change dCost dL + dCost dR + PolePaletteCert.absDiff d ≤ 4
            rw [← hcl, ← hcr]
            exact hmt.2.2.2.1
        rw [hbij, card_product, h5.freq_eq i hmt.1, h5.freq_eq j hmt.2.1]
      rw [hunion, card_union_of_disjoint hdisj, hA,
        ih (fun t ht => hsub t (List.mem_cons_of_mem _ ht)) hnd'.2]
      simp only [List.map_cons, List.sum_cons]
  have hpop_eq : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)), (∀ t ∈ L, t ∈ lst) →
      (L.map keyOf).Nodup →
      ∑ dVec ∈ ((univ : Finset (DVec (k + 1))).filter fun dVec =>
        dCost dVec ≤ 4 ∧ ∃ i j w, h5.rep (dLeft dVec) = some i ∧ h5.rep (dRight dVec) = some j ∧
          (i, j, (dHead dVec).val, w) ∈ L),
        (univ.filter fun fs : Finset Bool × Sel (k + 1) =>
          selD fs.2 = dVec ∧ (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧
          fs.1.card + selSize fs.2 = 130).card =
      (L.map fun (i, j, _, w) => gf i * gf j * w).sum := by
    intro L; induction L with
    | nil => intro _ _; simp
    | cons hd tl ih =>
      rcases hd with ⟨i, j, d, w⟩
      intro hsub hnd'
      simp only [List.map_cons, List.nodup_cons] at hnd'
      have hmt := hmem_info (i, j, d, w) (hsub _ List.mem_cons_self)
      let A := (univ : Finset (DVec (k + 1))).filter fun dVec =>
        dCost dVec ≤ 4 ∧ h5.rep (dLeft dVec) = some i ∧ h5.rep (dRight dVec) = some j ∧
          (dHead dVec).val = d
      let B := (univ : Finset (DVec (k + 1))).filter fun dVec =>
        dCost dVec ≤ 4 ∧ ∃ i' j' w', h5.rep (dLeft dVec) = some i' ∧ h5.rep (dRight dVec) = some j' ∧
          (i', j', (dHead dVec).val, w') ∈ tl
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro dVec h1 h2
        obtain ⟨_, hi, hj, hd'⟩ := (mem_filter.mp h1).2
        obtain ⟨_, i', j', w', hi', hj', hm'⟩ := (mem_filter.mp h2).2
        have e1 := Option.some.inj (hi'.symm.trans hi)
        have e2 := Option.some.inj (hj'.symm.trans hj)
        subst e1; subst e2; rw [hd'] at hm'
        exact hnd'.1 (List.mem_map.mpr ⟨_, hm', rfl⟩)
      have hunion : ((univ : Finset (DVec (k + 1))).filter fun dVec =>
          dCost dVec ≤ 4 ∧ ∃ i' j' w', h5.rep (dLeft dVec) = some i' ∧ h5.rep (dRight dVec) = some j' ∧
            (i', j', (dHead dVec).val, w') ∈ (i, j, d, w) :: tl) = A ∪ B := by
        ext dVec; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, List.mem_cons,
          Prod.mk.injEq]
        constructor
        · rintro ⟨hc, i', j', w', hi', hj', ⟨rfl, rfl, hd', _⟩ | ht⟩
          · exact Or.inl ⟨hc, hi', hj', hd'⟩
          · exact Or.inr ⟨hc, i', j', w', hi', hj', ht⟩
        · rintro (⟨hc, hi', hj', hd'⟩ | ⟨hc, i', j', w', hi', hj', ht⟩)
          · exact ⟨hc, i, j, w, hi', hj', Or.inl ⟨rfl, rfl, hd', rfl⟩⟩
          · exact ⟨hc, i', j', w', hi', hj', Or.inr ht⟩
      have hfc_A : ∀ dVec ∈ A,
          (univ.filter fun fs : Finset Bool × Sel (k + 1) =>
            selD fs.2 = dVec ∧ (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧
            fs.1.card + selSize fs.2 = 130).card = w := by
        intro dVec h1
        obtain ⟨hc, hi, hj, hd'⟩ := (mem_filter.mp h1).2
        rcases dVec with ⟨dd, dL, dR⟩
        change dCost dL + dCost dR + PolePaletteTree.absDiff dd.val ≤ 4 at hc
        dsimp only [dHead, dLeft, dRight] at hi hj hd'
        subst hk
        change fullCount (dd, dL, dR) = w
        rw [← rootPop_eq_fullCount dd (h5.enc dL i (by omega) hi)
          (h5.enc dR j (by omega) hj) (h5.bound_le dL i (by omega) hi)
          (h5.bound_le dR j (by omega) hj) hcap, hd']
        exact hmt.2.2.2.2.2.2
      have hA_card : A.card = gf i * gf j := by
        have := hvol_eq [(i, j, d, w)] (fun t ht => by
          rcases List.mem_singleton.mp ht with rfl; exact hsub _ List.mem_cons_self)
          (List.nodup_singleton _)
        simpa [A] using this
      rw [hunion, sum_union hdisj, sum_congr rfl hfc_A, sum_const, smul_eq_mul, hA_card,
        ih (fun t ht => hsub t (List.mem_cons_of_mem _ ht)) hnd'.2]
      simp only [List.map_cons, List.sum_cons]
  have hgs_card : goodSels.card = ∑ dVec ∈ ds,
      (univ.filter fun fs : Finset Bool × Sel (k + 1) =>
        selD fs.2 = dVec ∧ (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧
        fs.1.card + selSize fs.2 = 130).card := by
    rw [card_eq_sum_card_fiberwise (f := fun fs : Finset Bool × Sel (k + 1) => selD fs.2) (t := ds)]
    · apply sum_congr rfl; intro dVec hdVec
      refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
      · intro fs hfs
        rw [Finset.mem_filter] at hfs ⊢
        obtain ⟨h1, heq⟩ := hfs
        rw [Finset.mem_filter] at h1
        exact ⟨mem_univ _, heq, h1.2.2⟩
      · intro fs hfs
        rw [Finset.mem_filter] at hfs
        refine ⟨fs, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨mem_univ _, hfs.2.1 ▸ hdVec, hfs.2.2⟩, hfs.2.1⟩
    · intro fs hfs; exact mem_coe.mpr (mem_filter.mp hfs).2.1
  refine ⟨ds, goodSels, fun _ h => (mem_filter.mp h).2.1, fun _ h => (mem_filter.mp h).2.2,
    ?_, ?_⟩
  · rw [show ds.card = _ from hvol_eq lst (fun _ h => h) hnd, sumVol, ← hgf, hfold_vol, zero_add]
  · rw [hgs_card, hpop_eq lst (fun _ h => h) hnd, sumPop, ← hgf, hfold_pop, zero_add]

theorem bundle_256 : ∃ (ds : Finset (DVec 6)) (goodSels : Finset FullSel),
    (∀ fs ∈ goodSels, selD fs.2 ∈ ds) ∧
    (∀ fs ∈ goodSels,
      (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧ fs.1.card + selSize fs.2 = 130) ∧
    2 * ds.card = 141278 ∧ 256 * (2 ^ 128 - 1) < goodSels.card := by
  obtain ⟨ds, gs, h1, h2, hvol, hpop⟩ :=
    bundle_of_rootList_gen rfl level5_opt (by decide) rfl rfl rfl rfl
      top256 ok_keys256 ok_s5_in ok_roots256
  exact ⟨ds, gs, h1, h2, by rw [hvol, vol_256], by rw [hpop]; exact pop_256⟩

theorem bundle_255 : ∃ (ds : Finset (DVec 6)) (goodSels : Finset FullSel),
    (∀ fs ∈ goodSels, selD fs.2 ∈ ds) ∧
    (∀ fs ∈ goodSels,
      (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧ fs.1.card + selSize fs.2 = 130) ∧
    2 * ds.card = 36982 ∧ 256 * (2 ^ 127 - 1) < goodSels.card := by
  obtain ⟨ds, gs, h1, h2, hvol, hpop⟩ :=
    bundle_of_rootList_gen rfl level5_opt (by decide) rfl rfl rfl rfl
      top255 ok_keys255 ok_s5_255_in ok_roots255
  exact ⟨ds, gs, h1, h2, by rw [hvol, vol_255], by rw [hpop]; exact pop_255⟩

theorem bundle_bls : ∃ (ds : Finset (DVec 6)) (goodSels : Finset FullSel),
    (∀ fs ∈ goodSels, selD fs.2 ∈ ds) ∧
    (∀ fs ∈ goodSels,
      (∃ u, hasPSum fs.2 u ∧ u + fs.1.card = 7) ∧ fs.1.card + selSize fs.2 = 130) ∧
    2 * ds.card = 31990 ∧ 256 * B_BLS < goodSels.card := by
  obtain ⟨ds, gs, h1, h2, hvol, hpop⟩ :=
    bundle_of_rootList_gen rfl level5_opt (by decide) rfl rfl rfl rfl
      topBLS ok_keysbls ok_s5_bls_in ok_rootsbls
  exact ⟨ds, gs, h1, h2, by rw [hvol, vol_bls], by rw [hpop]; exact pop_bls⟩

end ProximityGap.PolePaletteCertProof
