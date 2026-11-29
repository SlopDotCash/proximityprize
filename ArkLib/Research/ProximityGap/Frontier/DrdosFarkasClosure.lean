/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Kernel-Verified 5D Polytope-Farkas Certificate Checker for the Prime-Field `d = 1` List Argument

Standalone, axiom-clean formalization of the Stage 4 pure-`Nat` 5D Polytope-Farkas verifier,
its universal soundness theorem (no grid discretization, no `k`-tail truncation, bounded
Cauchy–Schwarz weights), and all **178** single-interval kernel-verified dual certificates covering
every `d_f = 1` factorization signature of the written argument for:

- **Rate `1/8`** (`n = 2^30`, `e = 694,116,763`, `1 ≤ ω ≤ 28/5`, **66/66** signatures):
  uniform Cauchy–Schwarz ratio `M_cs / slack ≤ 90`, so the variance hypothesis is usable from
  `L' ≥ 1,852`. In the written argument (NOT formalized here) this feeds a total list-size
  formula that evaluates to `9,292`.
- **Rate `1/16`** (`n = 2^30`, `e = 805,306,371`, `1 ≤ ω ≤ 33/5`, **112/112** signatures):
  uniform Cauchy–Schwarz ratio `M_cs / slack ≤ 95`, usable from `L' ≥ 1,693`; the written
  total list-size formula evaluates to `12,020`.

Every certificate is checked purely in Lean's kernel via `decide` (zero `native_decide`, zero
`sorry`, all axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`). Companion module
`DrdosSylvesterRank.lean` proves the Sylvester divisibility (valuation lower) bounds (`psiTrue`,
`psiDiscABiMult`, `psiDiscA`), `ldRankD1` convexity, `dimD1` quadratic-sandwich endpoint thresholds,
and `Final50Order` weighted cofactor cutoffs. The valuation functions are redefined here verbatim;
this module does not import the companion.

Honesty boundary: NO theorem in this module mentions a Reed–Solomon code, a received word, a list
of codewords, or a prime field. What is proved is (1) soundness of `checkPolytopeCert` for the
abstract structures `NodeData` / `PolytopePoint` / `SatisfiesBounds`: any node data obeying the
stated row budgets and the stated variance bound has mean contact order
`k̄ < V₀ + V₁ ω`; (2) that the 178 listed certificates pass the checker; and (3) the integer
arithmetic identity `production_prime_list_caps_vs_B1`. That real list-decoding configurations
produce `NodeData` satisfying `SatisfiesBounds` and the variance hypothesis, that `k̄ < V₀ + V₁ ω`
forces the quotient-contact interpolation step, and hence the list-size figures `9,292` / `12,020`,
are the written (unformalized) part of the argument; wiring to concrete `RSCode` codewords via the
`PrimeHD*` polynomial contact/quotient modules has not been done.
-/

set_option autoImplicit false
set_option linter.style.longFile 2200
set_option maxHeartbeats 800000

open Finset BigOperators

namespace ArkLib.ProximityGap.Frontier.DrdosFarkasClosure

/-! ### Part 1: Closed-Form Valuation Functions & Tail / Monotonicity Lemmas -/

def resOrdExact (df mf dg mg : ℕ) : ℕ :=
  dg * (mf - min df mf) + df * (mg - min dg mg) + min df mf * min dg mg

def psiTrue (k da db : ℕ) : ℕ :=
  if k = 0 then 0
  else if da = 0 then db * (if k = 1 then 1 else k - 1)
  else if db = 0 then da * k
  else if k = 1 then 1
  else resOrdExact da (k - 1) db (k - 1) + if k = da + 1 ∧ da < db then db - da else 0

def psiDiscABiMult (s d1 : ℕ) : ℕ :=
  if d1 = 0 ∨ s = 0 then 0 else resOrdExact d1 s (d1 - 1) (s - 1)

def psiDiscA (k d1 : ℕ) : ℕ :=
  if k ≤ 1 ∨ d1 = 0 then 0
  else resOrdExact d1 (k - 1) (d1 - 1) (k - 2) + if k ≤ d1 + 1 then 1 else 0

def multA (k j : ℕ) : ℕ := if k = 0 then 0 else if k = j + 1 then 1 else k - 1 - j
def multB (k j : ℕ) : ℕ := if k = 0 then 0 else if k = 1 ∧ j = 0 then 1 else k - 1 - j
def ordAUni (k da : ℕ) : ℕ := multA k da
def ordBUni (k db : ℕ) : ℕ := if k = 0 then 0 else if db = 0 then k else k - 1 - db

lemma psiTrue_tail_eq (da db Δ : ℕ) :
    psiTrue (max da db + 3 + Δ) da db = psiTrue (max da db + 3) da db + Δ * (da + db) := by
  unfold psiTrue resOrdExact
  by_cases hda : da = 0
  · subst hda
    have h1 : db + 3 + Δ ≠ 0 := by omega
    have h2 : db + 3 + Δ ≠ 1 := by omega
    have h3 : db + 3 ≠ 0 := by omega
    have h4 : db + 3 ≠ 1 := by omega
    simp only [Nat.zero_max, h1, h2, h3, h4, ↓reduceIte, zero_add]
    rw [show db + 3 + Δ - 1 = db + 2 + Δ by omega, show db + 3 - 1 = db + 2 by omega]; ring
  · by_cases hdb : db = 0
    · subst hdb
      have h1 : da + 3 + Δ ≠ 0 := by omega
      have h2 : da + 3 ≠ 0 := by omega
      simp only [Nat.max_zero, hda, h1, h2, ↓reduceIte, add_zero]; ring
    · have h1 : max da db + 3 + Δ ≠ 0 := by omega
      have h2 : max da db + 3 ≠ 0 := by omega
      have h3 : max da db + 3 + Δ ≠ 1 := by omega
      have h4 : max da db + 3 ≠ 1 := by omega
      have h5 : ¬(max da db + 3 + Δ = da + 1 ∧ da < db) := by omega
      have h6 : ¬(max da db + 3 = da + 1 ∧ da < db) := by omega
      simp only [h1, h2, h3, h4, h5, h6, hda, hdb, ↓reduceIte, add_zero]
      rw [show min da (max da db + 3 + Δ - 1) = da by omega,
          show min db (max da db + 3 + Δ - 1) = db by omega,
          show min da (max da db + 3 - 1) = da by omega,
          show min db (max da db + 3 - 1) = db by omega,
          show max da db + 3 + Δ - 1 - da = (max da db + 3 - 1 - da) + Δ by omega,
          show max da db + 3 + Δ - 1 - db = (max da db + 3 - 1 - db) + Δ by omega]
      ring

lemma psiDiscABiMult_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (d1 : ℕ) :
    psiDiscABiMult s₁ d1 ≤ psiDiscABiMult s₂ d1 := by
  unfold psiDiscABiMult resOrdExact
  by_cases hd : d1 = 0
  · simp [hd]
  · by_cases hs1 : s₁ = 0
    · simp [hs1]
    · have hs2 : s₂ ≠ 0 := by omega
      simp only [hd, hs1, hs2, or_self, ↓reduceIte]
      exact Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega)))
        (Nat.mul_le_mul (by omega) (by omega))

/-! ### Part 2: Pure-`Nat` 5D Polytope-Farkas Certificate Checker -/

structure RateCfg where
  rhoDen : ℕ
  alphaNum : ℕ
  alphaDen : ℕ
  v0Num : ℕ
  v1Num : ℕ
  vDen : ℕ
  omMaxNum : ℕ
  omMaxDen : ℕ
  ratioNum : ℕ
  ratioDen : ℕ
  deriving Repr, DecidableEq

structure PolytopeCert where
  da : ℕ
  db : ℕ
  d1 : ℕ
  hasRep : Bool
  lamDen : ℕ
  lamNums : List ℕ
  nuPos : ℕ
  nuDen : ℕ
  slackNum : ℕ
  slackDen : ℕ
  mcsNum : ℕ
  deriving Repr, DecidableEq

def allBelow (n : ℕ) (p : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allBelow k p

lemma allBelow_eq_true {n : ℕ} {p : ℕ → Bool} :
    allBelow n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    exact ⟨fun ⟨hk, hlt⟩ i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hk,
      fun h => ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩⟩

def dotList : List ℕ → List ℕ → ℕ
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

def dotRat : List ℕ → List ℚ → ℚ
  | x :: xs, y :: ys => (x : ℚ) * y + dotRat xs ys
  | _, _ => 0

lemma dotList_mono_right {xs ys zs : List ℕ}
    (hlen : ys.length = zs.length)
    (hle : ∀ r, ys.getD r 0 ≤ zs.getD r 0) :
    dotList xs ys ≤ dotList xs zs := by
  induction xs generalizing ys zs with
  | nil => simp [dotList]
  | cons x xs ih =>
    cases ys with
    | nil => cases zs <;> simp at hlen ⊢
    | cons y ys' =>
      cases zs with
      | nil => simp at hlen
      | cons z zs' =>
        simp only [dotList]
        exact Nat.add_le_add (Nat.mul_le_mul_left x (hle 0))
          (ih (by simpa using hlen) (fun r => hle (r + 1)))

def reqMult (k : ℕ) : ℕ := if k = 1 then 1 else k - 1

def rowCaps (da db d1 : ℕ) (hasRep : Bool) : List ℕ :=
  let dE := da - d1
  [0, 0] ++
  (if hasRep then [dE / 2, 0, dE, 0] else []) ++
  [d1, 0] ++
  (if 1 ≤ d1 then [0] else []) ++
  ((List.range da).map fun j => da - j) ++ [0] ++
  ((List.range db).map fun j => db - j) ++ [0]

def rawRowNat (da db d1 : ℕ) (hasRep : Bool) (k u m ev sv : ℕ) : List ℕ :=
  let dE := da - d1
  [psiTrue k da db, u] ++
  (if hasRep then [min m (dE / 2), m - dE / 2, min ev dE, ev - dE] else []) ++
  [min sv d1, sv - d1] ++
  (if 1 ≤ d1 then [if u = 0 ∧ m = 0 then psiDiscA k d1 else psiDiscABiMult sv d1] else []) ++
  ((List.range da).map fun j => min (multA k j) (da - j)) ++ [ordAUni k da] ++
  ((List.range db).map fun j => min (multB k j) (db - j)) ++ [ordBUni k db]

def aRowScaled (alphaNum alphaDen da db d1 : ℕ) (hasRep : Bool) (k u m ev sv : ℕ) : List ℕ :=
  let dE := da - d1
  [psiTrue k da db * alphaDen, u * alphaDen] ++
  (if hasRep then
    let dM := dE / 2
    [alphaNum * min m dM, (m - dM) * alphaDen,
     alphaNum * min ev dE, (ev - dE) * alphaDen]
  else []) ++
  [alphaNum * min sv d1, (sv - d1) * alphaDen] ++
  (if 1 ≤ d1 then
    [(if u = 0 ∧ m = 0 then psiDiscA k d1 else psiDiscABiMult sv d1) * alphaDen]
  else []) ++
  ((List.range da).map fun j => alphaNum * min (multA k j) (da - j)) ++
  [ordAUni k da * alphaDen] ++
  ((List.range db).map fun j => alphaNum * min (multB k j) (db - j)) ++
  [ordBUni k db * alphaDen]

def pureKRowScaled (alphaNum alphaDen da db d1 : ℕ) (hasRep : Bool) (k : ℕ) : List ℕ :=
  [psiTrue k da db * alphaDen, 0] ++
  (if hasRep then [0, 0, 0, 0] else []) ++
  [0, 0] ++
  (if 1 ≤ d1 then [0] else []) ++
  ((List.range da).map fun j => alphaNum * min (multA k j) (da - j)) ++
  [ordAUni k da * alphaDen] ++
  ((List.range db).map fun j => alphaNum * min (multB k j) (db - j)) ++
  [ordBUni k db * alphaDen]

def tailSlopeScaled (alphaDen da db d1 : ℕ) (hasRep : Bool) : List ℕ :=
  [(da + db) * alphaDen, 0] ++
  (if hasRep then [0, 0, 0, 0] else []) ++
  [0, 0] ++
  (if 1 ≤ d1 then [0] else []) ++
  (List.replicate da 0) ++ [alphaDen] ++
  (List.replicate db 0) ++ [alphaDen]

def idxOrdA (da d1 : ℕ) (hasRep : Bool) : ℕ :=
  2 + (if hasRep then 4 else 0) + 2 + (if 1 ≤ d1 then 1 else 0) + da

def idxOrdB (da db d1 : ℕ) (hasRep : Bool) : ℕ :=
  idxOrdA da d1 hasRep + 1 + db

def polytopeVerticesScaled (omLoNum omHiNum omDen d1 dE : ℕ) (hasRep : Bool) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let S := 2 * omDen
  let mkAt (omNum : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    let omS := 2 * omNum
    let waS := omS - S
    if !hasRep then
      if waS > d1 * S then [(omS, waS - d1 * S, d1 * S, 0, 0), (omS, 0, waS, 0, 0)]
      else [(omS, waS - d1 * S, d1 * S, 0, 0)]
    else
      let remS := waS - d1 * S
      let dES := dE * S
      let dEHalfS := dE * omDen
      let remHalfS := remS / 2
      [(omS, remS - dES, d1 * S, S, dES),
       (omS, remS - dES, d1 * S, dEHalfS, dES),
       (omS, 0, waS - dES, S, dES),
       (omS, 0, waS - dES, dEHalfS, dES),
       (omS, 0, d1 * S, S, remS),
       (omS, 0, d1 * S, remHalfS, remS)]
  mkAt omLoNum ++ mkAt omHiNum

def bRowScaled (omDen da db d1 : ℕ) (hasRep : Bool) (V : ℕ × ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  let S := 2 * omDen
  let (omS, wUniS, w1S, wMS, wES) := V
  let waS := omS - S
  let wbS := omS
  let dE := da - d1
  [da * wbS + db * waS - da * db * S, wUniS] ++
  (if hasRep then [wMS, wMS - S, wES, wES - dE * S] else []) ++
  [w1S, w1S - d1 * S] ++
  (if 1 ≤ d1 then [(2 * d1 - 1) * w1S - d1 * d1 * S] else []) ++
  ((List.range da).map fun j => waS - j * S) ++ [waS - da * S] ++
  ((List.range db).map fun j => wbS - j * S) ++ [wbS - db * S]

def bRowRat (rho : ℚ) (da db d1 : ℕ) (hasRep : Bool)
    (ω wUni w1 wM wE : ℚ) : List ℚ :=
  let wa := ω - 1
  let wb := ω
  let dE := da - d1
  [((da : ℚ) * wb + (db : ℚ) * wa - (da : ℚ) * (db : ℚ)) * rho, wUni * rho] ++
  (if hasRep then
    [wM * rho, (wM - 1) * rho, wE * rho, (wE - (dE : ℚ)) * rho]
  else []) ++
  [w1 * rho, (w1 - (d1 : ℚ)) * rho] ++
  (if 1 ≤ d1 then [((2 * (d1 : ℚ) - 1) * w1 - (d1 : ℚ) * (d1 : ℚ)) * rho] else []) ++
  ((List.range da).map fun (j : ℕ) => (wa - (j : ℚ)) * rho) ++ [(wa - (da : ℚ)) * rho] ++
  ((List.range db).map fun (j : ℕ) => (wb - (j : ℚ)) * rho) ++ [(wb - (db : ℚ)) * rho]

private lemma bRowRat_length (rho : ℚ) (da db d1 : ℕ) (hasRep : Bool) (ω wUni w1 wM wE : ℚ) :
    (bRowRat rho da db d1 hasRep ω wUni w1 wM wE).length = (rowCaps da db d1 hasRep).length := by
  unfold bRowRat rowCaps; cases hasRep <;> split_ifs <;> simp

def checkPolytopeCert (cfg : RateCfg) (c : PolytopeCert) : Bool :=
  let caps := rowCaps c.da c.db c.d1 c.hasRep
  let dE := c.da - c.d1
  let rMax := max 2 dE
  let kCut := max c.da c.db + 3
  let S := 2 * cfg.omMaxDen
  let idxA := idxOrdA c.da c.d1 c.hasRep
  let idxB := idxOrdB c.da c.db c.d1 c.hasRep
  let laDen := c.lamDen * cfg.alphaDen
  let bDen := c.lamDen * S * cfg.rhoDen
  let omLoInt := max 1 (max (c.da + 1) c.db)
  let omLoNum := omLoInt * cfg.omMaxDen
  decide (c.lamNums.length = caps.length) &&
  decide (0 < c.lamDen) && decide (0 < c.nuDen) &&
  decide (0 < c.slackNum) && decide (0 < c.slackDen) &&
  decide (c.mcsNum = dotList c.lamNums caps) &&
  decide (c.mcsNum * c.slackDen * cfg.ratioDen ≤ cfg.ratioNum * c.lamDen * c.slackNum) &&
  decide (c.lamDen ≤ c.lamNums.getD 0 0 * (c.da + c.db) +
    c.lamNums.getD idxA 0 + c.lamNums.getD idxB 0) &&
  decide (kCut * c.nuDen * laDen ≤ c.nuPos * laDen +
    c.nuDen * dotList c.lamNums (pureKRowScaled cfg.alphaNum cfg.alphaDen c.da c.db c.d1 c.hasRep kCut)) &&
  allBelow (kCut + 1) (fun k =>
    let req := reqMult k
    allBelow (req + 2) (fun u =>
      let mMax := if c.hasRep then req / 2 + 1 else 0
      allBelow (mMax + 1) (fun m =>
        if 1 ≤ k ∧ u = 0 ∧ m = 0 ∧ c.d1 = 0 then true
        else if m = 0 then
          let sv := req - u
          let dot := dotList c.lamNums
            (aRowScaled cfg.alphaNum cfg.alphaDen c.da c.db c.d1 c.hasRep k u 0 0 sv)
          decide (k * c.nuDen * laDen ≤ c.nuPos * laDen + c.nuDen * dot)
        else
          let eLo := 2 * m
          let eHi := min (max (req - u) eLo) (rMax * m)
          allBelow (eHi - eLo + 1) (fun de =>
            let ev := eLo + de
            let sv := req - u - ev
            let dot := dotList c.lamNums
              (aRowScaled cfg.alphaNum cfg.alphaDen c.da c.db c.d1 c.hasRep k u m ev sv)
            decide (k * c.nuDen * laDen ≤ c.nuPos * laDen + c.nuDen * dot))))) &&
  decide (omLoNum ≤ cfg.omMaxNum) &&
  (polytopeVerticesScaled omLoNum cfg.omMaxNum cfg.omMaxDen c.d1 dE c.hasRep).all (fun V =>
    let dotB := dotList c.lamNums (bRowScaled cfg.omMaxDen c.da c.db c.d1 c.hasRep V)
    let lhs := c.nuPos * bDen * c.slackDen * cfg.vDen +
               dotB * c.nuDen * c.slackDen * cfg.vDen +
               c.slackNum * c.nuDen * bDen * cfg.vDen
    let rhs := (cfg.v0Num * S + cfg.v1Num * V.1) * c.nuDen * c.lamDen * cfg.rhoDen * c.slackDen
    decide (lhs ≤ rhs))

def allSignatures (daMax dbMax : ℕ) : List (ℕ × ℕ × ℕ × Bool) :=
  (List.range (daMax + 1)).flatMap fun da =>
    (List.range (dbMax + 1)).flatMap fun db =>
      (da, db, da, false) :: ((List.range (da - 1)).map fun d1 => (da, db, d1, true))

theorem sig_mem_allSignatures {daMax dbMax da db d1 : ℕ} {hasRep : Bool}
    (hda : da ≤ daMax) (hdb : db ≤ dbMax)
    (hrep : if hasRep then d1 + 2 ≤ da else d1 = da) :
    (da, db, d1, hasRep) ∈ allSignatures daMax dbMax := by
  unfold allSignatures
  rw [List.mem_flatMap]; refine ⟨da, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]; refine ⟨db, List.mem_range.mpr (by omega), ?_⟩
  cases hasRep with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrep; subst hrep; simp
  | true =>
    simp only [↓reduceIte] at hrep
    simp only [List.mem_cons, List.mem_map, List.mem_range]
    right; exact ⟨d1, by omega, rfl⟩

/-! ### Part 3: Linear Segment Helpers, Monotonicity, Tail Reduction, and 5D Polytope Soundness -/

private lemma list_getD_append {α : Type*} (l₁ l₂ : List α) (d : α) (r : ℕ) :
    (l₁ ++ l₂).getD r d = if r < l₁.length then l₁.getD r d else l₂.getD (r - l₁.length) d := by
  induction l₁ generalizing r with
  | nil => simp
  | cons a t ih =>
    cases r with
    | zero => simp
    | succ r' =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons,
        Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
      exact ih r'

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {r : ℕ}
    (hr : r < l₁.length) : (l₁ ++ l₂).getD r d = l₁.getD r d := by
  rw [list_getD_append, ite_eq_left_iff]; intro h; exact absurd hr h

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {r : ℕ}
    (hr : l₁.length ≤ r) : (l₁ ++ l₂).getD r d = l₂.getD (r - l₁.length) d := by
  rw [list_getD_append, ite_eq_right_iff]; intro h; exact absurd h (not_lt.mpr hr)

private lemma seg2 {α : Type*} (P : α → α → Prop) (d : α)
    {x₁ x₂ y₁ y₂ : List α} (hl : x₁.length = y₁.length)
    (h1 : ∀ r < x₁.length, P (x₁.getD r d) (y₁.getD r d))
    (h2 : ∀ r, P (x₂.getD r d) (y₂.getD r d)) :
    ∀ r, P ((x₁ ++ x₂).getD r d) ((y₁ ++ y₂).getD r d) := by
  intro r
  by_cases hr : r < x₁.length
  · rw [list_getD_append_left _ _ _ hr, list_getD_append_left _ _ _ (hl ▸ hr)]; exact h1 r hr
  · rw [list_getD_append_right _ _ _ (not_lt.mp hr),
      list_getD_append_right _ _ _ (hl ▸ not_lt.mp hr), hl]
    exact h2 (r - y₁.length)

private lemma seg3 {α : Type*} (P : α → α → α → Prop) (d : α)
    {x₁ x₂ y₁ y₂ z₁ z₂ : List α} (hxy : x₁.length = y₁.length) (hxz : x₁.length = z₁.length)
    (h1 : ∀ r < x₁.length, P (x₁.getD r d) (y₁.getD r d) (z₁.getD r d))
    (h2 : ∀ r, P (x₂.getD r d) (y₂.getD r d) (z₂.getD r d)) :
    ∀ r, P ((x₁ ++ x₂).getD r d) ((y₁ ++ y₂).getD r d) ((z₁ ++ z₂).getD r d) := by
  intro r
  by_cases hr : r < x₁.length
  · rw [list_getD_append_left _ _ _ hr, list_getD_append_left _ _ _ (hxy ▸ hr),
      list_getD_append_left _ _ _ (hxz ▸ hr)]
    exact h1 r hr
  · rw [list_getD_append_right _ _ _ (not_lt.mp hr),
      list_getD_append_right _ _ _ (hxy ▸ not_lt.mp hr),
      list_getD_append_right _ _ _ (hxz ▸ not_lt.mp hr), ← hxy, ← hxz]
    exact h2 (r - x₁.length)

lemma aRowScaled_length (aN aD da db d1 : ℕ) (hasRep : Bool) (k u m ev sv : ℕ) :
    (aRowScaled aN aD da db d1 hasRep k u m ev sv).length = (rowCaps da db d1 hasRep).length := by
  unfold aRowScaled rowCaps; cases hasRep <;> split_ifs <;> simp

lemma pureKRowScaled_length (aN aD da db d1 : ℕ) (hasRep : Bool) (k : ℕ) :
    (pureKRowScaled aN aD da db d1 hasRep k).length = (rowCaps da db d1 hasRep).length := by
  unfold pureKRowScaled rowCaps; cases hasRep <;> split_ifs <;> simp

lemma dotList_aRowScaled_mono (lam : List ℕ) (aN aD da db d1 : ℕ) (hasRep : Bool)
    (k u' m' ev' sv' u m ev sv : ℕ)
    (hu : u' ≤ u) (hm : m' ≤ m) (hev : ev' ≤ ev) (hsv : sv' ≤ sv)
    (hdisc : (u' = 0 ∧ m' = 0) → (u = 0 ∧ m = 0) ∨ k = 0) :
    dotList lam (aRowScaled aN aD da db d1 hasRep k u' m' ev' sv') ≤
    dotList lam (aRowScaled aN aD da db d1 hasRep k u m ev sv) := by
  refine dotList_mono_right (by rw [aRowScaled_length, aRowScaled_length]) fun r => ?_
  have hdisc_le : (if u' = 0 ∧ m' = 0 then psiDiscA k d1 else psiDiscABiMult sv' d1) ≤
      (if u = 0 ∧ m = 0 then psiDiscA k d1 else psiDiscABiMult sv d1) := by
    by_cases h1 : u' = 0 ∧ m' = 0
    · rcases hdisc h1 with h2 | hk0
      · simp [h1, h2]
      · subst hk0; simp [h1, psiDiscA]
    · by_cases h2 : u = 0 ∧ m = 0
      · omega
      · simp only [h1, h2, ↓reduceIte]; exact psiDiscABiMult_mono hsv d1
  unfold aRowScaled
  simp only [List.append_assoc]
  refine seg2 (· ≤ ·) 0 (by simp) (fun i hi => ?_)
    (seg2 (· ≤ ·) 0 (by cases hasRep <;> simp) (fun i _ => ?_)
    (seg2 (· ≤ ·) 0 (by simp) (fun i _ => ?_)
    (seg2 (· ≤ ·) 0 (by split_ifs <;> simp) (fun i _ => ?_)
    (fun _ => le_refl _)))) r
  · rcases i with _ | _ | i
    · simp
    · simp [Nat.mul_le_mul_right, hu]
    · simp at hi
  · cases hasRep with
    | false => simp
    | true =>
      rcases i with _ | _ | _ | _ | i
      · exact Nat.mul_le_mul_left _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_left _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact le_refl 0
  · rcases i with _ | _ | i
    · exact Nat.mul_le_mul_left _ (by omega)
    · exact Nat.mul_le_mul_right _ (by omega)
    · exact le_refl 0
  · by_cases hd : 1 ≤ d1
    · simp only [hd, ↓reduceIte]
      rcases i with _ | i
      · exact Nat.mul_le_mul_right _ hdisc_le
      · exact le_refl 0
    · simp [hd]

lemma dotList_tail_le (lam : List ℕ) (aN aD da db d1 : ℕ) (hasRep : Bool)
    (hlen : lam.length = (rowCaps da db d1 hasRep).length)
    (Δ u m ev sv : ℕ) :
    let kCut := max da db + 3
    let idxA := idxOrdA da d1 hasRep
    let idxB := idxOrdB da db d1 hasRep
    dotList lam (pureKRowScaled aN aD da db d1 hasRep kCut) +
      Δ * aD * (lam.getD 0 0 * (da + db) + lam.getD idxA 0 + lam.getD idxB 0) ≤
    dotList lam (aRowScaled aN aD da db d1 hasRep (kCut + Δ) u m ev sv) := by
  intro kCut idxA idxB
  have hzip_dot : ∀ (l a b : List ℕ), a.length = b.length →
      dotList l (List.zipWith (· + ·) a b) = dotList l a + dotList l b := by
    intro l a b hab
    induction l generalizing a b with
    | nil => simp [dotList]
    | cons x xs ih =>
      cases a with
      | nil => cases b with | nil => simp [dotList] | cons _ _ => simp at hab
      | cons a₀ as =>
        cases b with
        | nil => simp at hab
        | cons b₀ bs =>
          simp only [List.zipWith_cons_cons, dotList, ih as bs (by simpa using hab)]; ring
  have hdot_sum : ∀ (l v : List ℕ), l.length = v.length →
      dotList l v = ∑ r ∈ Finset.range l.length, l.getD r 0 * v.getD r 0 := by
    intro l v hlv
    induction l generalizing v with
    | nil => simp [dotList]
    | cons x xs ih =>
      cases v with
      | nil => simp at hlv
      | cons y ys =>
        simp only [dotList, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
          List.getD_cons_succ, ih ys (by simpa using hlv), add_comm]
  have hlen_t : (tailSlopeScaled aD da db d1 hasRep).length = (rowCaps da db d1 hasRep).length := by
    unfold tailSlopeScaled rowCaps; cases hasRep <;> split_ifs <;> simp
  have hrz : ∀ n i, (List.replicate n (0 : ℕ)).getD i 0 = 0 := by
    intro n i; induction n generalizing i with
    | zero => simp
    | succ k ih =>
      cases i with
      | zero => simp [List.replicate_succ]
      | succ i' => simpa [List.replicate_succ] using ih i'
  have htail_val : ∀ r, (tailSlopeScaled aD da db d1 hasRep).getD r 0 =
      if r = 0 then (da + db) * aD else if r = idxA then aD else if r = idxB then aD else 0 := by
    let pfx : List ℕ :=
      (if hasRep then [0, 0, 0, 0] else []) ++ [0, 0] ++
      (if 1 ≤ d1 then [0] else []) ++ List.replicate da 0
    have hpfx_len : pfx.length = idxA - 2 := by
      dsimp only [pfx, idxA, idxOrdA]; cases hasRep <;> split_ifs <;> simp <;> omega
    have hidxA_ge : 2 ≤ idxA := by dsimp only [idxA, idxOrdA]; cases hasRep <;> split_ifs <;> omega
    have hza : ∀ (l₁ l₂ : List ℕ), (∀ i, l₁.getD i 0 = 0) → (∀ i, l₂.getD i 0 = 0) →
        ∀ i, (l₁ ++ l₂).getD i 0 = 0 := fun l₁ l₂ h1 h2 i => by
      rw [list_getD_append]; split_ifs <;> [exact h1 _; exact h2 _]
    have hpfx_zero : ∀ i, pfx.getD i 0 = 0 := by
      dsimp only [pfx]
      refine hza _ _ (hza _ _ (hza _ _ ?_ ?_) ?_) (hrz da)
      · cases hasRep with
        | false => intro i; simp
        | true => intro i; rcases i with _ | _ | _ | _ | i <;> simp
      · intro i; rcases i with _ | _ | i <;> simp
      · split_ifs
        · intro i; rcases i with _ | i <;> simp
        · intro i; simp
    have htail_eq : tailSlopeScaled aD da db d1 hasRep =
        [(da + db) * aD, 0] ++ (pfx ++ ([aD] ++ (List.replicate db 0 ++ [aD]))) := by
      unfold tailSlopeScaled; dsimp only [pfx]; simp only [List.append_assoc]
    intro r; rw [htail_eq]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · by_cases hr1 : r = 1
      · subst hr1
        have h1A : (1 : ℕ) ≠ idxA := by omega
        have h1B : (1 : ℕ) ≠ idxB := by dsimp only [idxB, idxOrdB]; omega
        simp [h1A, h1B]
      · rw [list_getD_append_right _ _ _ (by simp; omega)]
        simp only [List.length_cons, List.length_nil]
        by_cases hrA : r < idxA
        · rw [list_getD_append_left _ _ _ (by rw [hpfx_len]; omega), hpfx_zero]
          simp [hr0, show r ≠ idxA by omega, show r ≠ idxB by dsimp only [idxB, idxOrdB]; omega]
        · rw [list_getD_append_right _ _ _ (by rw [hpfx_len]; omega), hpfx_len]
          by_cases heqA : r = idxA
          · subst heqA; rw [show idxA - 2 - (idxA - 2) = 0 by omega]; simp [hr0]
          · rw [list_getD_append_right _ _ _ (by simp; omega)]
            simp only [List.length_cons, List.length_nil]
            by_cases hrB : r < idxB
            · rw [list_getD_append_left _ _ _ (by simp only [List.length_replicate]; dsimp only [idxB, idxOrdB] at hrB; omega), hrz]
              simp [hr0, heqA, ne_of_lt hrB]
            · rw [list_getD_append_right _ _ _ (by simp only [List.length_replicate]; dsimp only [idxB, idxOrdB] at hrB; omega)]
              simp only [List.length_replicate]
              by_cases heqB : r = idxB
              · subst heqB
                rw [show idxB - 2 - (idxA - 2) - 1 - db = 0 by dsimp only [idxB, idxOrdB]; omega]
                simp [hr0, heqA]
              · have hgt : 1 ≤ r - 2 - (idxA - 2) - 1 - db := by dsimp only [idxB, idxOrdB] at hrB heqB; omega
                cases hd : r - 2 - (idxA - 2) - 1 - db with
                | zero => omega
                | succ t => simp [hr0, heqA, heqB]
  have htail_dot : dotList lam ((tailSlopeScaled aD da db d1 hasRep).map (Δ * ·)) =
      Δ * aD * (lam.getD 0 0 * (da + db) + lam.getD idxA 0 + lam.getD idxB 0) := by
    rw [hdot_sum lam _ (by rw [List.length_map, hlen_t, hlen])]
    have hlt0 : 0 < lam.length := by
      rw [hlen]; unfold rowCaps; cases hasRep <;> split_ifs <;> simp
    have hltA : idxA < lam.length := by
      rw [hlen]; dsimp only [idxA]; unfold rowCaps idxOrdA; cases hasRep <;> split_ifs <;> simp <;> omega
    have hltB : idxB < lam.length := by
      rw [hlen]; dsimp only [idxB]; unfold rowCaps idxOrdB idxOrdA; cases hasRep <;> split_ifs <;> simp <;> omega
    have h0A : 0 < idxA := by dsimp only [idxA]; unfold idxOrdA; cases hasRep <;> split_ifs <;> omega
    have hAB : idxA < idxB := by dsimp only [idxB]; unfold idxOrdB; omega
    have hmem : ∀ r ∈ Finset.range lam.length,
        lam.getD r 0 * ((tailSlopeScaled aD da db d1 hasRep).map (Δ * ·)).getD r 0 =
        (if r = 0 then lam.getD 0 0 * (Δ * ((da + db) * aD)) else 0) +
        (if r = idxA then lam.getD idxA 0 * (Δ * aD) else 0) +
        (if r = idxB then lam.getD idxB 0 * (Δ * aD) else 0) := by
      intro r hr
      have hr' : r < (tailSlopeScaled aD da db d1 hasRep).length := by
        rw [hlen_t, ← hlen]; exact Finset.mem_range.mp hr
      have hmap : ((tailSlopeScaled aD da db d1 hasRep).map (Δ * ·)).getD r 0 =
          Δ * (tailSlopeScaled aD da db d1 hasRep).getD r 0 := by
        simp [List.getD_eq_getElem?_getD, hr']
      rw [hmap, htail_val r]
      by_cases h1 : r = 0
      · subst h1; simp [ne_of_lt h0A, ne_of_lt (h0A.trans hAB)]
      · by_cases h2 : r = idxA
        · subst h2; simp [h1, ne_of_lt hAB]
        · by_cases h3 : r = idxB
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    rw [Finset.sum_congr rfl hmem, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_range.mpr hlt0, Finset.mem_range.mpr hltA,
      Finset.mem_range.mpr hltB, ↓reduceIte]
    ring
  rw [← htail_dot, ← hzip_dot lam _ _ (by rw [pureKRowScaled_length, List.length_map, hlen_t])]
  refine dotList_mono_right (by
    rw [List.length_zipWith, pureKRowScaled_length, List.length_map, hlen_t, aRowScaled_length, min_self])
    fun r => ?_
  have hzip_get : ∀ (a b : List ℕ) (i : ℕ), a.length = b.length →
      (List.zipWith (· + ·) a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
    intro a b i hab
    induction a generalizing b i with
    | nil => cases b <;> simp at hab ⊢
    | cons a₀ as ih =>
      cases b with
      | nil => simp at hab
      | cons b₀ bs =>
        cases i with
        | zero => simp
        | succ i' => simpa using ih bs i' (by simpa using hab)
  rw [hzip_get _ _ r (by rw [pureKRowScaled_length, List.length_map, hlen_t])]
  have hmap : ((tailSlopeScaled aD da db d1 hasRep).map (Δ * ·)).getD r 0 =
      Δ * (tailSlopeScaled aD da db d1 hasRep).getD r 0 := by
    by_cases hr : r < (tailSlopeScaled aD da db d1 hasRep).length
    · simp [List.getD_eq_getElem?_getD, hr]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hr)]
  rw [hmap]
  have hpsi := psiTrue_tail_eq da db Δ
  have hordA : ordAUni (kCut + Δ) da = ordAUni kCut da + Δ := by
    have h1 : kCut + Δ ≠ 0 := by omega
    have h2 : kCut + Δ ≠ da + 1 := by omega
    have h3 : kCut ≠ 0 := by omega
    have h4 : kCut ≠ da + 1 := by omega
    simp only [ordAUni, multA, h1, h2, h3, h4, ↓reduceIte]; omega
  have hordB : ordBUni (kCut + Δ) db = ordBUni kCut db + Δ := by
    have h1 : kCut + Δ ≠ 0 := by omega
    have h3 : kCut ≠ 0 := by omega
    by_cases hdb : db = 0
    · simp only [ordBUni, h1, h3, hdb, ↓reduceIte]
    · simp only [ordBUni, h1, h3, hdb, ↓reduceIte]; omega
  unfold pureKRowScaled tailSlopeScaled aRowScaled
  simp only [List.append_assoc]
  refine seg3 (fun p t a => p + Δ * t ≤ a) 0 (by simp) (by simp) (fun i hi => ?_)
    (seg3 (fun p t a => p + Δ * t ≤ a) 0 (by cases hasRep <;> simp) (by cases hasRep <;> simp) (fun i _ => ?_)
    (seg3 (fun p t a => p + Δ * t ≤ a) 0 (by simp) (by simp) (fun i _ => ?_)
    (seg3 (fun p t a => p + Δ * t ≤ a) 0 (by split_ifs <;> simp) (by split_ifs <;> simp) (fun i _ => ?_)
    (seg3 (fun p t a => p + Δ * t ≤ a) 0 (by simp) (by simp) (fun i hi => ?_)
    (seg3 (fun p t a => p + Δ * t ≤ a) 0 (by simp) (by simp) (fun i hi => ?_)
    (seg3 (fun p t a => p + Δ * t ≤ a) 0 (by simp) (by simp) (fun i hi => ?_) (fun i => ?_))))))) r
  · rcases i with _ | _ | i
    · simp only [List.getD_cons_zero]; rw [hpsi]; nlinarith
    · simp only [List.getD_cons_succ, List.getD_cons_zero]; omega
    · simp at hi
  · cases hasRep with
    | false => simp
    | true => rcases i with _ | _ | _ | _ | i <;> simp
  · rcases i with _ | _ | i <;> simp
  · split_ifs <;> (rcases i with _ | i <;> simp)
  · simp only [List.length_map, List.length_range] at hi
    rw [hrz]
    simp only [mul_zero, add_zero, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact Nat.mul_le_mul_left _ (by unfold multA; dsimp only [kCut]; split_ifs <;> omega)
  · rcases i with _ | i
    · simp only [List.getD_cons_zero]; rw [hordA]; nlinarith
    · simp at hi
  · simp only [List.length_map, List.length_range] at hi
    rw [hrz]
    simp only [mul_zero, add_zero, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact Nat.mul_le_mul_left _ (by unfold multB; dsimp only [kCut]; split_ifs <;> omega)
  · rcases i with _ | i
    · simp only [List.getD_cons_zero]; rw [hordB]; nlinarith
    · simp

lemma rawRowNat_le_cap (da db d1 : ℕ) (hasRep : Bool) (k u m ev sv r : ℕ)
    (hpos : (rowCaps da db d1 hasRep).getD r 0 ≠ 0) :
    (rawRowNat da db d1 hasRep k u m ev sv).getD r 0 ≤ (rowCaps da db d1 hasRep).getD r 0 := by
  suffices ∀ i, (rowCaps da db d1 hasRep).getD i 0 ≠ 0 →
      (rawRowNat da db d1 hasRep k u m ev sv).getD i 0 ≤ (rowCaps da db d1 hasRep).getD i 0 from
    this r hpos
  unfold rawRowNat rowCaps
  simp only [List.append_assoc]
  refine seg2 (fun a c => c ≠ 0 → a ≤ c) 0 (by simp) (fun i hi hc => ?_)
    (seg2 (fun a c => c ≠ 0 → a ≤ c) 0 (by cases hasRep <;> simp) (fun i _ hc => ?_)
    (seg2 (fun a c => c ≠ 0 → a ≤ c) 0 (by simp) (fun i _ hc => ?_)
    (seg2 (fun a c => c ≠ 0 → a ≤ c) 0 (by split_ifs <;> simp) (fun i _ hc => ?_)
    (seg2 (fun a c => c ≠ 0 → a ≤ c) 0 (by simp) (fun i hi _ => ?_)
    (seg2 (fun a c => c ≠ 0 → a ≤ c) 0 (by simp) (fun i hi hc => ?_)
    (seg2 (fun a c => c ≠ 0 → a ≤ c) 0 (by simp) (fun i hi _ => ?_) (fun i hc => ?_)))))))
  · rcases i with _ | _ | i <;> simp at hc hi ⊢
  · cases hasRep with
    | false => simp at hc
    | true =>
      rcases i with _ | _ | _ | _ | i <;> simp at hc ⊢
  · rcases i with _ | _ | i <;> simp at hc ⊢
  · split_ifs at hc ⊢ <;> (rcases i with _ | i <;> simp at hc)
  · simp only [List.length_map, List.length_range] at hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]; exact Nat.min_le_right _ _
  · rcases i with _ | i <;> simp at hc hi
  · simp only [List.length_map, List.length_range] at hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]; exact Nat.min_le_right _ _
  · rcases i with _ | i <;> simp at hc

lemma aRowScaled_eq_scale_raw (aN aD da db d1 : ℕ) (hasRep : Bool) (k u m ev sv r : ℕ) :
    (aRowScaled aN aD da db d1 hasRep k u m ev sv).getD r 0 =
    (if (rowCaps da db d1 hasRep).getD r 0 = 0 then aD else aN) *
      (rawRowNat da db d1 hasRep k u m ev sv).getD r 0 := by
  unfold aRowScaled rowCaps rawRowNat
  simp only [List.append_assoc]
  refine seg3 (fun a c raw => a = (if c = 0 then aD else aN) * raw) 0 (by simp) (by simp) (fun i hi => ?_)
    (seg3 (fun a c raw => a = (if c = 0 then aD else aN) * raw) 0
      (by cases hasRep <;> simp) (by cases hasRep <;> simp) (fun i _ => ?_)
    (seg3 (fun a c raw => a = (if c = 0 then aD else aN) * raw) 0 (by simp) (by simp) (fun i _ => ?_)
    (seg3 (fun a c raw => a = (if c = 0 then aD else aN) * raw) 0
      (by split_ifs <;> simp) (by split_ifs <;> simp) (fun i _ => ?_)
    (seg3 (fun a c raw => a = (if c = 0 then aD else aN) * raw) 0 (by simp) (by simp) (fun i hi => ?_)
    (seg3 (fun a c raw => a = (if c = 0 then aD else aN) * raw) 0 (by simp) (by simp) (fun i hi => ?_)
    (seg3 (fun a c raw => a = (if c = 0 then aD else aN) * raw) 0 (by simp) (by simp) (fun i hi => ?_)
      (fun i => ?_))))))) r
  · rcases i with _ | _ | i
    · simp [mul_comm]
    · simp [mul_comm]
    · simp at hi
  · cases hasRep with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      rcases i with _ | _ | _ | _ | i
      · simp only [List.getD_cons_zero]
        split_ifs with h0
        · rw [h0]; simp
        · rfl
      · simp [mul_comm]
      · simp only [List.getD_cons_succ, List.getD_cons_zero]
        split_ifs with h0
        · rw [h0]; simp
        · rfl
      · simp [mul_comm]
      · simp
  · rcases i with _ | _ | i
    · simp only [List.getD_cons_zero]
      split_ifs with h0
      · rw [h0]; simp
      · rfl
    · simp [mul_comm]
    · simp
  · by_cases hd : 1 ≤ d1
    · simp only [hd, ↓reduceIte]
      rcases i with _ | i <;> simp [mul_comm]
    · simp [hd]
  · simp only [List.length_map, List.length_range] at hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, show da - i ≠ 0 by omega, ↓reduceIte]
  · rcases i with _ | i
    · simp [mul_comm]
    · simp at hi
  · simp only [List.length_map, List.length_range] at hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, show db - i ≠ 0 by omega, ↓reduceIte]
  · rcases i with _ | i <;> simp [mul_comm]

/-- Algebraic node data at `n` evaluation sites for an irreducible `f = A Y₁ + B`. -/
structure NodeData (n da db d1 : ℕ) (hasRep : Bool) where
  k : Fin n → ℕ
  u : Fin n → ℕ
  m : Fin n → ℕ
  ev : Fin n → ℕ
  sv : Fin n → ℕ
  h_req : ∀ i, reqMult (k i) ≤ u i + ev i + sv i
  h_rep : if hasRep then ∀ i, 2 * m i ≤ ev i ∧ ev i ≤ (da - d1) * m i
          else ∀ i, m i = 0 ∧ ev i = 0
  h_d1_zero : d1 = 0 → ∀ i, sv i = 0

/-- A continuous factorization parameter vector in the 5D polytope `[omLo, omHi]`. -/
structure PolytopePoint (da db d1 : ℕ) (hasRep : Bool) (omLo omHi : ℚ) where
  ω : ℚ
  wUni : ℚ
  w1 : ℚ
  wM : ℚ
  wE : ℚ
  h_om_lo : omLo ≤ ω
  h_om_hi : ω ≤ omHi
  h_wUni : 0 ≤ wUni
  h_w1 : (d1 : ℚ) ≤ w1
  h_sum : wUni + w1 + wE ≤ ω - 1
  h_rep : if hasRep then ((da - d1 : ℕ) : ℚ) ≤ wE ∧ 1 ≤ wM ∧ 2 * wM ≤ wE
          else wM = 0 ∧ wE = 0

/-- Algebraic RHS bounds for all `R` rows at agreement densities `d : Fin n → ℚ`. -/
def SatisfiesBounds {n da db d1 : ℕ} {hasRep : Bool} {omLo omHi : ℚ}
    (rho : ℚ) (nd : NodeData n da db d1 hasRep) (d : Fin n → ℚ)
    (P : PolytopePoint da db d1 hasRep omLo omHi) : Prop :=
  let caps := rowCaps da db d1 hasRep
  let br := bRowRat rho da db d1 hasRep P.ω P.wUni P.w1 P.wM P.wE
  ∀ r < caps.length,
    if caps.getD r 0 = 0 then
      (∑ i : Fin n, ((rawRowNat da db d1 hasRep (nd.k i) (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)).getD r 0 : ℚ)) ≤
        (n : ℚ) * br.getD r 0
    else
      (∑ i : Fin n, d i * ((rawRowNat da db d1 hasRep (nd.k i) (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)).getD r 0 : ℚ)) ≤
        (n : ℚ) * br.getD r 0

/-- Every continuous point `P` in the 5D polytope satisfies the vertex-checked affine inequality. -/
lemma polytope_affine_le_of_vertices (cfg : RateCfg) (c : PolytopeCert)
    (hcfg_om : 0 < cfg.omMaxDen) (hcfg_rho : 0 < cfg.rhoDen) (hcfg_v : 0 < cfg.vDen)
    (hlam : 0 < c.lamDen) (hnu : 0 < c.nuDen) (hslD : 0 < c.slackDen)
    (hrep_deg : c.hasRep = true → c.d1 + 2 ≤ c.da)
    (hnorep_deg : c.hasRep = false → c.d1 = c.da)
    (hverts : ∀ V ∈ polytopeVerticesScaled
        (max 1 (max (c.da + 1) c.db) * cfg.omMaxDen) cfg.omMaxNum cfg.omMaxDen
        c.d1 (c.da - c.d1) c.hasRep,
      let S := 2 * cfg.omMaxDen
      let bDen := c.lamDen * S * cfg.rhoDen
      let dotB := dotList c.lamNums (bRowScaled cfg.omMaxDen c.da c.db c.d1 c.hasRep V)
      c.nuPos * bDen * c.slackDen * cfg.vDen +
        dotB * c.nuDen * c.slackDen * cfg.vDen +
        c.slackNum * c.nuDen * bDen * cfg.vDen ≤
      (cfg.v0Num * S + cfg.v1Num * V.1) * c.nuDen * c.lamDen * cfg.rhoDen * c.slackDen)
    (hom_lo_nat : max 1 (max (c.da + 1) c.db) * cfg.omMaxDen ≤ cfg.omMaxNum)
    (P : PolytopePoint c.da c.db c.d1 c.hasRep
      (max 1 (max (c.da + 1) c.db) : ℚ) ((cfg.omMaxNum : ℚ) / (cfg.omMaxDen : ℚ))) :
    (c.nuPos : ℚ) / (c.nuDen : ℚ) +
      dotRat c.lamNums (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep
        P.ω P.wUni P.w1 P.wM P.wE) / (c.lamDen : ℚ) +
      (c.slackNum : ℚ) / (c.slackDen : ℚ) ≤
    (cfg.v0Num : ℚ) / (cfg.vDen : ℚ) + ((cfg.v1Num : ℚ) / (cfg.vDen : ℚ)) * P.ω := by
  let omLo : ℚ := (max 1 (max (c.da + 1) c.db) : ℚ)
  let omHi : ℚ := (cfg.omMaxNum : ℚ) / (cfg.omMaxDen : ℚ)
  set S : ℕ := 2 * cfg.omMaxDen
  have hS_pos : (0 : ℚ) < (S : ℚ) := by positivity
  have hom_lo_le : omLo ≤ omHi := by
    dsimp only [omLo, omHi]
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < cfg.omMaxDen)]
    exact_mod_cast hom_lo_nat
  let G : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ := fun ω wUni w1 wM wE =>
    (c.nuPos : ℚ) / (c.nuDen : ℚ) +
    dotRat c.lamNums (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep ω wUni w1 wM wE) /
      (c.lamDen : ℚ) +
    (c.slackNum : ℚ) / (c.slackDen : ℚ) -
    ((cfg.v0Num : ℚ) / (cfg.vDen : ℚ) + ((cfg.v1Num : ℚ) / (cfg.vDen : ℚ)) * ω)
  -- Property 1: `G` is affine!
  have hG_convex : ∀ (t : ℚ) (ω₁ u₁ a₁ m₁ e₁ ω₂ u₂ a₂ m₂ e₂ : ℚ),
      G ((1 - t) * ω₁ + t * ω₂) ((1 - t) * u₁ + t * u₂) ((1 - t) * a₁ + t * a₂)
        ((1 - t) * m₁ + t * m₂) ((1 - t) * e₁ + t * e₂) =
      (1 - t) * G ω₁ u₁ a₁ m₁ e₁ + t * G ω₂ u₂ a₂ m₂ e₂ := by
    intro t ω₁ u₁ a₁ m₁ e₁ ω₂ u₂ a₂ m₂ e₂
    have hdot_aff : ∀ (l : List ℕ) (x y : List ℚ), x.length = y.length →
        dotRat l (List.zipWith (fun p q => (1 - t) * p + t * q) x y) =
        (1 - t) * dotRat l x + t * dotRat l y := by
      intro l x y hxy
      induction l generalizing x y with
      | nil => simp [dotRat]
      | cons a as ih =>
        cases x with
        | nil => cases y <;> simp at hxy ⊢; simp [dotRat]
        | cons x₀ xs =>
          cases y with
          | nil => simp at hxy
          | cons y₀ ys =>
            simp only [List.zipWith_cons_cons, dotRat, ih xs ys (by simpa using hxy)]; ring
    have hz_app : ∀ (x₁ x₂ y₁ y₂ : List ℚ), x₁.length = y₁.length →
        List.zipWith (fun p q => (1 - t) * p + t * q) (x₁ ++ x₂) (y₁ ++ y₂) =
        List.zipWith (fun p q => (1 - t) * p + t * q) x₁ y₁ ++
        List.zipWith (fun p q => (1 - t) * p + t * q) x₂ y₂ := by
      intro x₁ x₂ y₁ y₂ hl
      induction x₁ generalizing y₁ with
      | nil => cases y₁ <;> simp at hl ⊢
      | cons a as ih => cases y₁ with | nil => simp at hl | cons b bs => simp [ih bs (by simpa using hl)]
    have hz_map : ∀ (n : ℕ) (f g : ℕ → ℚ),
        List.zipWith (fun p q => (1 - t) * p + t * q)
          ((List.range n).map f) ((List.range n).map g) =
        (List.range n).map (fun j => (1 - t) * f j + t * g j) := by
      intro n f g
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_append, List.map_append,
          hz_app _ _ _ _ (by simp), ih]; simp
    have hb_aff : bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep
        ((1 - t) * ω₁ + t * ω₂) ((1 - t) * u₁ + t * u₂) ((1 - t) * a₁ + t * a₂)
        ((1 - t) * m₁ + t * m₂) ((1 - t) * e₁ + t * e₂) =
        List.zipWith (fun p q => (1 - t) * p + t * q)
          (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep ω₁ u₁ a₁ m₁ e₁)
          (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep ω₂ u₂ a₂ m₂ e₂) := by
      unfold bRowRat
      simp only [List.append_assoc]
      have hz_s : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ : List ℚ), a₁.length = b₁.length →
          c₁ = List.zipWith (fun p q => (1 - t) * p + t * q) a₁ b₁ →
          c₂ = List.zipWith (fun p q => (1 - t) * p + t * q) a₂ b₂ →
          c₁ ++ c₂ = List.zipWith (fun p q => (1 - t) * p + t * q) (a₁ ++ a₂) (b₁ ++ b₂) := by
        intro a₁ a₂ b₁ b₂ c₁ c₂ hl h1 h2; rw [hz_app _ _ _ _ hl, h1, h2]
      refine hz_s _ _ _ _ _ _ (by simp)
        (by simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.cons.injEq, and_true]; exact ⟨by ring, by ring⟩) ?_
      refine hz_s _ _ _ _ _ _ (by cases c.hasRep <;> simp) ?_ ?_
      · cases c.hasRep with
        | false => simp
        | true =>
          simp only [↓reduceIte, List.zipWith_cons_cons, List.zipWith_nil_left, List.cons.injEq, and_true]
          exact ⟨by ring, by ring, by ring, by ring⟩
      refine hz_s _ _ _ _ _ _ (by simp)
        (by simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.cons.injEq, and_true]; exact ⟨by ring, by ring⟩) ?_
      refine hz_s _ _ _ _ _ _ (by split_ifs <;> simp) ?_ ?_
      · split_ifs
        · simp only [List.zipWith_cons_cons, List.zipWith_nil_left]; congr 1; ring
        · simp
      refine hz_s _ _ _ _ _ _ (by simp) (by rw [hz_map]; refine List.map_congr_left fun j _ => by ring) ?_
      refine hz_s _ _ _ _ _ _ (by simp) (by simp only [List.zipWith_cons_cons, List.zipWith_nil_left]; congr 1; ring) ?_
      refine hz_s _ _ _ _ _ _ (by simp) (by rw [hz_map]; refine List.map_congr_left fun j _ => by ring) ?_
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left]; congr 1; ring
    have hblen : (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep ω₁ u₁ a₁ m₁ e₁).length =
        (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep ω₂ u₂ a₂ m₂ e₂).length := by
      unfold bRowRat; cases c.hasRep <;> split_ifs <;> simp
    dsimp only [G]; rw [hb_aff, hdot_aff _ _ _ hblen]; ring
  -- Property 2: `G` is monotone in `wUni`
  have hG_mono_wUni : ∀ ω u₁ u₂ a m e, u₁ ≤ u₂ → G ω u₁ a m e ≤ G ω u₂ a m e := by
    intro ω u₁ u₂ a m e hu; dsimp only [G]
    suffices dotRat c.lamNums (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep ω u₁ a m e) ≤
        dotRat c.lamNums (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep ω u₂ a m e) by
      linarith [div_le_div_of_nonneg_right this (by positivity : (0 : ℚ) ≤ c.lamDen)]
    cases hlam_list : c.lamNums with
    | nil => simp [dotRat]
    | cons l0 ls =>
      cases ls with
      | nil => simp [dotRat, bRowRat]
      | cons l1 ls' =>
        simp only [bRowRat, List.cons_append, dotRat]
        have : (0 : ℚ) ≤ (l1 : ℚ) * (1 / (cfg.rhoDen : ℚ)) := by positivity
        nlinarith
  -- Property 3: `G ≤ 0` at every scaled vertex `V`
  have hG_vert : ∀ V ∈ polytopeVerticesScaled
      (max 1 (max (c.da + 1) c.db) * cfg.omMaxDen) cfg.omMaxNum cfg.omMaxDen
      c.d1 (c.da - c.d1) c.hasRep,
      G ((V.1 : ℚ) / S) ((V.2.1 : ℚ) / S) ((V.2.2.1 : ℚ) / S)
        ((V.2.2.2.1 : ℚ) / S) ((V.2.2.2.2 : ℚ) / S) ≤ 0 := by
    intro V hV
    have hVnat := hverts V hV
    have hV_valid : (S ≤ V.1) ∧ (c.da * S ≤ V.1 - S) ∧ (c.db * S ≤ V.1) ∧
        (c.d1 * S ≤ V.2.2.1) ∧
        (c.hasRep = true → S ≤ V.2.2.2.1 ∧ (c.da - c.d1) * S ≤ V.2.2.2.2) := by
      have hmul_om : ∀ omNum : ℕ, max 1 (max (c.da + 1) c.db) * cfg.omMaxDen ≤ omNum →
          S ≤ 2 * omNum ∧ c.da * S ≤ 2 * omNum - S ∧ c.db * S ≤ 2 * omNum := by
        intro omNum hom
        have h1 : 1 * S ≤ 2 * omNum := by
          have : 1 * cfg.omMaxDen ≤ omNum := le_trans (Nat.mul_le_mul_right _ (le_max_left _ _)) hom
          dsimp only [S]; omega
        have h2 : (c.da + 1) * S ≤ 2 * omNum := by
          have : (c.da + 1) * cfg.omMaxDen ≤ omNum :=
            le_trans (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _))) hom
          dsimp only [S]; nlinarith
        have h3 : c.db * S ≤ 2 * omNum := by
          have : c.db * cfg.omMaxDen ≤ omNum :=
            le_trans (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _))) hom
          dsimp only [S]; nlinarith only [this]
        have hda_eq : c.da * S + S = (c.da + 1) * S := by ring
        exact ⟨by omega, by omega, h3⟩
      have hmk : ∀ omNum : ℕ, max 1 (max (c.da + 1) c.db) * cfg.omMaxDen ≤ omNum →
          ∀ W ∈ (let omS := 2 * omNum; let waS := omS - S
            if !c.hasRep then
              if waS > c.d1 * S then [(omS, waS - c.d1 * S, c.d1 * S, 0, 0), (omS, 0, waS, 0, 0)]
              else [(omS, waS - c.d1 * S, c.d1 * S, 0, 0)]
            else
              let remS := waS - c.d1 * S; let dES := (c.da - c.d1) * S
              [(omS, remS - dES, c.d1 * S, S, dES), (omS, remS - dES, c.d1 * S, (c.da - c.d1) * cfg.omMaxDen, dES),
               (omS, 0, waS - dES, S, dES), (omS, 0, waS - dES, (c.da - c.d1) * cfg.omMaxDen, dES),
               (omS, 0, c.d1 * S, S, remS), (omS, 0, c.d1 * S, remS / 2, remS)]),
          S ≤ W.1 ∧ c.da * S ≤ W.1 - S ∧ c.db * S ≤ W.1 ∧ c.d1 * S ≤ W.2.2.1 ∧
          (c.hasRep = true → S ≤ W.2.2.2.1 ∧ (c.da - c.d1) * S ≤ W.2.2.2.2) := by
        intro omNum hom W hW
        rcases hmul_om omNum hom with ⟨hS1, hdaS, hdbS⟩
        cases hhr : c.hasRep with
        | false =>
          have hd1 := hnorep_deg hhr
          have hd1S : c.d1 * S ≤ 2 * omNum - S := by rw [hd1]; exact hdaS
          by_cases hgt : 2 * omNum - S > c.d1 * S
          · simp only [hhr, Bool.not_false, hgt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hW
            rcases hW with rfl | rfl
            · exact ⟨hS1, hdaS, hdbS, le_refl _, fun h => by simp at h⟩
            · exact ⟨hS1, hdaS, hdbS, hd1S, fun h => by simp at h⟩
          · simp only [hhr, Bool.not_false, hgt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hW
            subst hW
            exact ⟨hS1, hdaS, hdbS, le_refl _, fun h => by simp at h⟩
        | true =>
          have hd1 := hrep_deg hhr
          have hdE_sum : c.d1 * S + (c.da - c.d1) * S = c.da * S := by
            rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
          have hdE2 : 2 ≤ c.da - c.d1 := by omega
          have hhalf1 : S ≤ (c.da - c.d1) * cfg.omMaxDen := by
            have := Nat.mul_le_mul_right cfg.omMaxDen hdE2
            dsimp only [S]; omega
          have h2S_le : 2 * S ≤ (c.da - c.d1) * S := Nat.mul_le_mul_right S hdE2
          have hhalf2 : S ≤ (2 * omNum - S - c.d1 * S) / 2 := by omega
          have hc_d1 : c.d1 * S ≤ 2 * omNum - S - (c.da - c.d1) * S := by omega
          have hc_dE : (c.da - c.d1) * S ≤ 2 * omNum - S - c.d1 * S := by omega
          simp only [hhr, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hW
          rcases hW with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hS1, hdaS, hdbS, le_refl _, fun _ => ⟨le_refl _, le_refl _⟩⟩
          · exact ⟨hS1, hdaS, hdbS, le_refl _, fun _ => ⟨hhalf1, le_refl _⟩⟩
          · exact ⟨hS1, hdaS, hdbS, hc_d1, fun _ => ⟨le_refl _, le_refl _⟩⟩
          · exact ⟨hS1, hdaS, hdbS, hc_d1, fun _ => ⟨hhalf1, le_refl _⟩⟩
          · exact ⟨hS1, hdaS, hdbS, le_refl _, fun _ => ⟨le_refl _, hc_dE⟩⟩
          · exact ⟨hS1, hdaS, hdbS, le_refl _, fun _ => ⟨hhalf2, hc_dE⟩⟩
      unfold polytopeVerticesScaled at hV
      rw [List.mem_append] at hV
      rcases hV with hV | hV
      · exact hmk _ (le_refl _) V hV
      · exact hmk _ hom_lo_nat V hV
    have hdot_eq : dotRat c.lamNums
        (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep
          ((V.1 : ℚ) / S) ((V.2.1 : ℚ) / S) ((V.2.2.1 : ℚ) / S)
          ((V.2.2.2.1 : ℚ) / S) ((V.2.2.2.2 : ℚ) / S)) =
        (dotList c.lamNums (bRowScaled cfg.omMaxDen c.da c.db c.d1 c.hasRep V) : ℚ) /
          ((S : ℚ) * (cfg.rhoDen : ℚ)) := by
      rcases hV_valid with ⟨hS1, hdaS, hdbS, hd1S, hrepS⟩
      have hS_ne : (S : ℚ) ≠ 0 := ne_of_gt hS_pos
      have hr_ne : (cfg.rhoDen : ℚ) ≠ 0 := by positivity
      have hwa : (V.1 : ℚ) / S - 1 = ((V.1 - S : ℕ) : ℚ) / S := by
        rw [Nat.cast_sub hS1]; field_simp [hS_ne]
      have hres_le : c.da * c.db * S ≤ c.da * V.1 + c.db * (V.1 - S) := by
        have h1 : c.da * (c.db * S) ≤ c.da * V.1 := Nat.mul_le_mul_left c.da hdbS
        linarith only [h1, Nat.zero_le (c.db * (V.1 - S))]
      rcases V with ⟨omS, wUniS, w1S, wMS, wES⟩
      have hcast_list : bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep
          ((omS : ℚ) / S) ((wUniS : ℚ) / S) ((w1S : ℚ) / S)
          ((wMS : ℚ) / S) ((wES : ℚ) / S) =
          (bRowScaled cfg.omMaxDen c.da c.db c.d1 c.hasRep (omS, wUniS, w1S, wMS, wES)).map
            (fun (x : ℕ) => (x : ℚ) / ((S : ℚ) * (cfg.rhoDen : ℚ))) := by
        have hma : ∀ (x₁ x₂ : List ℚ) (y₁ y₂ : List ℕ) (f : ℕ → ℚ),
            x₁ = y₁.map f → x₂ = y₂.map f → x₁ ++ x₂ = (y₁ ++ y₂).map f := by
          intro x₁ x₂ y₁ y₂ f h1 h2; rw [List.map_append, h1, h2]
        unfold bRowRat bRowScaled
        dsimp only []
        simp only [List.append_assoc]
        refine hma _ _ _ _ _ ?_ ?_
        · simp only [List.map_cons, List.map_nil]
          congr 1
          · rw [hwa, Nat.cast_sub hres_le]; push_cast [hS1]; field_simp [hS_ne, hr_ne]
          · congr 1; field_simp [hS_ne, hr_ne]
        refine hma _ _ _ _ _ ?_ ?_
        · cases hhr : c.hasRep with
          | false => simp
          | true =>
            rcases hrepS hhr with ⟨hMS, hES⟩
            simp only [↓reduceIte, List.map_cons, List.map_nil]
            congr 1; · field_simp [hS_ne, hr_ne]
            congr 1; · rw [Nat.cast_sub hMS]; field_simp [hS_ne, hr_ne]
            congr 1; · field_simp [hS_ne, hr_ne]
            congr 1; · rw [Nat.cast_sub hES]; push_cast; field_simp [hS_ne, hr_ne]
        refine hma _ _ _ _ _ ?_ ?_
        · simp only [List.map_cons, List.map_nil]
          congr 1; · field_simp [hS_ne, hr_ne]
          congr 1; · rw [Nat.cast_sub hd1S]; push_cast; field_simp [hS_ne, hr_ne]
        refine hma _ _ _ _ _ ?_ ?_
        · split_ifs with hd1
          · simp only [List.map_cons, List.map_nil]
            have hdl : c.d1 * c.d1 * S ≤ (2 * c.d1 - 1) * w1S := by
              have h1 : c.d1 ≤ 2 * c.d1 - 1 := by omega
              calc c.d1 * c.d1 * S = c.d1 * (c.d1 * S) := by ring
                _ ≤ (2 * c.d1 - 1) * w1S := Nat.mul_le_mul h1 hd1S
            congr 1; rw [Nat.cast_sub hdl]; push_cast [show 1 ≤ 2 * c.d1 by omega]
            field_simp [hS_ne, hr_ne]
          · simp
        refine hma _ _ _ _ _ ?_ ?_
        · rw [List.map_map]
          refine List.map_congr_left fun j hj => ?_
          rw [List.mem_range] at hj
          have hle : j * S ≤ omS - S := (Nat.mul_le_mul_right S (le_of_lt hj)).trans hdaS
          simp only [Function.comp_apply]
          rw [hwa, Nat.cast_sub hle]; push_cast; field_simp [hS_ne, hr_ne]
        refine hma _ _ _ _ _ ?_ ?_
        · simp only [List.map_cons, List.map_nil]; congr 1
          rw [hwa, Nat.cast_sub hdaS]; push_cast; field_simp [hS_ne, hr_ne]
        refine hma _ _ _ _ _ ?_ ?_
        · rw [List.map_map]
          refine List.map_congr_left fun j hj => ?_
          rw [List.mem_range] at hj
          have hle : j * S ≤ omS := (Nat.mul_le_mul_right S (le_of_lt hj)).trans hdbS
          simp only [Function.comp_apply]
          rw [Nat.cast_sub hle]; push_cast; field_simp [hS_ne, hr_ne]
        · simp only [List.map_cons, List.map_nil]; congr 1
          rw [Nat.cast_sub hdbS]; push_cast; field_simp [hS_ne, hr_ne]
      have hdot_map : ∀ (l v : List ℕ) (D : ℚ),
          dotRat l (v.map fun (x : ℕ) => (x : ℚ) / D) = (dotList l v : ℚ) / D := by
        intro l v D
        induction l generalizing v with
        | nil => simp [dotRat, dotList]
        | cons a as ih =>
          cases v with
          | nil => simp [dotRat, dotList]
          | cons b bs =>
            dsimp only [List.map, dotRat, dotList]
            rw [ih bs]; push_cast; ring
      rw [hcast_list, hdot_map]
    dsimp only [G]; rw [hdot_eq, sub_nonpos]
    have hV_q := (Nat.cast_le (α := ℚ)).mpr hVnat; push_cast at hV_q
    have hden_pos : (0 : ℚ) < (c.nuDen : ℚ) * ((c.lamDen : ℚ) * (S : ℚ) * (cfg.rhoDen : ℚ)) *
        (c.slackDen : ℚ) * (cfg.vDen : ℚ) := by positivity
    refine le_of_mul_le_mul_right ?_ hden_pos
    have hl : ((c.nuPos : ℚ) / c.nuDen +
        (dotList c.lamNums (bRowScaled cfg.omMaxDen c.da c.db c.d1 c.hasRep V) : ℚ) /
          ((S : ℚ) * cfg.rhoDen) / c.lamDen +
        (c.slackNum : ℚ) / c.slackDen) *
        ((c.nuDen : ℚ) * ((c.lamDen : ℚ) * (S : ℚ) * (cfg.rhoDen : ℚ)) *
          (c.slackDen : ℚ) * (cfg.vDen : ℚ)) =
        (c.nuPos : ℚ) * ((c.lamDen : ℚ) * (S : ℚ) * (cfg.rhoDen : ℚ)) * (c.slackDen : ℚ) * (cfg.vDen : ℚ) +
        (dotList c.lamNums (bRowScaled cfg.omMaxDen c.da c.db c.d1 c.hasRep V) : ℚ) *
          (c.nuDen : ℚ) * (c.slackDen : ℚ) * (cfg.vDen : ℚ) +
        (c.slackNum : ℚ) * (c.nuDen : ℚ) *
          ((c.lamDen : ℚ) * (S : ℚ) * (cfg.rhoDen : ℚ)) * (cfg.vDen : ℚ) := by field_simp
    have hr : ((cfg.v0Num : ℚ) / cfg.vDen + (cfg.v1Num : ℚ) / cfg.vDen * ((V.1 : ℚ) / S)) *
        ((c.nuDen : ℚ) * ((c.lamDen : ℚ) * (S : ℚ) * (cfg.rhoDen : ℚ)) *
          (c.slackDen : ℚ) * (cfg.vDen : ℚ)) =
        ((cfg.v0Num : ℚ) * S + (cfg.v1Num : ℚ) * V.1) *
          (c.nuDen : ℚ) * (c.lamDen : ℚ) * (cfg.rhoDen : ℚ) * (c.slackDen : ℚ) := by field_simp
    rw [hl, hr]; exact hV_q
  -- Property 4: Convex combination of the ≤ 12 vertices!
  have hgoal : G P.ω P.wUni P.w1 P.wM P.wE ≤ 0 := by
    set wUni' : ℚ := P.ω - 1 - P.w1 - P.wE
    refine (hG_mono_wUni P.ω P.wUni wUni' P.w1 P.wM P.wE (by linarith [P.h_sum])).trans ?_
    have h_at_om : ∀ (omNum : ℕ),
        (omNum = max 1 (max (c.da + 1) c.db) * cfg.omMaxDen ∨ omNum = cfg.omMaxNum) →
        ∀ (a m e : ℚ),
          let om : ℚ := (omNum : ℚ) / cfg.omMaxDen
          let u : ℚ := om - 1 - a - e
          0 ≤ u → (c.d1 : ℚ) ≤ a →
          (if c.hasRep then ((c.da - c.d1 : ℕ) : ℚ) ≤ e ∧ 1 ≤ m ∧ 2 * m ≤ e else m = 0 ∧ e = 0) →
          G om u a m e ≤ 0 := by
      intro omNum homNum a m e om u hu ha hrep
      have hom_int : max 1 (max (c.da + 1) c.db) * cfg.omMaxDen ≤ omNum := by
        rcases homNum with rfl | rfl
        · exact le_refl _
        · exact hom_lo_nat
      have hS1 : S ≤ 2 * omNum := by
        have : 1 * cfg.omMaxDen ≤ omNum := le_trans (Nat.mul_le_mul_right _ (le_max_left _ _)) hom_int
        dsimp only [S]; omega
      have hdaS : c.da * S ≤ 2 * omNum - S := by
        have h1 : (c.da + 1) * cfg.omMaxDen ≤ omNum :=
          le_trans (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _))) hom_int
        have h2 : (c.da + 1) * S ≤ 2 * omNum := by dsimp only [S]; nlinarith only [h1]
        have h3 : c.da * S + S = (c.da + 1) * S := by ring
        omega
      have hmem_v : ∀ V, V ∈ (let omS := 2 * omNum; let waS := omS - S
          if !c.hasRep then
            if waS > c.d1 * S then [(omS, waS - c.d1 * S, c.d1 * S, 0, 0), (omS, 0, waS, 0, 0)]
            else [(omS, waS - c.d1 * S, c.d1 * S, 0, 0)]
          else
            let remS := waS - c.d1 * S; let dES := (c.da - c.d1) * S
            [(omS, remS - dES, c.d1 * S, S, dES), (omS, remS - dES, c.d1 * S, (c.da - c.d1) * cfg.omMaxDen, dES),
             (omS, 0, waS - dES, S, dES), (omS, 0, waS - dES, (c.da - c.d1) * cfg.omMaxDen, dES),
             (omS, 0, c.d1 * S, S, remS), (omS, 0, c.d1 * S, remS / 2, remS)]) →
          G ((V.1 : ℚ) / S) ((V.2.1 : ℚ) / S) ((V.2.2.1 : ℚ) / S)
            ((V.2.2.2.1 : ℚ) / S) ((V.2.2.2.2 : ℚ) / S) ≤ 0 := by
        intro V hV; refine hG_vert V ?_; unfold polytopeVerticesScaled; rw [List.mem_append]
        rcases homNum with rfl | rfl
        · exact Or.inl hV
        · exact Or.inr hV
      have hom_eq : ((2 * omNum : ℕ) : ℚ) / (S : ℚ) = om := by
        dsimp only [S, om]; push_cast; field_simp
      have hwa_eq : ((2 * omNum - S : ℕ) : ℚ) / (S : ℚ) = om - 1 := by
        rw [Nat.cast_sub hS1, sub_div, div_self (ne_of_gt hS_pos), hom_eq]
      have hzero_div : ((0 : ℕ) : ℚ) / (S : ℚ) = 0 := by simp
      cases hhr : c.hasRep with
      | false =>
        simp only [hhr, Bool.false_eq_true, ↓reduceIte] at hrep; rcases hrep with ⟨rfl, rfl⟩
        have hd1 := hnorep_deg hhr
        have hd1S : c.d1 * S ≤ 2 * omNum - S := by rw [hd1]; exact hdaS
        by_cases hgt : 2 * omNum - S > c.d1 * S
        · have hv1 := hmem_v (2 * omNum, 2 * omNum - S - c.d1 * S, c.d1 * S, 0, 0) (by simp [hhr, hgt])
          have hv2 := hmem_v (2 * omNum, 0, 2 * omNum - S, 0, 0) (by simp [hhr, hgt])
          have h1 : G om (om - 1 - c.d1) c.d1 0 0 ≤ 0 := by
            have e1 : ((2 * omNum - S - c.d1 * S : ℕ) : ℚ) / S = om - 1 - c.d1 := by
              rw [Nat.cast_sub hd1S, sub_div, hwa_eq]; push_cast; field_simp [ne_of_gt hS_pos]
            have e2 : ((c.d1 * S : ℕ) : ℚ) / S = c.d1 := by push_cast; field_simp [ne_of_gt hS_pos]
            dsimp only [] at hv1; rwa [hom_eq, e1, e2, hzero_div] at hv1
          have h2 : G om 0 (om - 1) 0 0 ≤ 0 := by
            dsimp only [] at hv2; rwa [hom_eq, hwa_eq, hzero_div] at hv2
          have hpos : (0 : ℚ) < om - 1 - c.d1 := by
            have hq := (Nat.cast_lt (α := ℚ)).mpr hgt
            have hd := div_lt_div_of_pos_right hq hS_pos
            rw [hwa_eq] at hd; push_cast at hd
            have : (c.d1 : ℚ) * S / S = c.d1 := by field_simp [ne_of_gt hS_pos]
            linarith
          set θ := (a - c.d1) / (om - 1 - c.d1)
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hpos)
          have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
          have heq := hG_convex θ om (om - 1 - c.d1) c.d1 0 0 om 0 (om - 1) 0 0
          rw [show (1 - θ) * om + θ * om = om by ring,
              show (1 - θ) * (om - 1 - c.d1) + θ * 0 = u by dsimp only [θ, u]; field_simp [ne_of_gt hpos]; ring,
              show (1 - θ) * c.d1 + θ * (om - 1) = a by dsimp only [θ]; field_simp [ne_of_gt hpos]; ring,
              show (1 - θ) * 0 + θ * 0 = (0 : ℚ) by ring] at heq
          rw [heq]; nlinarith only [hθ0, hθ1, h1, h2]
        · have hv1 := hmem_v (2 * omNum, 2 * omNum - S - c.d1 * S, c.d1 * S, 0, 0) (by simp [hhr, hgt])
          have hEq : 2 * omNum - S = c.d1 * S := by omega
          have hwa_eq_d1 : om - 1 = c.d1 := by
            rw [← hwa_eq, hEq]; push_cast; field_simp [ne_of_gt hS_pos]
          have e1 : ((2 * omNum - S - c.d1 * S : ℕ) : ℚ) / S = 0 := by rw [hEq, Nat.sub_self]; simp
          have e2 : ((c.d1 * S : ℕ) : ℚ) / S = c.d1 := by push_cast; field_simp [ne_of_gt hS_pos]
          rw [show a = c.d1 by linarith, show u = 0 by dsimp only [u]; linarith]
          dsimp only [] at hv1; rwa [hom_eq, e1, e2, hzero_div] at hv1
      | true =>
        simp only [hhr, ↓reduceIte] at hrep; rcases hrep with ⟨he_ge, hm_ge, hm_le⟩
        have hd1 := hrep_deg hhr
        set dE := c.da - c.d1
        have hdE2 : 2 ≤ dE := by omega
        have hdE_sum : c.d1 * S + dE * S = c.da * S := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
        have hrem_even : 2 ∣ (2 * omNum - S - c.d1 * S) := by
          have hle1 : c.d1 * S ≤ 2 * omNum - S := by omega
          dsimp only [S] at hS1 hle1 ⊢
          refine ⟨omNum - cfg.omMaxDen - c.d1 * cfg.omMaxDen, ?_⟩
          have : c.d1 * (2 * cfg.omMaxDen) = 2 * (c.d1 * cfg.omMaxDen) := by ring
          omega
        have e_u1 : ((2 * omNum - S - c.d1 * S - dE * S : ℕ) : ℚ) / S = om - 1 - c.d1 - dE := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), sub_div, sub_div, hwa_eq]
          push_cast; field_simp [ne_of_gt hS_pos]
        have e_d1 : ((c.d1 * S : ℕ) : ℚ) / S = c.d1 := by push_cast; field_simp [ne_of_gt hS_pos]
        have e_dE : ((dE * S : ℕ) : ℚ) / S = dE := by push_cast; field_simp [ne_of_gt hS_pos]
        have e_S1 : ((S : ℚ) / S) = 1 := div_self (ne_of_gt hS_pos)
        have e_dEh : ((dE * cfg.omMaxDen : ℕ) : ℚ) / S = (dE : ℚ) / 2 := by
          dsimp only [S]; push_cast; field_simp
        have e_a2 : ((2 * omNum - S - dE * S : ℕ) : ℚ) / S = om - 1 - dE := by
          rw [Nat.cast_sub (by omega), sub_div, hwa_eq]; push_cast; field_simp [ne_of_gt hS_pos]
        have e_rem : ((2 * omNum - S - c.d1 * S : ℕ) : ℚ) / S = om - 1 - c.d1 := by
          rw [Nat.cast_sub (by omega), sub_div, hwa_eq]; push_cast; field_simp [ne_of_gt hS_pos]
        have e_remh : (((2 * omNum - S - c.d1 * S) / 2 : ℕ) : ℚ) / S = (om - 1 - c.d1) / 2 := by
          have hq := congrArg (Nat.cast (R := ℚ)) (Nat.mul_div_cancel' hrem_even)
          push_cast at hq; rw [← e_rem]; field_simp [ne_of_gt hS_pos]; linarith
        have hV1_lo : G om (om - 1 - c.d1 - dE) c.d1 1 dE ≤ 0 := by
          have hv := hmem_v (2 * omNum, 2 * omNum - S - c.d1 * S - dE * S, c.d1 * S, S, dE * S) (by simp [hhr, dE])
          dsimp only [] at hv; rwa [hom_eq, e_u1, e_d1, e_S1, e_dE] at hv
        have hV1_hi : G om (om - 1 - c.d1 - dE) c.d1 ((dE : ℚ) / 2) dE ≤ 0 := by
          have hv := hmem_v (2 * omNum, 2 * omNum - S - c.d1 * S - dE * S, c.d1 * S, dE * cfg.omMaxDen, dE * S) (by simp [hhr, dE])
          dsimp only [] at hv; rwa [hom_eq, e_u1, e_d1, e_dEh, e_dE] at hv
        have hV2_lo : G om 0 (om - 1 - dE) 1 dE ≤ 0 := by
          have hv := hmem_v (2 * omNum, 0, 2 * omNum - S - dE * S, S, dE * S) (by simp [hhr, dE])
          dsimp only [] at hv; rwa [hom_eq, hzero_div, e_a2, e_S1, e_dE] at hv
        have hV2_hi : G om 0 (om - 1 - dE) ((dE : ℚ) / 2) dE ≤ 0 := by
          have hv := hmem_v (2 * omNum, 0, 2 * omNum - S - dE * S, dE * cfg.omMaxDen, dE * S) (by simp [hhr, dE])
          dsimp only [] at hv; rwa [hom_eq, hzero_div, e_a2, e_dEh, e_dE] at hv
        have hV3_lo : G om 0 c.d1 1 (om - 1 - c.d1) ≤ 0 := by
          have hv := hmem_v (2 * omNum, 0, c.d1 * S, S, 2 * omNum - S - c.d1 * S) (by simp [hhr, dE])
          dsimp only [] at hv; rwa [hom_eq, hzero_div, e_d1, e_S1, e_rem] at hv
        have hV3_hi : G om 0 c.d1 ((om - 1 - c.d1) / 2) (om - 1 - c.d1) ≤ 0 := by
          have hv := hmem_v (2 * omNum, 0, c.d1 * S, (2 * omNum - S - c.d1 * S) / 2, 2 * omNum - S - c.d1 * S) (by simp [hhr, dE])
          dsimp only [] at hv; rwa [hom_eq, hzero_div, e_d1, e_remh, e_rem] at hv
        have hbase_pair : G om u a 1 e ≤ 0 ∧ G om u a (e / 2) e ≤ 0 := by
          set slack_tot : ℚ := om - 1 - c.d1 - dE
          have hsl_nn : 0 ≤ slack_tot := by linarith
          by_cases h0 : slack_tot = 0
          · rw [show u = 0 by linarith, show a = c.d1 by linarith, show e = dE by linarith]
            exact ⟨by simpa [h0] using hV1_lo, by simpa [h0] using hV1_hi⟩
          · have hsl_pos : 0 < slack_tot := lt_of_le_of_ne hsl_nn (Ne.symm h0)
            set θ1 := u / slack_tot; set θ2 := (a - c.d1) / slack_tot; set θ3 := (e - dE) / slack_tot
            have hθ1 : 0 ≤ θ1 := div_nonneg hu (le_of_lt hsl_pos)
            have hθ2 : 0 ≤ θ2 := div_nonneg (by linarith) (le_of_lt hsl_pos)
            have hθ3 : 0 ≤ θ3 := div_nonneg (by linarith) (le_of_lt hsl_pos)
            have hθsum : θ1 + θ2 + θ3 = 1 := by
              have hne : slack_tot ≠ 0 := ne_of_gt hsl_pos
              dsimp only [θ1, θ2, θ3]; rw [← add_div, ← add_div, div_eq_one_iff_eq hne]
              dsimp only [u, slack_tot]; ring
            have hθ1_s : θ1 * slack_tot = u := by dsimp only [θ1]; field_simp [ne_of_gt hsl_pos]
            have hθ2_s : θ2 * slack_tot = a - c.d1 := by dsimp only [θ2]; field_simp [ne_of_gt hsl_pos]
            have hθ3_s : θ3 * slack_tot = e - dE := by dsimp only [θ3]; field_simp [ne_of_gt hsl_pos]
            have h3 : ∀ (m1 m2 m3 : ℚ),
                G om (om - 1 - c.d1 - dE) c.d1 m1 dE ≤ 0 →
                G om 0 (om - 1 - dE) m2 dE ≤ 0 →
                G om 0 c.d1 m3 (om - 1 - c.d1) ≤ 0 →
                G om u a (θ1 * m1 + θ2 * m2 + θ3 * m3) e ≤ 0 := by
              intro m1 m2 m3 hg1 hg2 hg3
              by_cases h12 : θ1 + θ2 = 0
              · have hθ10 : θ1 = 0 := by linarith
                have hθ20 : θ2 = 0 := by linarith
                have hθ31 : θ3 = 1 := by linarith
                have hu0 : u = 0 := by rw [← hθ1_s, hθ10, zero_mul]
                have ha0 : a = c.d1 := by linarith [show a - c.d1 = 0 by rw [← hθ2_s, hθ20, zero_mul]]
                have he0 : e = om - 1 - c.d1 := by dsimp only [u] at hu0; linarith
                rw [hu0, ha0, he0, hθ10, hθ20, hθ31]; simpa using hg3
              · have h12p : 0 < θ1 + θ2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
                set φ := θ2 / (θ1 + θ2)
                have hφ0 : 0 ≤ φ := div_nonneg hθ2 (le_of_lt h12p)
                have hφ1 : φ ≤ 1 := (div_le_one h12p).mpr (by linarith)
                have hφ1_eq : (θ1 + θ2) * (1 - φ) = θ1 := by dsimp only [φ]; field_simp [ne_of_gt h12p]; ring
                have hφ2_eq : (θ1 + θ2) * φ = θ2 := by dsimp only [φ]; field_simp [ne_of_gt h12p]
                have hmid_le : G om ((1 - φ) * (om - 1 - c.d1 - dE) + φ * 0)
                    ((1 - φ) * c.d1 + φ * (om - 1 - dE)) ((1 - φ) * m1 + φ * m2) dE ≤ 0 := by
                  have hc := hG_convex φ om (om - 1 - c.d1 - dE) c.d1 m1 dE om 0 (om - 1 - dE) m2 dE
                  rw [show (1 - φ) * om + φ * om = om by ring,
                      show (1 - φ) * (dE : ℚ) + φ * (dE : ℚ) = (dE : ℚ) by ring] at hc
                  rw [hc]; nlinarith only [hφ0, hφ1, hg1, hg2]
                have hc2 := hG_convex θ3 om ((1 - φ) * (om - 1 - c.d1 - dE) + φ * 0)
                    ((1 - φ) * c.d1 + φ * (om - 1 - dE)) ((1 - φ) * m1 + φ * m2) dE
                    om 0 c.d1 m3 (om - 1 - c.d1)
                have h13 : 1 - θ3 = θ1 + θ2 := by linarith
                rw [show (1 - θ3) * om + θ3 * om = om by ring,
                    show (1 - θ3) * ((1 - φ) * (om - 1 - c.d1 - dE) + φ * 0) + θ3 * 0 = u by
                      rw [h13]; linear_combination slack_tot * hφ1_eq + hθ1_s,
                    show (1 - θ3) * ((1 - φ) * c.d1 + φ * (om - 1 - dE)) + θ3 * c.d1 = a by
                      rw [h13, show om - 1 - dE = c.d1 + slack_tot by dsimp only [slack_tot]; ring]
                      linear_combination (c.d1 : ℚ) * hφ1_eq + ((c.d1 : ℚ) + slack_tot) * hφ2_eq +
                        (c.d1 : ℚ) * hθsum + hθ2_s,
                    show (1 - θ3) * ((1 - φ) * m1 + φ * m2) + θ3 * m3 = θ1 * m1 + θ2 * m2 + θ3 * m3 by
                      rw [h13]; linear_combination m1 * hφ1_eq + m2 * hφ2_eq,
                    show (1 - θ3) * (dE : ℚ) + θ3 * (om - 1 - c.d1) = e by
                      rw [show om - 1 - c.d1 = dE + slack_tot by dsimp only [slack_tot]; ring]
                      linear_combination hθ3_s] at hc2
                rw [hc2]; nlinarith only [hθ3, h13, h12p, hmid_le, hg3]
            refine ⟨by rw [show (1 : ℚ) = θ1 * 1 + θ2 * 1 + θ3 * 1 by linarith]; exact h3 1 1 1 hV1_lo hV2_lo hV3_lo, ?_⟩
            have hm2 : θ1 * ((dE : ℚ) / 2) + θ2 * ((dE : ℚ) / 2) + θ3 * ((om - 1 - c.d1) / 2) = e / 2 := by
              rw [show om - 1 - c.d1 = dE + slack_tot by dsimp only [slack_tot]; ring]
              linear_combination ((dE : ℚ) / 2) * hθsum + (1 / 2 : ℚ) * hθ3_s
            rw [← hm2]; exact h3 ((dE : ℚ) / 2) ((dE : ℚ) / 2) ((om - 1 - c.d1) / 2) hV1_hi hV2_hi hV3_hi
        rcases hbase_pair with ⟨hlo_m, hhi_m⟩
        by_cases he2 : e = 2
        · rw [show m = 1 by linarith]; exact hlo_m
        · have he_gt : 2 < e := lt_of_le_of_ne (by linarith [show (2 : ℚ) ≤ (dE : ℚ) by exact_mod_cast hdE2]) (Ne.symm he2)
          set ψ := (m - 1) / (e / 2 - 1)
          have hψ0 : 0 ≤ ψ := div_nonneg (by linarith) (by linarith)
          have hψ1 : ψ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hc := hG_convex ψ om u a 1 e om u a (e / 2) e
          have ceq : ∀ x : ℚ, (1 - ψ) * x + ψ * x = x := fun _ => by ring
          rw [ceq om, ceq u, ceq a, ceq e,
              show (1 - ψ) * 1 + ψ * (e / 2) = m by dsimp only [ψ]; field_simp [show e / 2 - 1 ≠ 0 by linarith]; ring] at hc
          rw [hc]; nlinarith only [hψ0, hψ1, hlo_m, hhi_m]
    -- Interpolate in `ω ∈ [omLo, omHi]`!
    have hlo_eq : omLo = ((max 1 (max (c.da + 1) c.db) * cfg.omMaxDen : ℕ) : ℚ) / cfg.omMaxDen := by
      dsimp only [omLo]; push_cast; field_simp
    by_cases hdeg : omLo = omHi
    · have hω_eq : P.ω = omLo := by linarith [P.h_om_lo, P.h_om_hi]
      have hG := h_at_om (max 1 (max (c.da + 1) c.db) * cfg.omMaxDen) (Or.inl rfl) P.w1 P.wM P.wE
        (by rw [← hlo_eq]; linarith [P.h_wUni, P.h_sum, hω_eq]) P.h_w1 P.h_rep
      rw [← hlo_eq] at hG
      rw [hω_eq, show wUni' = omLo - 1 - P.w1 - P.wE by dsimp only [wUni']; linarith]
      exact hG
    · have hlt : omLo < omHi := lt_of_le_of_ne hom_lo_le hdeg
      set τ := (P.ω - omLo) / (omHi - omLo)
      have hτ0 : 0 ≤ τ := div_nonneg (by linarith [P.h_om_lo]) (by linarith)
      have hτ1 : τ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [P.h_om_hi])
      have hω_comb : P.ω = (1 - τ) * omLo + τ * omHi := by
        dsimp only [τ]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
      set dE_q : ℚ := if c.hasRep then ((c.da - c.d1 : ℕ) : ℚ) else 0
      set S_cur := P.ω - 1 - c.d1 - dE_q
      set S_lo := omLo - 1 - c.d1 - dE_q
      set S_hi := omHi - 1 - c.d1 - dE_q
      have hSlo_nn : 0 ≤ S_lo := by
        have h1 : (c.da : ℚ) + 1 ≤ omLo := by
          dsimp only [omLo]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        dsimp only [S_lo, dE_q]
        by_cases hhr : c.hasRep = true
        · have h2 : (c.d1 : ℚ) + ((c.da - c.d1 : ℕ) : ℚ) = (c.da : ℚ) := by
            have := hrep_deg hhr; exact_mod_cast Nat.add_sub_of_le (by omega)
          simp only [hhr, ↓reduceIte]; linarith
        · have hhf : c.hasRep = false := Bool.eq_false_iff.mpr hhr
          rw [hnorep_deg hhf]; simp only [hhf, Bool.false_eq_true, ↓reduceIte]; linarith
      have hShi_pos : 0 < S_hi := by dsimp only [S_lo, S_hi] at hSlo_nn ⊢; linarith
      have hScur_eq : S_cur = (1 - τ) * S_lo + τ * S_hi := by
        dsimp only [S_cur, S_lo, S_hi]; rw [hω_comb]; ring
      by_cases hS0 : S_cur = 0
      · have hτ0_eq : τ = 0 := by nlinarith only [hS0, hScur_eq, hτ0, hτ1, hSlo_nn, hShi_pos]
        have hω_eq : P.ω = omLo := by rw [hω_comb, hτ0_eq]; ring
        have hG := h_at_om (max 1 (max (c.da + 1) c.db) * cfg.omMaxDen) (Or.inl rfl) P.w1 P.wM P.wE
          (by rw [← hlo_eq]; linarith [P.h_wUni, P.h_sum, hω_eq]) P.h_w1 P.h_rep
        rw [← hlo_eq] at hG
        rw [hω_eq, show wUni' = omLo - 1 - P.w1 - P.wE by dsimp only [wUni']; linarith]
        exact hG
      · have hScur_pos : 0 < S_cur :=
          lt_of_le_of_ne (by rw [hScur_eq]; nlinarith only [hτ0, hτ1, hSlo_nn, hShi_pos]) (Ne.symm hS0)
        set fU := wUni' / S_cur; set f1 := (P.w1 - c.d1) / S_cur; set fE := (P.wE - dE_q) / S_cur
        have hfU : 0 ≤ fU := div_nonneg (by linarith [P.h_wUni, P.h_sum]) (le_of_lt hScur_pos)
        have hf1 : 0 ≤ f1 := div_nonneg (by linarith [P.h_w1]) (le_of_lt hScur_pos)
        have hfE : 0 ≤ fE := div_nonneg (by
          have hr := P.h_rep
          by_cases hhr : c.hasRep = true
          · simp only [hhr, ↓reduceIte] at hr; dsimp only [dE_q]; simp only [hhr, ↓reduceIte]; linarith
          · have hhf : c.hasRep = false := Bool.eq_false_iff.mpr hhr
            simp only [hhf, Bool.false_eq_true, ↓reduceIte] at hr
            dsimp only [dE_q]; simp only [hhf, Bool.false_eq_true, ↓reduceIte]; linarith) (le_of_lt hScur_pos)
        have hfsum : fU + f1 + fE = 1 := by
          have hne : S_cur ≠ 0 := ne_of_gt hScur_pos
          dsimp only [fU, f1, fE]; rw [← add_div, ← add_div, div_eq_one_iff_eq hne]
          dsimp only [wUni', S_cur]; ring
        set aLo := (c.d1 : ℚ) + f1 * S_lo; set eLo := dE_q + fE * S_lo
        set aHi := (c.d1 : ℚ) + f1 * S_hi; set eHi := dE_q + fE * S_hi
        set mLo : ℚ := if c.hasRep then (if P.wE = 2 then 1 else 1 + ((P.wM - 1) / (P.wE / 2 - 1)) * (eLo / 2 - 1)) else 0
        set mHi : ℚ := if c.hasRep then (if P.wE = 2 then 1 else 1 + ((P.wM - 1) / (P.wE / 2 - 1)) * (eHi / 2 - 1)) else 0
        have hslice : ∀ omNum (hor : omNum = max 1 (max (c.da + 1) c.db) * cfg.omMaxDen ∨ omNum = cfg.omMaxNum)
            (S_s a_s e_s m_s : ℚ),
            (omNum : ℚ) / cfg.omMaxDen - 1 - c.d1 - dE_q = S_s → 0 ≤ S_s →
            a_s = (c.d1 : ℚ) + f1 * S_s → e_s = dE_q + fE * S_s →
            m_s = (if c.hasRep then (if P.wE = 2 then 1 else 1 + ((P.wM - 1) / (P.wE / 2 - 1)) * (e_s / 2 - 1)) else 0) →
            G ((omNum : ℚ) / cfg.omMaxDen) ((omNum : ℚ) / cfg.omMaxDen - 1 - a_s - e_s) a_s m_s e_s ≤ 0 := by
          intro omNum hor S_s a_s e_s m_s hSs hSs_nn ha_s he_s hm_s
          refine h_at_om omNum hor a_s m_s e_s ?_ ?_ ?_
          · have : (omNum : ℚ) / cfg.omMaxDen - 1 - a_s - e_s = fU * S_s := by
              rw [ha_s, he_s]; linear_combination hSs - S_s * hfsum
            rw [this]; exact mul_nonneg hfU hSs_nn
          · rw [ha_s]; linarith [mul_nonneg hf1 hSs_nn]
          · by_cases hhr : c.hasRep = true
            · have hr := P.h_rep; simp only [hhr, ↓reduceIte] at hr
              have hdE2 : (2 : ℚ) ≤ ((c.da - c.d1 : ℕ) : ℚ) := by
                have := hrep_deg hhr; exact_mod_cast (show 2 ≤ c.da - c.d1 by omega)
              simp only [hhr, ↓reduceIte, dE_q] at he_s hm_s ⊢
              have he_ge : ((c.da - c.d1 : ℕ) : ℚ) ≤ e_s := by rw [he_s]; linarith [mul_nonneg hfE hSs_nn]
              refine ⟨he_ge, ?_, ?_⟩ <;> (rw [hm_s]; split_ifs with h2)
              · exact le_refl 1
              · have hgt : 2 < P.wE := lt_of_le_of_ne (by linarith) (Ne.symm h2)
                have hψ0 : 0 ≤ (P.wM - 1) / (P.wE / 2 - 1) := div_nonneg (by linarith) (by linarith)
                nlinarith only [hψ0, he_ge, hdE2]
              · linarith
              · have hgt : 2 < P.wE := lt_of_le_of_ne (by linarith) (Ne.symm h2)
                have hψ1 : (P.wM - 1) / (P.wE / 2 - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                nlinarith only [hψ1, he_ge, hdE2]
            · have hhf : c.hasRep = false := Bool.eq_false_iff.mpr hhr
              have hr := P.h_rep; simp only [hhf, Bool.false_eq_true, ↓reduceIte] at hr
              have hfE0 : fE = 0 := by dsimp only [fE, dE_q]; simp [hhf, hr.2]
              simp [hhf, hm_s, he_s, dE_q, hfE0]
        have hlo_pt : G omLo (omLo - 1 - aLo - eLo) aLo mLo eLo ≤ 0 := by
          rw [hlo_eq]; exact hslice _ (Or.inl rfl) S_lo aLo eLo mLo (by rw [← hlo_eq]) hSlo_nn rfl rfl rfl
        have hhi_pt : G omHi (omHi - 1 - aHi - eHi) aHi mHi eHi ≤ 0 :=
          hslice _ (Or.inr rfl) S_hi aHi eHi mHi rfl (le_of_lt hShi_pos) rfl rfl rfl
        have hcomb := hG_convex τ omLo (omLo - 1 - aLo - eLo) aLo mLo eLo
            omHi (omHi - 1 - aHi - eHi) aHi mHi eHi
        have ca : (1 - τ) * aLo + τ * aHi = P.w1 := by
          have : (1 - τ) * aLo + τ * aHi = (c.d1 : ℚ) + f1 * S_cur := by dsimp only [aLo, aHi]; rw [hScur_eq]; ring
          rw [this]; dsimp only [f1]; field_simp [ne_of_gt hScur_pos]; ring
        have ce : (1 - τ) * eLo + τ * eHi = P.wE := by
          have : (1 - τ) * eLo + τ * eHi = dE_q + fE * S_cur := by dsimp only [eLo, eHi]; rw [hScur_eq]; ring
          rw [this]; dsimp only [fE]; field_simp [ne_of_gt hScur_pos]; ring
        have cu : (1 - τ) * (omLo - 1 - aLo - eLo) + τ * (omHi - 1 - aHi - eHi) = wUni' := by
          dsimp only [wUni']; linear_combination -hω_comb - ca - ce
        have cm : (1 - τ) * mLo + τ * mHi = P.wM := by
          by_cases hhr : c.hasRep = true
          · have hr := P.h_rep; simp only [hhr, ↓reduceIte] at hr
            simp only [mLo, mHi, hhr, ↓reduceIte]
            split_ifs with h2
            · rw [show P.wM = 1 by linarith]; ring
            · have hne : P.wE / 2 - 1 ≠ 0 := by intro heq; apply h2; linarith
              have : (1 - τ) * (1 + (P.wM - 1) / (P.wE / 2 - 1) * (eLo / 2 - 1)) +
                  τ * (1 + (P.wM - 1) / (P.wE / 2 - 1) * (eHi / 2 - 1)) =
                  1 + (P.wM - 1) / (P.wE / 2 - 1) * (((1 - τ) * eLo + τ * eHi) / 2 - 1) := by ring
              rw [this, ce]; field_simp [hne]; ring
          · have hhf : c.hasRep = false := Bool.eq_false_iff.mpr hhr
            have hr := P.h_rep; simp only [hhf, Bool.false_eq_true, ↓reduceIte] at hr; simp [mLo, mHi, hhf, hr.1]
        rw [← hω_comb, cu, ca, cm, ce] at hcomb; rw [hcomb]; nlinarith only [hτ0, hτ1, hlo_pt, hhi_pt]
  dsimp only [G] at hgoal; exact sub_nonpos.mp hgoal

/-- **Universal Soundness Theorem for `checkPolytopeCert`.** -/
theorem checkPolytopeCert_sound (cfg : RateCfg) (c : PolytopeCert)
    (hcfg_om : 0 < cfg.omMaxDen) (hcfg_rho : 0 < cfg.rhoDen)
    (hcfg_v : 0 < cfg.vDen) (hcfg_a : 0 < cfg.alphaDen) (hcfg_r : 0 < cfg.ratioDen)
    (hrep_deg : c.hasRep = true → c.d1 + 2 ≤ c.da)
    (hnorep_deg : c.hasRep = false → c.d1 = c.da)
    (hcert : checkPolytopeCert cfg c = true)
    {n : ℕ} (hn : 1 ≤ n)
    (nd : NodeData n c.da c.db c.d1 c.hasRep)
    (d : Fin n → ℚ) (V_var : ℚ)
    (P : PolytopePoint c.da c.db c.d1 c.hasRep
      (max 1 (max (c.da + 1) c.db) : ℚ) ((cfg.omMaxNum : ℚ) / (cfg.omMaxDen : ℚ)))
    (hbounds : SatisfiesBounds (1 / (cfg.rhoDen : ℚ)) nd d P)
    (hvar : ∑ i : Fin n, (d i - (cfg.alphaNum : ℚ) / (cfg.alphaDen : ℚ)) ^ 2 ≤ (n : ℚ) * V_var)
    (hV_small : ((cfg.ratioNum : ℚ) / (cfg.ratioDen : ℚ)) ^ 2 * V_var < 1) :
    (∑ i : Fin n, (nd.k i : ℚ)) / (n : ℚ) <
      (cfg.v0Num : ℚ) / (cfg.vDen : ℚ) + ((cfg.v1Num : ℚ) / (cfg.vDen : ℚ)) * P.ω := by
  unfold checkPolytopeCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hlam_pos⟩, hnu_pos⟩, hsl_pos⟩, hslD_pos⟩, hmcs_eq⟩,
    hratio⟩, htail⟩, hpk⟩, hstates⟩, hom_lo_nat⟩, hverts⟩
  set α : ℚ := (cfg.alphaNum : ℚ) / (cfg.alphaDen : ℚ)
  set caps := rowCaps c.da c.db c.d1 c.hasRep
  set kCut := max c.da c.db + 3
  set laDen := c.lamDen * cfg.alphaDen
  have hnode : ∀ i : Fin n,
      (nd.k i : ℚ) ≤ (c.nuPos : ℚ) / c.nuDen +
        (dotList c.lamNums (aRowScaled cfg.alphaNum cfg.alphaDen c.da c.db c.d1 c.hasRep
          (nd.k i) (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)) : ℚ) / (laDen : ℚ) := by
    intro i
    have hnat_ineq : nd.k i * c.nuDen * laDen ≤ c.nuPos * laDen +
        c.nuDen * dotList c.lamNums (aRowScaled cfg.alphaNum cfg.alphaDen c.da c.db c.d1 c.hasRep
          (nd.k i) (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)) := by
      by_cases hk : nd.k i ≤ kCut
      · have hk_st := (allBelow_eq_true.mp hstates) (nd.k i) (by omega)
        set k := nd.k i; set u := nd.u i; set m := nd.m i; set ev := nd.ev i; set sv := nd.sv i
        set req := reqMult k
        have hreq_pos : 1 ≤ k → 1 ≤ req := by intro hk1; dsimp only [req, reqMult]; split_ifs <;> omega
        have hreq_zero : req = 0 → k = 0 := by intro hr0; dsimp only [req, reqMult] at hr0; split_ifs at hr0; omega
        have hreq : req ≤ u + ev + sv := nd.h_req i
        have hrep := nd.h_rep; have hd1z := nd.h_d1_zero
        by_cases hu_big : req ≤ u
        · have hu_st := (allBelow_eq_true.mp hk_st) req (by omega)
          have hm_st := (allBelow_eq_true.mp hu_st) 0 (by omega)
          have hchk : k * c.nuDen * laDen ≤ c.nuPos * laDen + c.nuDen *
              dotList c.lamNums (aRowScaled cfg.alphaNum cfg.alphaDen c.da c.db c.d1 c.hasRep k req 0 0 0) := by
            by_cases hskip : 1 ≤ k ∧ req = 0 ∧ (0 : ℕ) = 0 ∧ c.d1 = 0
            · exfalso; have := hreq_pos hskip.1; omega
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hskip),
                ite_eq_left_iff.mpr (fun h => absurd rfl h), Nat.sub_self, decide_eq_true_eq] at hm_st
              exact hm_st
          have hmono := dotList_aRowScaled_mono c.lamNums cfg.alphaNum cfg.alphaDen
            c.da c.db c.d1 c.hasRep k req 0 0 0 u m ev sv hu_big (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (fun h => Or.inr (hreq_zero h.1))
          nlinarith only [hchk, hmono]
        · by_cases hm0 : m = 0
          · have hev0 : ev = 0 := by
              cases hhr : c.hasRep with
              | false => simp only [hhr, Bool.false_eq_true, ↓reduceIte] at hrep; exact (hrep i).2
              | true =>
                simp only [hhr, ↓reduceIte] at hrep
                have hdem : ev ≤ (c.da - c.d1) * m := (hrep i).2
                rw [hm0, mul_zero] at hdem; omega
            have hu_st := (allBelow_eq_true.mp hk_st) u (by omega)
            have hm_st := (allBelow_eq_true.mp hu_st) 0 (by omega)
            have hchk : k * c.nuDen * laDen ≤ c.nuPos * laDen + c.nuDen *
                dotList c.lamNums (aRowScaled cfg.alphaNum cfg.alphaDen c.da c.db c.d1 c.hasRep k u 0 0 (req - u)) := by
              by_cases hskip : 1 ≤ k ∧ u = 0 ∧ (0 : ℕ) = 0 ∧ c.d1 = 0
              · exfalso; have hsv0 : sv = 0 := hd1z hskip.2.2.2 i; have := hreq_pos hskip.1; omega
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hskip),
                  ite_eq_left_iff.mpr (fun h => absurd rfl h), decide_eq_true_eq] at hm_st
                exact hm_st
            have hmono := dotList_aRowScaled_mono c.lamNums cfg.alphaNum cfg.alphaDen
              c.da c.db c.d1 c.hasRep k u 0 0 (req - u) u m ev sv (le_refl u) (by omega)
              (by omega) (by omega) (fun h => Or.inl ⟨h.1, hm0⟩)
            nlinarith only [hchk, hmono]
          · have hhr : c.hasRep = true := by
              by_contra hnf
              have hf : c.hasRep = false := Bool.eq_false_iff.mpr hnf
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep; exact hm0 (hrep i).1
            simp only [hhr, ↓reduceIte] at hrep
            have h2m : 2 * m ≤ ev := (hrep i).1
            have hdem : ev ≤ (c.da - c.d1) * m := (hrep i).2
            have hdE2 : 2 ≤ c.da - c.d1 := by have := hrep_deg hhr; omega
            have hrMax : max 2 (c.da - c.d1) = c.da - c.d1 := by omega
            have hu_st := (allBelow_eq_true.mp hk_st) u (by omega)
            by_cases hm_big : req - u ≤ 2 * m
            · set m' := (req - u + 1) / 2
              have hm_st := (allBelow_eq_true.mp hu_st) m' (by simp [hhr]; omega)
              have hnot_skip : ¬(1 ≤ k ∧ u = 0 ∧ m' = 0 ∧ c.d1 = 0) := by omega
              have hnot0 : m' ≠ 0 := by omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_skip),
                ite_eq_right_iff.mpr (fun h => absurd h hnot0)] at hm_st
              have he_st := (allBelow_eq_true.mp hm_st) 0 (by omega)
              simp only [Nat.add_zero, decide_eq_true_eq, show req - u - 2 * m' = 0 by omega] at he_st
              have hmono := dotList_aRowScaled_mono c.lamNums cfg.alphaNum cfg.alphaDen
                c.da c.db c.d1 c.hasRep k u m' (2 * m') 0 u m ev sv
                (le_refl u) (by omega) (by omega) (Nat.zero_le _) (fun h => by omega)
              nlinarith only [he_st, hmono]
            · have hm_st := (allBelow_eq_true.mp hu_st) m (by simp [hhr]; omega)
              have hnot_skip : ¬(1 ≤ k ∧ u = 0 ∧ m = 0 ∧ c.d1 = 0) := by omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_skip),
                ite_eq_right_iff.mpr (fun h => absurd h hm0)] at hm_st
              set ev' := min ev (req - u)
              have hev'_hi : ev' ≤ min (max (req - u) (2 * m)) (max 2 (c.da - c.d1) * m) := by
                rw [hrMax]; omega
              have he_st := (allBelow_eq_true.mp hm_st) (ev' - 2 * m) (by omega)
              simp only [decide_eq_true_eq, show 2 * m + (ev' - 2 * m) = ev' by omega] at he_st
              have hmono := dotList_aRowScaled_mono c.lamNums cfg.alphaNum cfg.alphaDen
                c.da c.db c.d1 c.hasRep k u m ev' (req - u - ev') u m ev sv
                (le_refl u) (le_refl m) (Nat.min_le_left _ _) (by omega) (fun h => by omega)
              nlinarith only [he_st, hmono]
      · set Δ := nd.k i - kCut
        have htl := dotList_tail_le c.lamNums cfg.alphaNum cfg.alphaDen c.da c.db c.d1 c.hasRep
          hlen Δ (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)
        rw [show nd.k i = kCut + Δ by omega]
        have h1 : Δ * c.nuDen * laDen ≤
            c.nuDen * (Δ * cfg.alphaDen *
              (c.lamNums.getD 0 0 * (c.da + c.db) +
               c.lamNums.getD (idxOrdA c.da c.d1 c.hasRep) 0 +
               c.lamNums.getD (idxOrdB c.da c.db c.d1 c.hasRep) 0)) := by
          rw [show Δ * c.nuDen * laDen = c.nuDen * (Δ * cfg.alphaDen * c.lamDen) by dsimp only [laDen]; ring]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htail)
        rw [show (kCut + Δ) * c.nuDen * laDen = kCut * c.nuDen * laDen + Δ * c.nuDen * laDen by ring]
        nlinarith
    have hq := (Nat.cast_le (α := ℚ)).mpr hnat_ineq; push_cast at hq
    have hdiv := div_le_div_of_nonneg_right hq (by positivity : (0 : ℚ) ≤ (c.nuDen : ℚ) * (laDen : ℚ))
    have h1 : ((nd.k i : ℚ) * c.nuDen * laDen) / (c.nuDen * laDen) = (nd.k i : ℚ) := by
      field_simp [ne_of_gt (by positivity : (0 : ℚ) < c.nuDen), ne_of_gt (by positivity : (0 : ℚ) < (laDen : ℚ))]
    have h2 : ((c.nuPos : ℚ) * laDen + c.nuDen *
        (dotList c.lamNums (aRowScaled cfg.alphaNum cfg.alphaDen c.da c.db c.d1 c.hasRep
          (nd.k i) (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)) : ℚ)) / (c.nuDen * laDen) =
        (c.nuPos : ℚ) / c.nuDen +
        (dotList c.lamNums (aRowScaled cfg.alphaNum cfg.alphaDen c.da c.db c.d1 c.hasRep
          (nd.k i) (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)) : ℚ) / (laDen : ℚ) := by
      field_simp [ne_of_gt (by positivity : (0 : ℚ) < c.nuDen), ne_of_gt (by positivity : (0 : ℚ) < (laDen : ℚ))]
    rw [h1, h2] at hdiv; exact hdiv
  let W : Fin n → ℚ := fun i =>
    ∑ r ∈ Finset.range caps.length,
      if caps.getD r 0 = 0 then 0
      else ((c.lamNums.getD r 0 : ℚ) / c.lamDen) *
        ((rawRowNat c.da c.db c.d1 c.hasRep (nd.k i) (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)).getD r 0 : ℚ)
  let U : Fin n → ℚ := fun i =>
    ∑ r ∈ Finset.range caps.length,
      if caps.getD r 0 = 0 then
        ((c.lamNums.getD r 0 : ℚ) / c.lamDen) *
          ((rawRowNat c.da c.db c.d1 c.hasRep (nd.k i) (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)).getD r 0 : ℚ)
      else 0
  have hdot_sum_q : ∀ (l v : List ℕ), l.length = v.length →
      (dotList l v : ℚ) = ∑ r ∈ Finset.range l.length, (l.getD r 0 : ℚ) * (v.getD r 0 : ℚ) := by
    intro l v hlv
    induction l generalizing v with
    | nil => simp [dotList]
    | cons x xs ih =>
      cases v with
      | nil => simp at hlv
      | cons y ys =>
        simp only [dotList, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
          List.getD_cons_succ, Nat.cast_add, Nat.cast_mul, ih ys (by simpa using hlv), add_comm]
  have hsplit_dot : ∀ i : Fin n,
      (dotList c.lamNums (aRowScaled cfg.alphaNum cfg.alphaDen c.da c.db c.d1 c.hasRep
        (nd.k i) (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)) : ℚ) / (laDen : ℚ) = U i + α * W i := by
    intro i
    rw [hdot_sum_q _ _ (by rw [hlen, aRowScaled_length]), hlen, Finset.sum_div]
    dsimp only [U, W]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [aRowScaled_eq_scale_raw]
    split_ifs with hc0
    · simp only [Nat.cast_mul, laDen]
      field_simp [ne_of_gt (by positivity : (0 : ℚ) < c.lamDen), ne_of_gt (by positivity : (0 : ℚ) < cfg.alphaDen)]; ring
    · simp only [Nat.cast_mul, zero_add, laDen, α]
      field_simp [ne_of_gt (by positivity : (0 : ℚ) < c.lamDen), ne_of_gt (by positivity : (0 : ℚ) < cfg.alphaDen)]
  set M_cs : ℚ := (c.mcsNum : ℚ) / (c.lamDen : ℚ)
  have hW_bounds : ∀ i : Fin n, 0 ≤ W i ∧ W i ≤ M_cs := by
    intro i
    refine ⟨Finset.sum_nonneg fun r _ => by split_ifs <;> positivity, ?_⟩
    have hmcs_sum : M_cs = ∑ r ∈ Finset.range caps.length,
        ((c.lamNums.getD r 0 : ℚ) / c.lamDen) * (caps.getD r 0 : ℚ) := by
      dsimp only [M_cs]; rw [hmcs_eq, hdot_sum_q _ _ hlen, hlen, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hmcs_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with hc0
    · positivity
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (rawRowNat_le_cap c.da c.db c.d1 c.hasRep _ _ _ _ _ r hc0)) (by positivity)
  have hsum_UW : ∑ i : Fin n, (U i + d i * W i) ≤
      (n : ℚ) * (dotRat c.lamNums (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep
        P.ω P.wUni P.w1 P.wM P.wE) / (c.lamDen : ℚ)) := by
    have hdot_rat_sum : ∀ (l : List ℕ) (v : List ℚ), l.length = v.length →
        dotRat l v = ∑ r ∈ Finset.range l.length, (l.getD r 0 : ℚ) * v.getD r 0 := by
      intro l v hlv
      induction l generalizing v with
      | nil => simp [dotRat]
      | cons x xs ih =>
        cases v with
        | nil => simp at hlv
        | cons y ys =>
          simp only [dotRat, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
            List.getD_cons_succ, ih ys (by simpa using hlv), add_comm]
    have hblen : (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep
        P.ω P.wUni P.w1 P.wM P.wE).length = caps.length :=
      bRowRat_length _ _ _ _ _ _ _ _ _ _
    rw [hdot_rat_sum _ _ (by rw [hlen, hblen]), hlen, Finset.sum_div, Finset.mul_sum]
    dsimp only [U, W]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r hr => ?_
    have hbr := hbounds r (Finset.mem_range.mp hr)
    split_ifs with hc0
    · simp only [mul_zero, add_zero]; rw [← Finset.mul_sum]
      rw [ite_eq_left_iff.mpr (fun h => absurd hc0 h)] at hbr
      rw [show (n : ℚ) * ((c.lamNums.getD r 0 : ℚ) *
          (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep P.ω P.wUni P.w1 P.wM P.wE).getD r 0 / c.lamDen) =
          ((c.lamNums.getD r 0 : ℚ) / c.lamDen) *
            ((n : ℚ) * (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep P.ω P.wUni P.w1 P.wM P.wE).getD r 0) by ring]
      exact mul_le_mul_of_nonneg_left hbr (by positivity)
    · simp only [zero_add]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hc0)] at hbr
      have hl : ∑ i : Fin n, d i * (((c.lamNums.getD r 0 : ℚ) / c.lamDen) *
          ((rawRowNat c.da c.db c.d1 c.hasRep (nd.k i) (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)).getD r 0 : ℚ)) =
          ((c.lamNums.getD r 0 : ℚ) / c.lamDen) *
            ∑ i : Fin n, d i * ((rawRowNat c.da c.db c.d1 c.hasRep
              (nd.k i) (nd.u i) (nd.m i) (nd.ev i) (nd.sv i)).getD r 0 : ℚ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hl, show (n : ℚ) * ((c.lamNums.getD r 0 : ℚ) *
          (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep P.ω P.wUni P.w1 P.wM P.wE).getD r 0 / c.lamDen) =
          ((c.lamNums.getD r 0 : ℚ) / c.lamDen) *
            ((n : ℚ) * (bRowRat (1 / (cfg.rhoDen : ℚ)) c.da c.db c.d1 c.hasRep P.ω P.wUni P.w1 P.wM P.wE).getD r 0) by ring]
      exact mul_le_mul_of_nonneg_left hbr (by positivity)
  have hpoly := polytope_affine_le_of_vertices cfg c hcfg_om hcfg_rho hcfg_v hlam_pos hnu_pos hslD_pos
    hrep_deg hnorep_deg hverts hom_lo_nat P
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  set slack : ℚ := (c.slackNum : ℚ) / (c.slackDen : ℚ)
  have hslack_pos : 0 < slack := by positivity
  have hsum_k : ∑ i : Fin n, (nd.k i : ℚ) ≤
      (n : ℚ) * ((cfg.v0Num : ℚ) / cfg.vDen + ((cfg.v1Num : ℚ) / cfg.vDen) * P.ω - slack) +
      ∑ i : Fin n, (α - d i) * W i := by
    have h1 : ∑ i : Fin n, (nd.k i : ℚ) ≤
        (n : ℚ) * ((c.nuPos : ℚ) / c.nuDen) + ∑ i : Fin n, (U i + α * W i) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => by
        have hi := hnode i; rw [hsplit_dot i] at hi; exact hi
      simpa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
    have h2 : ∑ i : Fin n, (U i + α * W i) =
        ∑ i : Fin n, (U i + d i * W i) + ∑ i : Fin n, (α - d i) * W i := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h1; nlinarith only [h1, hsum_UW, hpoly, hn_pos]
  by_contra hge; push Not at hge
  have hcs_lb : (n : ℚ) * slack ≤ ∑ i : Fin n, (α - d i) * W i := by
    have hge' := (le_div_iff₀ hn_pos).mp hge; linarith
  have hcs : (∑ i : Fin n, (α - d i) * W i) ^ 2 ≤
      (∑ i : Fin n, (d i - α) ^ 2) * (∑ i : Fin n, (W i) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun i => α - d i) W
    rwa [show ∑ i : Fin n, (α - d i) ^ 2 = ∑ i : Fin n, (d i - α) ^ 2 from
      Finset.sum_congr rfl fun i _ => by ring] at hsq
  have hW2 : ∑ i : Fin n, (W i) ^ 2 ≤ (n : ℚ) * M_cs ^ 2 := by
    have : ∑ i : Fin n, (W i) ^ 2 ≤ ∑ _i : Fin n, M_cs ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        have hb := hW_bounds i
        rw [sq, sq]; exact mul_le_mul hb.2 hb.2 hb.1 (le_trans hb.1 hb.2)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have hvar_nn : 0 ≤ ∑ i : Fin n, (d i - α) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hW2_nn : 0 ≤ ∑ i : Fin n, (W i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hratio_q : M_cs ≤ ((cfg.ratioNum : ℚ) / cfg.ratioDen) * slack := by
    have hq := (Nat.cast_le (α := ℚ)).mpr hratio; push_cast at hq
    dsimp only [M_cs, slack]
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℚ) < (c.lamDen : ℚ) * c.slackDen * cfg.ratioDen)
    rw [show (c.mcsNum : ℚ) / c.lamDen * ((c.lamDen : ℚ) * c.slackDen * cfg.ratioDen) =
          (c.mcsNum : ℚ) * c.slackDen * cfg.ratioDen by field_simp,
        show (cfg.ratioNum : ℚ) / cfg.ratioDen * ((c.slackNum : ℚ) / c.slackDen) *
          ((c.lamDen : ℚ) * c.slackDen * cfg.ratioDen) =
          (cfg.ratioNum : ℚ) * c.lamDen * c.slackNum by field_simp]
    exact hq
  have hns_nn : 0 ≤ (n : ℚ) * slack := mul_nonneg (le_of_lt hn_pos) (le_of_lt hslack_pos)
  have hns_sq : ((n : ℚ) * slack) ^ 2 ≤ ((n : ℚ) * V_var) * ((n : ℚ) * M_cs ^ 2) :=
    calc ((n : ℚ) * slack) ^ 2
        ≤ (∑ i : Fin n, (α - d i) * W i) ^ 2 := by nlinarith only [hcs_lb, hns_nn]
      _ ≤ (∑ i : Fin n, (d i - α) ^ 2) * (∑ i : Fin n, (W i) ^ 2) := hcs
      _ ≤ ((n : ℚ) * V_var) * ((n : ℚ) * M_cs ^ 2) := mul_le_mul hvar hW2 hW2_nn (by linarith)
  have hM2 : M_cs ^ 2 ≤ ((cfg.ratioNum : ℚ) / cfg.ratioDen) ^ 2 * slack ^ 2 := by
    have hM_nn : 0 ≤ M_cs := by positivity
    nlinarith only [hratio_q, hM_nn]
  have hV_nn : 0 ≤ V_var := by nlinarith only [hvar_nn, hvar, hn_pos]
  have hcontra : ((n : ℚ) * slack) ^ 2 ≤
      ((n : ℚ) * slack) ^ 2 * (((cfg.ratioNum : ℚ) / cfg.ratioDen) ^ 2 * V_var) :=
    calc ((n : ℚ) * slack) ^ 2
        ≤ ((n : ℚ) * V_var) * ((n : ℚ) * M_cs ^ 2) := hns_sq
      _ ≤ ((n : ℚ) * V_var) * ((n : ℚ) * (((cfg.ratioNum : ℚ) / cfg.ratioDen) ^ 2 * slack ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM2 (le_of_lt hn_pos))
            (mul_nonneg (le_of_lt hn_pos) hV_nn)
      _ = ((n : ℚ) * slack) ^ 2 * (((cfg.ratioNum : ℚ) / cfg.ratioDen) ^ 2 * V_var) := by ring
  have hpos_ns : 0 < ((n : ℚ) * slack) ^ 2 := by positivity
  nlinarith only [hcontra, hpos_ns, hV_small]

theorem rate_polytope_closure_of_certs (cfg : RateCfg) (daMax dbMax : ℕ)
    (certs : List PolytopeCert)
    (hcfg_om : 0 < cfg.omMaxDen) (hcfg_rho : 0 < cfg.rhoDen)
    (hcfg_v : 0 < cfg.vDen) (hcfg_a : 0 < cfg.alphaDen) (hcfg_r : 0 < cfg.ratioDen)
    (hcov : (allSignatures daMax dbMax).all (fun sig =>
      certs.any fun c => decide ((c.da, c.db, c.d1, c.hasRep) = sig)) = true)
    (hvalid : certs.all (checkPolytopeCert cfg) = true)
    {da db d1 : ℕ} {hasRep : Bool}
    (hda : da ≤ daMax) (hdb : db ≤ dbMax)
    (hrep : if hasRep then d1 + 2 ≤ da else d1 = da)
    {n : ℕ} (hn : 1 ≤ n)
    (nd : NodeData n da db d1 hasRep)
    (d : Fin n → ℚ) (V_var : ℚ)
    (P : PolytopePoint da db d1 hasRep
      (max 1 (max (da + 1) db) : ℚ) ((cfg.omMaxNum : ℚ) / (cfg.omMaxDen : ℚ)))
    (hbounds : SatisfiesBounds (1 / (cfg.rhoDen : ℚ)) nd d P)
    (hvar : ∑ i : Fin n, (d i - (cfg.alphaNum : ℚ) / (cfg.alphaDen : ℚ)) ^ 2 ≤ (n : ℚ) * V_var)
    (hV_small : ((cfg.ratioNum : ℚ) / (cfg.ratioDen : ℚ)) ^ 2 * V_var < 1) :
    (∑ i : Fin n, (nd.k i : ℚ)) / (n : ℚ) <
      (cfg.v0Num : ℚ) / (cfg.vDen : ℚ) + ((cfg.v1Num : ℚ) / (cfg.vDen : ℚ)) * P.ω := by
  have hmem := sig_mem_allSignatures hda hdb hrep
  have hany := (List.all_eq_true.mp hcov) _ hmem
  obtain ⟨c, hc_mem, hc_eq⟩ := List.any_eq_true.mp hany
  rw [decide_eq_true_eq] at hc_eq
  have hcert := (List.all_eq_true.mp hvalid) c hc_mem
  rcases c with ⟨cda, cdb, cd1, chr, lamD, lamN, nuP, nuD, slN, slD, mcsN⟩
  simp only [Prod.mk.injEq] at hc_eq
  rcases hc_eq with ⟨rfl, rfl, rfl, rfl⟩
  exact checkPolytopeCert_sound cfg ⟨cda, cdb, cd1, chr, lamD, lamN, nuP, nuD, slN, slD, mcsN⟩
    hcfg_om hcfg_rho hcfg_v hcfg_a hcfg_r
    (fun h => by dsimp only at h; simp only [h, ↓reduceIte] at hrep; exact hrep)
    (fun h => by dsimp only at h; simp only [h, Bool.false_eq_true, ↓reduceIte] at hrep; exact hrep)
    hcert hn nd d V_var P hbounds hvar hV_small

/-! ### Part 4: Kernel-Verified Production Certificates (Rate `1/8` & Rate `1/16`, `n = 2^30`) -/

def rateEightCfg : RateCfg :=
  ⟨8, 7071, 20000, 5953, 3601, 10000, 28, 5, 90, 1⟩

def rateSixteenCfg : RateCfg :=
  ⟨16, 24999, 100000, 6925, 2560, 10000, 33, 5, 95, 1⟩

def rateEightCerts_0 : List PolytopeCert := [
  ⟨0,0,0,false,20,[0,10,0,0,30,0],0,100,95,100,0⟩,
  ⟨0,1,0,false,20,[27,14,0,0,0,0,0],0,100,95,100,0⟩,
  ⟨0,2,0,false,20,[21,0,0,0,0,0,0,0],0,100,105,100,0⟩,
  ⟨0,3,0,false,20,[9,17,0,0,0,0,0,0,0],0,100,112,100,0⟩,
  ⟨0,4,0,false,20,[6,17,0,0,0,0,0,0,0,0],0,100,126,100,0⟩,
  ⟨0,5,0,false,20,[5,18,0,0,0,0,0,0,0,0,0],0,100,132,100,0⟩,
  ⟨1,0,1,false,20,[20,0,0,0,0,0,0,0],0,100,106,100,0⟩,
  ⟨1,1,1,false,20,[19,20,0,0,20,0,0,0,0],5,100,101,100,0⟩,
  ⟨1,2,1,false,20,[19,2,0,0,2,0,0,0,0,0],5,100,99,100,0⟩,
  ⟨1,3,1,false,20,[11,7,18,0,0,0,0,0,0,0,0],14,100,82,100,18⟩,
  ⟨1,4,1,false,20,[9,0,1,0,0,0,0,0,0,0,0,0],55,100,79,100,1⟩,
  ⟨1,5,1,false,20,[7,0,1,0,1,0,0,0,0,0,0,0,0],65,100,82,100,1⟩,
  ⟨2,0,2,false,20,[10,0,0,0,0,0,0,0,0],0,100,130,100,0⟩,
  ⟨2,0,0,true,20,[10,0,0,0,0,0,0,0,0,0,0,0],0,100,130,100,0⟩,
  ⟨2,1,2,false,20,[8,12,0,0,12,0,0,0,0,0],100,100,18,100,0⟩,
  ⟨2,1,0,true,20,[11,31,0,0,43,0,0,0,0,0,0,0,0],0,100,42,100,86⟩,
  ⟨2,2,2,false,20,[7,12,0,0,11,0,0,0,0,0,0],110,100,12,100,0⟩,
  ⟨2,2,0,true,20,[9,32,0,0,45,0,0,0,0,0,0,0,0,0],0,100,39,100,90⟩,
  ⟨2,3,2,false,20,[6,11,0,0,11,0,0,0,0,0,0,0],115,100,7,100,0⟩,
  ⟨2,3,0,true,20,[7,34,0,0,48,0,0,0,0,0,0,0,0,0,0],0,100,40,100,96⟩,
  ⟨2,4,2,false,20,[5,11,0,0,11,0,0,0,0,0,0,0,0],120,100,6,100,0⟩,
  ⟨2,4,0,true,20,[6,35,0,0,50,0,0,0,0,0,0,0,0,0,0,0],0,100,36,100,100⟩
]

def rateEightCerts_1 : List PolytopeCert := [
  ⟨2,5,2,false,20,[2,17,0,0,6,0,0,0,0,0,0,0,0,29],160,100,23,100,0⟩,
  ⟨2,5,0,true,20,[4,37,0,0,51,0,0,1,0,0,0,0,0,0,0,0,2],0,100,53,100,102⟩,
  ⟨3,0,3,false,20,[7,0,0,0,0,0,0,0,0,0],0,100,151,100,0⟩,
  ⟨3,0,0,true,20,[7,0,0,0,0,0,0,0,0,0,0,0,0],0,100,151,100,0⟩,
  ⟨3,0,1,true,20,[7,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,151,100,0⟩,
  ⟨3,1,3,false,50,[13,0,0,0,0,0,95,0,0,0,0],107,100,8,100,190⟩,
  ⟨3,1,0,true,20,[8,33,0,0,47,0,0,0,0,0,0,0,0,0],0,100,34,100,141⟩,
  ⟨3,1,1,true,20,[7,23,0,0,32,0,8,0,21,0,0,0,0,0,0],52,100,51,100,72⟩,
  ⟨3,2,3,false,50,[11,27,0,0,9,0,46,0,0,0,0,0],128,100,5,100,92⟩,
  ⟨3,2,0,true,20,[7,34,0,0,48,0,0,0,0,0,0,0,0,0,0],0,100,35,100,144⟩,
  ⟨3,2,1,true,20,[7,26,0,0,37,0,17,0,20,0,0,0,0,0,0,0],35,100,44,100,91⟩,
  ⟨3,3,3,false,50,[10,31,0,0,11,0,34,0,0,0,0,0,0],134,100,4,100,68⟩,
  ⟨3,3,0,true,20,[7,34,0,0,48,0,0,0,0,0,0,0,0,0,0,0],0,100,28,100,144⟩,
  ⟨3,3,1,true,20,[7,26,0,0,37,0,17,0,21,0,0,0,0,0,0,0,0],35,100,36,100,91⟩,
  ⟨3,4,3,false,50,[9,36,0,0,12,0,24,0,0,0,0,0,0,0],142,100,3,100,48⟩,
  ⟨3,4,0,true,20,[7,34,0,0,48,0,0,0,0,0,0,0,0,0,0,0,0],0,100,21,100,144⟩,
  ⟨3,4,1,true,20,[4,26,0,0,37,0,17,0,20,25,0,0,0,0,0,0,0,0],6,100,31,100,166⟩,
  ⟨3,5,3,false,20,[3,18,0,0,6,0,0,0,0,0,0,0,0,0,7],155,100,4,100,0⟩,
  ⟨3,5,0,true,20,[7,34,1,0,48,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,13,100,145⟩,
  ⟨3,5,1,true,20,[4,26,0,0,37,0,17,0,21,31,0,0,0,0,0,0,0,0,0],0,100,15,100,184⟩,
  ⟨4,0,4,false,20,[5,0,0,0,0,0,0,0,0,0,0],0,100,177,100,0⟩,
  ⟨4,0,0,true,20,[5,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,177,100,0⟩
]

def rateEightCerts_2 : List PolytopeCert := [
  ⟨4,0,1,true,20,[5,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,177,100,0⟩,
  ⟨4,0,2,true,20,[5,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,177,100,0⟩,
  ⟨4,1,4,false,20,[3,11,0,0,4,0,0,0,0,20,0,0],165,100,5,100,0⟩,
  ⟨4,1,0,true,20,[4,37,102,0,0,0,0,0,0,0,0,0,19,0,0],0,100,49,100,204⟩,
  ⟨4,1,1,true,20,[5,21,0,0,29,0,0,0,20,0,0,0,0,10,0,0],75,100,45,100,87⟩,
  ⟨4,1,2,true,20,[5,21,0,0,29,0,0,0,20,0,0,0,0,11,0,0],75,100,26,100,58⟩,
  ⟨4,2,4,false,100,[18,70,0,0,24,0,0,0,0,19,0,0,0],158,100,6,10000,0⟩,
  ⟨4,2,0,true,20,[7,34,0,0,48,0,0,0,0,0,0,0,0,0,0,0],0,100,19,100,192⟩,
  ⟨4,2,1,true,20,[4,26,1,0,37,0,17,0,21,26,0,0,0,0,0,0,0],5,100,27,100,233⟩,
  ⟨4,2,2,true,20,[5,27,0,0,38,0,0,0,20,0,0,0,0,0,0,0,0],75,100,17,100,76⟩,
  ⟨4,3,4,false,100,[18,70,0,0,24,0,0,0,0,1,0,0,0,0],158,100,6,10000,0⟩,
  ⟨4,3,0,true,20,[7,34,0,0,48,0,0,0,0,0,0,0,0,0,0,0,0],0,100,17,100,192⟩,
  ⟨4,3,1,true,20,[4,26,0,0,37,0,17,0,21,29,0,0,0,0,0,0,0,0],0,100,23,100,244⟩,
  ⟨4,3,2,true,20,[5,28,0,0,40,0,0,0,21,0,0,0,0,0,0,0,0,0],75,100,10,100,80⟩,
  ⟨4,4,4,false,500,[85,370,0,0,124,0,0,0,0,0,0,0,0,0,0],791,500,6,10000,0⟩,
  ⟨4,4,0,true,20,[7,34,1,0,48,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,13,100,194⟩,
  ⟨4,4,1,true,20,[3,21,1,0,29,0,0,0,20,34,0,0,0,0,0,0,0,0,0],25,100,25,100,224⟩,
  ⟨4,4,2,true,20,[5,29,0,0,40,0,0,0,21,0,0,0,0,0,0,0,0,0,0],75,100,8,100,80⟩,
  ⟨4,5,4,false,500,[75,414,0,0,138,0,0,0,0,0,0,0,0,0,0,0],787,500,2,1000,0⟩,
  ⟨4,5,0,true,20,[7,34,0,0,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,12,100,192⟩,
  ⟨4,5,1,true,20,[3,26,0,0,36,0,15,0,20,35,0,0,0,0,0,0,0,0,0,0],0,100,22,100,263⟩,
  ⟨4,5,2,true,20,[5,29,0,0,40,0,0,0,20,0,0,0,0,0,0,0,0,0,0,0],75,100,9,100,80⟩
]

def rateEightCerts : List PolytopeCert := rateEightCerts_0 ++ rateEightCerts_1 ++ rateEightCerts_2

def rateSixteenCerts_0 : List PolytopeCert := [
  ⟨0,0,0,false,20,[0,10,0,0,30,0],0,100,94,100,0⟩,
  ⟨0,1,0,false,20,[27,14,0,0,0,0,0],0,100,94,100,0⟩,
  ⟨0,2,0,false,20,[21,0,0,0,0,0,0,0],0,100,107,100,0⟩,
  ⟨0,3,0,false,20,[9,17,0,0,0,0,0,0,0],0,100,118,100,0⟩,
  ⟨0,4,0,false,20,[6,17,0,0,0,0,0,0,0,0],0,100,133,100,0⟩,
  ⟨0,5,0,false,20,[5,18,0,0,0,0,0,0,0,0,0],0,100,143,100,0⟩,
  ⟨0,6,0,false,20,[4,18,0,0,0,0,0,0,0,0,0,0],0,100,157,100,0⟩,
  ⟨1,0,1,false,20,[20,0,0,0,0,0,0,0],0,100,107,100,0⟩,
  ⟨1,1,1,false,20,[21,20,0,0,20,0,0,0,0],0,100,107,100,0⟩,
  ⟨1,2,1,false,20,[20,0,0,0,1,0,0,0,0,0],0,100,107,100,0⟩,
  ⟨1,3,1,false,20,[20,0,0,0,0,0,0,0,0,0,0],0,100,108,100,0⟩,
  ⟨1,4,1,false,20,[9,11,42,0,0,0,0,0,0,0,0,0],3,100,91,100,42⟩,
  ⟨1,5,1,false,20,[7,0,0,0,0,0,0,0,0,0,0,0,0],65,100,88,100,0⟩,
  ⟨1,6,1,false,20,[6,0,0,0,0,0,0,0,0,0,0,0,0,0],70,100,96,100,0⟩,
  ⟨2,0,2,false,20,[10,0,0,0,0,0,0,0,0],0,100,127,100,0⟩,
  ⟨2,0,0,true,20,[10,0,0,0,0,0,0,0,0,0,0,0],0,100,127,100,0⟩,
  ⟨2,1,2,false,20,[9,20,0,0,20,0,0,0,0,0],55,100,55,100,0⟩,
  ⟨2,1,0,true,20,[11,30,0,0,61,0,0,0,0,0,0,0,0],0,100,73,100,122⟩,
  ⟨2,2,2,false,20,[8,20,0,0,20,0,0,0,0,0,0],60,100,47,100,0⟩,
  ⟨2,2,0,true,20,[9,32,0,0,64,0,0,0,0,0,0,0,0,0],0,100,68,100,128⟩,
  ⟨2,3,2,false,20,[6,20,0,0,20,0,0,0,0,0,0,0],70,100,43,100,0⟩,
  ⟨2,3,0,true,20,[7,34,0,0,68,0,0,0,0,0,0,0,0,0,0],0,100,66,100,136⟩,
  ⟨2,4,2,false,20,[5,20,0,0,21,0,0,0,0,0,0,0,0],75,100,36,100,0⟩,
  ⟨2,4,0,true,20,[6,35,0,0,71,0,0,0,0,0,0,0,0,0,0,0],0,100,62,100,142⟩,
  ⟨2,5,2,false,20,[4,20,0,0,21,0,0,0,0,0,0,0,0,0],80,100,35,100,0⟩,
  ⟨2,5,0,true,20,[5,36,0,0,72,0,0,0,0,0,0,0,0,0,0,0,0],0,100,63,100,144⟩,
  ⟨2,6,2,false,20,[0,41,0,0,21,0,0,0,0,0,0,0,0,0,80],100,100,39,100,0⟩,
  ⟨2,6,0,true,20,[4,37,0,0,74,1,0,2,0,0,0,0,0,0,0,0,0,0],0,100,64,100,148⟩
]

def rateSixteenCerts_1 : List PolytopeCert := [
  ⟨3,0,3,false,20,[7,0,0,0,0,0,0,0,0,0],0,100,145,100,0⟩,
  ⟨3,0,0,true,20,[7,0,0,0,0,0,0,0,0,0,0,0,0],0,100,145,100,0⟩,
  ⟨3,0,1,true,20,[7,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,145,100,0⟩,
  ⟨3,1,3,false,20,[5,7,0,0,7,0,28,0,0,0,0],106,100,15,100,56⟩,
  ⟨3,1,0,true,20,[8,33,0,0,66,0,0,0,0,0,0,0,0,0],0,100,66,100,198⟩,
  ⟨3,1,1,true,20,[7,31,0,0,61,0,41,0,20,0,0,0,0,0,0],14,100,74,100,163⟩,
  ⟨3,2,3,false,20,[5,12,0,0,4,0,43,0,0,0,0,0],102,100,11,100,86⟩,
  ⟨3,2,0,true,20,[7,34,0,0,67,0,0,0,0,0,0,0,0,0,0],0,100,66,100,201⟩,
  ⟨3,2,1,true,20,[7,31,0,0,61,0,41,0,21,0,0,0,0,0,0,0],14,100,68,100,163⟩,
  ⟨3,3,3,false,20,[4,14,0,0,5,0,38,0,0,0,0,0,0],108,100,11,100,76⟩,
  ⟨3,3,0,true,20,[7,34,0,0,67,0,0,0,0,0,0,0,0,0,0,0],0,100,60,100,201⟩,
  ⟨3,3,1,true,20,[7,31,0,0,61,0,41,0,20,0,0,0,0,0,0,0,0],14,100,63,100,163⟩,
  ⟨3,4,3,false,20,[4,16,0,0,6,0,34,0,0,0,0,0,0,0],108,100,7,100,68⟩,
  ⟨3,4,0,true,20,[7,34,1,0,67,0,0,0,0,0,0,0,0,0,0,0,0],0,100,54,100,202⟩,
  ⟨3,4,1,true,20,[7,31,0,0,61,0,41,0,20,0,0,0,0,0,0,0,0,0],14,100,57,100,163⟩,
  ⟨3,5,3,false,20,[3,17,0,0,6,0,31,0,0,0,0,0,0,0,0],117,100,10,100,62⟩,
  ⟨3,5,0,true,20,[7,34,1,0,67,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,48,100,202⟩,
  ⟨3,5,1,true,20,[7,31,0,0,61,1,41,0,21,0,0,0,0,0,0,0,0,0,0],14,100,51,100,163⟩,
  ⟨3,6,3,false,20,[2,23,0,0,8,0,0,0,0,0,0,0,0,0,0,30],150,100,12,100,0⟩,
  ⟨3,6,0,true,20,[7,34,0,0,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,43,100,201⟩,
  ⟨3,6,1,true,20,[6,31,0,0,61,0,41,0,21,20,0,0,0,0,0,0,0,0,0,0],0,100,35,100,223⟩,
  ⟨4,0,4,false,20,[5,0,0,0,0,0,0,0,0,0,0],0,100,166,100,0⟩,
  ⟨4,0,0,true,20,[5,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,166,100,0⟩,
  ⟨4,0,1,true,20,[5,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,166,100,0⟩,
  ⟨4,0,2,true,20,[5,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,166,100,0⟩,
  ⟨4,1,4,false,20,[4,0,0,0,0,0,62,0,0,1,0,0],103,100,10,100,186⟩,
  ⟨4,1,0,true,20,[6,35,0,0,70,0,0,0,0,0,0,0,0,0,0],0,100,63,100,280⟩,
  ⟨4,1,1,true,20,[6,31,0,0,61,0,41,0,20,0,0,0,0,0,0,0],19,100,66,100,224⟩
]

def rateSixteenCerts_2 : List PolytopeCert := [
  ⟨4,1,2,true,20,[5,20,0,0,41,0,0,0,20,0,0,0,0,0,0,0],75,100,51,100,82⟩,
  ⟨4,2,4,false,20,[4,15,0,0,5,0,28,0,0,0,0,0,0],601,500,45,1000,84⟩,
  ⟨4,2,0,true,20,[7,34,0,0,67,0,0,0,0,0,0,0,0,0,0,0],0,100,56,100,268⟩,
  ⟨4,2,1,true,20,[7,31,0,0,61,0,41,0,21,0,0,0,0,0,0,0,0],14,100,58,100,224⟩,
  ⟨4,2,2,true,20,[5,27,0,0,54,0,0,0,20,0,0,0,0,0,0,0,0],75,100,40,100,108⟩,
  ⟨4,3,4,false,50,[9,39,0,0,13,0,59,0,0,0,0,0,0,0],127,100,4,100,177⟩,
  ⟨4,3,0,true,20,[7,34,0,0,67,0,0,0,0,0,0,0,0,0,0,0,0],0,100,52,100,268⟩,
  ⟨4,3,1,true,20,[7,31,1,0,61,0,41,0,21,0,0,0,0,0,0,0,0,0],14,100,54,100,225⟩,
  ⟨4,3,2,true,20,[5,28,0,0,56,0,0,0,20,0,0,0,0,0,0,0,0,0],75,100,36,100,112⟩,
  ⟨4,4,4,false,50,[8,41,0,0,14,0,50,0,0,0,0,0,0,0,0],132,100,4,100,150⟩,
  ⟨4,4,0,true,20,[7,34,0,0,67,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,49,100,268⟩,
  ⟨4,4,1,true,20,[7,31,0,0,61,0,41,0,21,0,0,0,0,0,0,0,0,0,0],14,100,51,100,224⟩,
  ⟨4,4,2,true,20,[4,29,0,0,57,0,0,0,20,0,0,0,0,0,0,0,0,0,0],80,100,39,100,114⟩,
  ⟨4,5,4,false,20,[3,18,0,0,6,0,17,0,0,0,0,0,0,0,0,0],134,100,4,100,51⟩,
  ⟨4,5,0,true,20,[7,34,1,0,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,44,100,270⟩,
  ⟨4,5,1,true,20,[7,31,1,0,61,0,41,0,21,0,0,0,0,0,0,0,0,0,0,0],14,100,47,100,225⟩,
  ⟨4,5,2,true,20,[5,28,0,0,57,0,0,0,20,0,0,0,0,0,0,0,0,0,0,0],75,100,31,100,114⟩,
  ⟨4,6,4,false,20,[3,21,0,0,7,0,0,0,0,0,0,0,0,0,0,0,14],150,100,1,100,0⟩,
  ⟨4,6,0,true,20,[7,34,0,0,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,42,100,268⟩,
  ⟨4,6,1,true,20,[6,31,1,0,61,0,41,1,20,20,0,0,0,0,0,0,0,0,0,0,0],0,100,34,100,305⟩,
  ⟨4,6,2,true,20,[4,28,0,0,57,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,0],80,100,32,100,114⟩,
  ⟨5,0,5,false,20,[4,0,0,0,0,0,0,0,0,0,0,0],0,100,185,100,0⟩,
  ⟨5,0,0,true,20,[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,185,100,0⟩,
  ⟨5,0,1,true,20,[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,185,100,0⟩,
  ⟨5,0,2,true,20,[4,1,1,0,0,1,0,1,0,0,0,0,0,0,1,0],0,100,184,100,1⟩,
  ⟨5,0,3,true,20,[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,185,100,0⟩,
  ⟨5,1,5,false,20,[2,14,0,0,5,0,0,0,0,0,30,0,0],165,100,6,100,0⟩,
  ⟨5,1,0,true,20,[4,37,1,0,74,0,0,0,0,0,0,0,0,19,0,0],0,100,62,100,372⟩
]

def rateSixteenCerts_3 : List PolytopeCert := [
  ⟨5,1,1,true,20,[4,37,0,0,74,0,67,0,20,0,0,0,0,0,19,0,0],0,100,62,100,363⟩,
  ⟨5,1,2,true,20,[4,21,1,0,41,0,0,0,20,0,0,0,0,0,10,0,0],80,100,51,100,124⟩,
  ⟨5,1,3,true,20,[4,21,0,0,41,0,0,0,20,0,0,0,0,0,11,0,0],80,100,32,100,82⟩,
  ⟨5,2,5,false,20,[3,18,0,0,6,0,0,0,0,0,11,0,0,0],155,100,1,100,0⟩,
  ⟨5,2,0,true,20,[7,34,1,0,67,0,0,0,0,0,0,0,0,0,0,0,0],0,100,45,100,337⟩,
  ⟨5,2,1,true,20,[7,34,0,0,67,0,54,0,20,0,0,0,0,0,0,0,0,0],0,100,48,100,322⟩,
  ⟨5,2,2,true,20,[4,29,0,0,58,0,0,0,20,0,0,0,0,0,0,0,0,0],80,100,37,100,174⟩,
  ⟨5,2,3,true,20,[4,29,0,0,58,0,0,0,20,0,0,0,0,0,0,0,0,0],80,100,22,100,116⟩,
  ⟨5,3,5,false,20,[3,18,0,0,6,0,0,0,0,0,8,0,0,0,0],155,100,1,100,0⟩,
  ⟨5,3,0,true,20,[7,34,1,0,67,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,43,100,337⟩,
  ⟨5,3,1,true,20,[7,34,1,0,67,0,54,0,20,0,0,0,0,0,0,0,0,0,0],0,100,46,100,324⟩,
  ⟨5,3,2,true,20,[4,28,0,0,57,0,0,0,20,0,0,0,0,0,0,0,0,0,0],80,100,37,100,171⟩,
  ⟨5,3,3,true,20,[4,29,0,0,57,0,0,0,21,0,0,0,0,0,0,0,0,0,0],80,100,20,100,114⟩,
  ⟨5,4,5,false,20,[3,18,0,0,6,0,0,0,0,0,5,0,0,0,0,0],155,100,1,100,0⟩,
  ⟨5,4,0,true,20,[7,34,1,0,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,42,100,337⟩,
  ⟨5,4,1,true,20,[7,34,0,0,67,0,54,0,20,0,0,0,0,0,0,0,0,0,0,0],0,100,46,100,322⟩,
  ⟨5,4,2,true,20,[4,28,0,0,57,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0],80,100,35,100,171⟩,
  ⟨5,4,3,true,20,[4,28,0,0,57,0,0,0,20,0,0,0,0,0,0,0,0,0,0,0],80,100,22,100,114⟩,
  ⟨5,5,5,false,20,[3,18,0,0,6,0,0,0,0,0,2,0,0,0,0,0,0],155,100,1,100,0⟩,
  ⟨5,5,0,true,20,[7,34,0,0,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,42,100,335⟩,
  ⟨5,5,1,true,20,[7,34,0,0,67,0,54,0,20,0,0,0,0,0,0,0,0,0,0,0,0],0,100,44,100,322⟩,
  ⟨5,5,2,true,20,[4,29,0,0,57,0,0,0,20,0,0,0,0,0,0,0,0,0,0,0,0],80,100,36,100,171⟩,
  ⟨5,5,3,true,20,[4,29,0,0,57,1,0,0,21,0,0,0,0,0,0,0,0,0,0,0,0],80,100,18,100,114⟩,
  ⟨5,6,5,false,50,[7,47,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0],154,100,1,100,0⟩,
  ⟨5,6,0,true,20,[7,34,1,0,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,40,100,337⟩,
  ⟨5,6,1,true,20,[7,34,0,0,67,0,54,0,20,0,0,0,0,0,0,0,0,0,0,0,0,0],0,100,43,100,322⟩,
  ⟨5,6,2,true,20,[3,25,1,0,49,0,0,0,20,37,0,0,0,0,0,0,0,0,0,0,0,0],39,100,29,100,333⟩,
  ⟨5,6,3,true,20,[5,29,0,0,57,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,0,0],75,100,11,100,114⟩
]

def rateSixteenCerts : List PolytopeCert := rateSixteenCerts_0 ++ rateSixteenCerts_1 ++ rateSixteenCerts_2 ++ rateSixteenCerts_3

private theorem rateEightCerts_0_valid : rateEightCerts_0.all (checkPolytopeCert rateEightCfg) = true := by decide
private theorem rateEightCerts_1_valid : rateEightCerts_1.all (checkPolytopeCert rateEightCfg) = true := by decide
private theorem rateEightCerts_2_valid : rateEightCerts_2.all (checkPolytopeCert rateEightCfg) = true := by decide

theorem rateEightCerts_valid : rateEightCerts.all (checkPolytopeCert rateEightCfg) = true := by
  simp only [rateEightCerts, List.all_append, Bool.and_eq_true]
  exact ⟨⟨rateEightCerts_0_valid, rateEightCerts_1_valid⟩, rateEightCerts_2_valid⟩

theorem rateEightCerts_coverage :
    (allSignatures 4 5).all (fun sig =>
      rateEightCerts.any fun c => decide ((c.da, c.db, c.d1, c.hasRep) = sig)) = true := by decide

private theorem rateSixteenCerts_0_valid : rateSixteenCerts_0.all (checkPolytopeCert rateSixteenCfg) = true := by decide
private theorem rateSixteenCerts_1_valid : rateSixteenCerts_1.all (checkPolytopeCert rateSixteenCfg) = true := by decide
private theorem rateSixteenCerts_2_valid : rateSixteenCerts_2.all (checkPolytopeCert rateSixteenCfg) = true := by decide
private theorem rateSixteenCerts_3_valid : rateSixteenCerts_3.all (checkPolytopeCert rateSixteenCfg) = true := by decide

theorem rateSixteenCerts_valid : rateSixteenCerts.all (checkPolytopeCert rateSixteenCfg) = true := by
  simp only [rateSixteenCerts, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨rateSixteenCerts_0_valid, rateSixteenCerts_1_valid⟩, rateSixteenCerts_2_valid⟩, rateSixteenCerts_3_valid⟩

theorem rateSixteenCerts_coverage :
    (allSignatures 5 6).all (fun sig =>
      rateSixteenCerts.any fun c => decide ((c.da, c.db, c.d1, c.hasRep) = sig)) = true := by decide

/-- **Rate `1/8` (`n = 2^30`, `e = 694,116,763`) 5D Polytope-Farkas certificate closure (`66/66`
signatures).** For every discrete signature `(da, db, d1, hasRep)` with `da ≤ 4, db ≤ 5`, every
point `P` of its 5D polytope (`ω ≤ 28/5`), every abstract `NodeData` satisfying the row budgets
`SatisfiesBounds (1/8)`, every `L' ≥ 1,852`, and every density vector `d` with
`∑ (d i - 7071/20000)^2 ≤ n * (((A / n) - 1/8) / L' + (1/8 - (A / n)^2))`, the mean contact order
satisfies `k̄ < 5953/10000 + (3601/10000) * P.ω`.

This is a statement about the abstract structures only. The interpretation (node data and variance
bound coming from a list of `L'` codewords, the inequality forcing quotient-contact interpolation
at `m_q = 500, s_q = 32`, and the resulting list-size figure `9,292`) belongs to the written
argument and is not formalized. -/
theorem rateEight_prime_polytope_farkas_closure
    {da db d1 : ℕ} {hasRep : Bool}
    (hda : da ≤ 4) (hdb : db ≤ 5)
    (hrep : if hasRep then d1 + 2 ≤ da else d1 = da)
    (nd : NodeData (2 ^ 30) da db d1 hasRep)
    (d : Fin (2 ^ 30) → ℚ) (L' : ℕ) (hL' : 1852 ≤ L')
    (P : PolytopePoint da db d1 hasRep (max 1 (max (da + 1) db) : ℚ) ((28 : ℚ) / 5))
    (hbounds : SatisfiesBounds (1 / 8) nd d P)
    (hvar : ∑ i : Fin (2 ^ 30), (d i - (7071 : ℚ) / 20000) ^ 2 ≤
      ((2 ^ 30 : ℕ) : ℚ) * ((((2 ^ 30 - 694116763 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 8) / (L' : ℚ) +
        (1 / 8 - (((2 ^ 30 - 694116763 : ℕ) : ℚ) / (2 ^ 30 : ℕ)) ^ 2))) :
    (∑ i : Fin (2 ^ 30), (nd.k i : ℚ)) / ((2 ^ 30 : ℕ) : ℚ) <
      (5953 : ℚ) / 10000 + ((3601 : ℚ) / 10000) * P.ω := by
  set V_var : ℚ := ((((2 ^ 30 - 694116763 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 8) / (L' : ℚ) +
    (1 / 8 - (((2 ^ 30 - 694116763 : ℕ) : ℚ) / (2 ^ 30 : ℕ)) ^ 2))
  have hV_small : ((90 : ℚ) / 1) ^ 2 * V_var < 1 := by
    have hL_q : (1852 : ℚ) ≤ (L' : ℚ) := by exact_mod_cast hL'
    have hnum_nn : (0 : ℚ) ≤ ((2 ^ 30 - 694116763 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 8 := by norm_num
    have hdiv_le : (((2 ^ 30 - 694116763 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 8) / (L' : ℚ) ≤
        (((2 ^ 30 - 694116763 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 8) / 1852 :=
      div_le_div_of_nonneg_left hnum_nn (by norm_num) hL_q
    have hbase : ((90 : ℚ) / 1) ^ 2 * ((((2 ^ 30 - 694116763 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 8) / 1852 +
        (1 / 8 - (((2 ^ 30 - 694116763 : ℕ) : ℚ) / (2 ^ 30 : ℕ)) ^ 2)) < 1 := by norm_num
    dsimp only [V_var]; nlinarith
  exact rate_polytope_closure_of_certs rateEightCfg 4 5 rateEightCerts
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rateEightCerts_coverage rateEightCerts_valid hda hdb hrep (by norm_num)
    nd d V_var P hbounds hvar hV_small

/-- **Rate `1/16` (`n = 2^30`, `e = 805,306,371`) 5D Polytope-Farkas certificate closure
(`112/112` signatures).** For every discrete signature `(da, db, d1, hasRep)` with
`da ≤ 5, db ≤ 6`, every point `P` of its 5D polytope (`ω ≤ 33/5`), every abstract `NodeData`
satisfying `SatisfiesBounds (1/16)`, every `L' ≥ 1,693`, and every density vector `d` obeying the
stated variance bound, the mean contact order satisfies `k̄ < 6925/10000 + (2560/10000) * P.ω`.

As at rate `1/8`, this concerns the abstract structures only; the list-decoding interpretation
(quotient-contact interpolation at `m_q = 400, s_q = 28`, list-size figure `12,020`) is the
written, unformalized part. -/
theorem rateSixteen_prime_polytope_farkas_closure
    {da db d1 : ℕ} {hasRep : Bool}
    (hda : da ≤ 5) (hdb : db ≤ 6)
    (hrep : if hasRep then d1 + 2 ≤ da else d1 = da)
    (nd : NodeData (2 ^ 30) da db d1 hasRep)
    (d : Fin (2 ^ 30) → ℚ) (L' : ℕ) (hL' : 1693 ≤ L')
    (P : PolytopePoint da db d1 hasRep (max 1 (max (da + 1) db) : ℚ) ((33 : ℚ) / 5))
    (hbounds : SatisfiesBounds (1 / 16) nd d P)
    (hvar : ∑ i : Fin (2 ^ 30), (d i - (24999 : ℚ) / 100000) ^ 2 ≤
      ((2 ^ 30 : ℕ) : ℚ) * ((((2 ^ 30 - 805306371 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 16) / (L' : ℚ) +
        (1 / 16 - (((2 ^ 30 - 805306371 : ℕ) : ℚ) / (2 ^ 30 : ℕ)) ^ 2))) :
    (∑ i : Fin (2 ^ 30), (nd.k i : ℚ)) / ((2 ^ 30 : ℕ) : ℚ) <
      (6925 : ℚ) / 10000 + ((2560 : ℚ) / 10000) * P.ω := by
  set V_var : ℚ := ((((2 ^ 30 - 805306371 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 16) / (L' : ℚ) +
    (1 / 16 - (((2 ^ 30 - 805306371 : ℕ) : ℚ) / (2 ^ 30 : ℕ)) ^ 2))
  have hV_small : ((95 : ℚ) / 1) ^ 2 * V_var < 1 := by
    have hL_q : (1693 : ℚ) ≤ (L' : ℚ) := by exact_mod_cast hL'
    have hnum_nn : (0 : ℚ) ≤ ((2 ^ 30 - 805306371 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 16 := by norm_num
    have hdiv_le : (((2 ^ 30 - 805306371 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 16) / (L' : ℚ) ≤
        (((2 ^ 30 - 805306371 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 16) / 1693 :=
      div_le_div_of_nonneg_left hnum_nn (by norm_num) hL_q
    have hbase : ((95 : ℚ) / 1) ^ 2 * ((((2 ^ 30 - 805306371 : ℕ) : ℚ) / (2 ^ 30 : ℕ) - 1 / 16) / 1693 +
        (1 / 16 - (((2 ^ 30 - 805306371 : ℕ) : ℚ) / (2 ^ 30 : ℕ)) ^ 2)) < 1 := by norm_num
    dsimp only [V_var]; nlinarith
  exact rate_polytope_closure_of_certs rateSixteenCfg 5 6 rateSixteenCerts
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rateSixteenCerts_coverage rateSixteenCerts_valid hda hdb hrep (by norm_num)
    nd d V_var P hbounds hvar hV_small

/-- Integer arithmetic only: the written argument's total list-size formula
`g_roots + 2 * max (L_CS + 60) res_q res_pri`, evaluated at `n = 2^30`, `e = J + 1`.
- Rate `1/8` (`e = 694,116,763`): `g_roots = 16`, `res_pri = 4,638`, `res_q = 1,593`,
  `L_CS = 1,852`, total `9,292`, and `9,292 * 115,555 ≤ 2^30`.
- Rate `1/16` (`e = 805,306,371`): `g_roots = 20`, `res_pri = 6,000`, `res_q = 1,784`,
  `L_CS = 1,693`, total `12,020`, and `12,020 * 89,329 ≤ 2^30`.

This theorem does not assert that any Reed–Solomon list has at most this many elements; that the
formula bounds a list size is the unformalized part of the argument. -/
theorem production_prime_list_caps_vs_B1 :
    let B1 := 2 ^ 30
    let w8 := 2 ^ 27 - 1
    let A8 := B1 - 694116763
    let w16 := 2 ^ 26 - 1
    let A16 := B1 - 805306371
    ((6 * A8) / w8 + 2 * max (max (1852 + 60) ((500 * A8 + 32 * 751619271) / w8))
      ((2 * 400 * A8 + 140 * (6 * A8)) / w8) ≤ 9292) ∧ (9292 * 115555 ≤ B1) ∧
    ((5 * A16) / w16 + 2 * max (max (1693 + 60) ((400 * A16 + 28 * 442918495) / w16))
      ((2 * 400 * A16 + 140 * (5 * A16)) / w16) ≤ 12020) ∧ (12020 * 89329 ≤ B1) := by
  norm_num

#print axioms checkPolytopeCert_sound
#print axioms rate_polytope_closure_of_certs
#print axioms rateEightCerts_valid
#print axioms rateEightCerts_coverage
#print axioms rateSixteenCerts_valid
#print axioms rateSixteenCerts_coverage
#print axioms rateEight_prime_polytope_farkas_closure
#print axioms rateSixteen_prime_polytope_farkas_closure
#print axioms production_prime_list_caps_vs_B1

end ArkLib.ProximityGap.Frontier.DrdosFarkasClosure
