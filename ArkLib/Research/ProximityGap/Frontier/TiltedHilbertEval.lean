/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertQuasi

/-! # Exact O(1) zero-array evaluator for order-three tilted Taylor-Hilbert bounds

Wraps the verified quasipolynomials and Faulhaber stride sums from `TiltedHilbertQuasi`
over `ℤ` (zero value for nonpositive arguments) to compute `hits`, `moment`, and the
per-site rank upper bound `rank` for `pinned-incidence.md` with zero large tables.
-/
set_option autoImplicit false
namespace ProximityGap.TiltedHilbertEval
open Finset ProximityGap.TiltedHilbertQuasi

/-- Zero-extended `ℤ` wrappers for `F`, `P`, `H`, `G` and their Faulhaber stride sums. -/
def Fz (n : ℤ) : ℤ := if n ≤ 0 then 0 else (F n.toNat : ℤ)
def Pz (n : ℤ) : ℤ := if n ≤ 0 then 0 else (P n.toNat : ℤ)
def Hz (n : ℤ) : ℤ := if n ≤ 0 then 0 else (H n.toNat : ℤ)
def Gz (n : ℤ) : ℤ := if n ≤ 0 then 0 else (G n.toNat : ℤ)

def FsumZ (s : ℕ) (n : ℤ) : ℤ := if n ≤ 0 then 0 else (Fsum s n.toNat : ℤ)
def HsumZ (s : ℕ) (n : ℤ) : ℤ := if n ≤ 0 then 0 else (Hsum s n.toNat : ℤ)
def GsumZ (s : ℕ) (n : ℤ) : ℤ := if n ≤ 0 then 0 else (Gsum s n.toNat : ℤ)
def FwsumZi (s : ℕ) (n : ℤ) : ℤ := if n ≤ 0 then 0 else FwsumZ s n.toNat

/-- Increasing progression sums `∑_{y ∈ [lo, hi)} f(s * y + off)` in O(1). -/
def progF (s : ℕ) (off : ℤ) (lo hi : ℕ) : ℤ :=
  if hi ≤ lo then 0
  else FsumZ s ((s : ℤ) * ((hi : ℤ) - 1) + off) - FsumZ s ((s : ℤ) * ((lo : ℤ) - 1) + off)
def progH (s : ℕ) (off : ℤ) (lo hi : ℕ) : ℤ :=
  if hi ≤ lo then 0
  else HsumZ s ((s : ℤ) * ((hi : ℤ) - 1) + off) - HsumZ s ((s : ℤ) * ((lo : ℤ) - 1) + off)
def progG (s : ℕ) (off : ℤ) (lo hi : ℕ) : ℤ :=
  if hi ≤ lo then 0
  else GsumZ s ((s : ℤ) * ((hi : ℤ) - 1) + off) - GsumZ s ((s : ℤ) * ((lo : ℤ) - 1) + off)

/-- Decreasing progression sum `∑_{w ∈ [lo, hi)} Fz(off - s * w)` in O(1). -/
def dprogF (s : ℕ) (off : ℤ) (lo hi : ℕ) : ℤ :=
  if hi ≤ lo then 0 else FsumZ s (off - (s : ℤ) * (lo : ℤ)) - FsumZ s (off - (s : ℤ) * (hi : ℤ))

/-- Weighted decreasing progression sum `∑_{w ∈ [lo, hi)} (hi - w) * Fz(off - s * w)` in O(1). -/
def dwprogF (s : ℕ) (off : ℤ) (lo hi : ℕ) : ℤ :=
  if hi ≤ lo then 0 else
    let n := off - (s : ℤ) * (lo : ℤ)
    let m : ℤ := (hi - lo : ℕ)
    m * FsumZ s n - FwsumZi s n + FwsumZi s (n - (s : ℤ) * m)

/-- Inclusion-exclusion slice count `C(t, j)` for any zero-extended additive function `f`. -/
def countFn (f : ℤ → ℤ) (t j : ℤ) : ℤ :=
  if j ≤ 0 then 0
  else if j ≤ t + 1 then f j
  else
    let u := j - t - 1
    if u ≤ t + 2 then f j - f u - f (u - 1) - f (u - 2)
    else
      let w := u - t - 2
      f j - f u - f (u - 1) - f (u - 2) + f w + f (w - 1) + f (w - 2) - f (w - t - 3)

/-- Capped slice count `C_c(t, j)`. -/
def cappedFn (f : ℤ → ℤ) (t j c : ℤ) : ℤ :=
  if t ≤ c ∨ j ≤ 3 * (c + 1) then countFn f t j
  else countFn f t j - countFn f (t - c - 1) (j - 3 * (c + 1))

/-- Exact O(1) `omitted_sum`, `discarded`, `discarded_sum` from `hilbert-slices.md`. -/
def omittedSumFn (t m T : ℤ) (lo hi : ℕ) : ℤ :=
  if hi ≤ lo then 0
  else
    let a : ℕ := max lo (if T ≤ t then 0 else (T - t).toNat)
    let first : ℤ :=
      if hi ≤ a then 0
      else if (hi : ℤ) ≤ t + 1 then progF 4 (-3 * T) a hi
      else
        progF 4 (-3 * T) a hi
          - (progF 3 (-2 * T - t - 1) a hi + progF 3 (-2 * T - t - 2) a hi
             + progF 3 (-2 * T - t - 3) a hi)
          + (progF 2 (-T - 2 * t - 3) a hi + progF 2 (-T - 2 * t - 4) a hi
             + progF 2 (-T - 2 * t - 5) a hi)
          - (Pz ((hi : ℤ) - 3 * t - 5) - Pz ((a : ℤ) - 3 * t - 5))
    let rawMid : ℤ := (4 * t + 3 - m) / 2 + 1
    let mid : ℕ := min hi (max lo (if rawMid ≤ 0 then 0 else rawMid.toNat))
    let cc : ℤ := m - 4 * t - 3
    first
      + progG 4 cc lo mid - progG 12 (cc - 8 * T) lo mid
      + progG 2 0 mid hi - progG 10 (-8 * T) mid hi
      - progH 1 (-t - 1) lo hi + progH 3 (-t - 1 - 2 * T) lo hi

def discardedFn (t m T c y : ℤ) : ℤ :=
  let z := T - y
  let U := min (m + 4 * (y - t) - 3) (2 * y)
  let v := y - t - 1
  let d0 : ℤ :=
    if z ≤ c then
      (if z ≤ t then countFn Fz (t - z) (y - 3 * z) else 0)
        + Gz U - Gz (U - 8 * z) - Hz v + Hz (v - 2 * z)
        - (if c < t then countFn Fz (t - c - 1) (y - 3 * (c + 1)) else 0)
    else
      Gz U - Gz (U - 8 * (c + 1)) - Hz v + Hz (v - 2 * (c + 1))
  if y ≤ t + c + 2 ∧ 8 * y ≤ 4 * t + 4 * T + 4 * c + 3 - m then
    let e := y - 2 * (z + c)
    d0 + Hz (e + min (z - 1) c) - Hz (e - 1)
  else d0

def discardedSumFn (t m T c : ℤ) (lo hi : ℕ) : ℤ :=
  if hi ≤ lo then 0
  else
    let split : ℕ := min hi (max lo (if T ≤ c then 0 else (T - c).toNat))
    let om := omittedSumFn t m T split hi
    let sub := if c < t then
        countFn Pz (t - c - 1) ((hi : ℤ) - 3 * (c + 1))
          - countFn Pz (t - c - 1) ((split : ℤ) - 3 * (c + 1))
      else 0
    let rawMid : ℤ := (4 * t + 3 - m) / 2 + 1
    let mid : ℕ := min split (max lo (if rawMid ≤ 0 then 0 else rawMid.toNat))
    let b : ℤ := m - 4 * t - 3
    let rawTop : ℤ := (4 * t + 4 * T + 4 * c + 3 - m) / 8 + 1
    let top1 : ℕ := if t + c + 3 ≤ 0 then 0 else (t + c + 3).toNat
    let top2 : ℕ := if rawTop ≤ 0 then 0 else rawTop.toNat
    let top : ℕ := min hi (min top1 top2)
    om - sub
      + progG 4 b lo mid - progG 4 (b - 8 * (c + 1)) lo mid
      + progG 2 0 mid split - progG 2 (-8 * (c + 1)) mid split
      - progH 1 (-t - 1) lo split + progH 1 (-t - 1 - 2 * (c + 1)) lo split
      + progH 3 (-2 * T - c) lo (min top split)
      + progH 2 (-T - 2 * c - 1) split top
      - progH 3 (-2 * T - 2 * c - 1) lo top

/-- Exact O(1) `loss[b]` and `prefix[b]` for linear tilt `2i + 5j + 8r ≤ B`. -/
def rawLoss (b : ℕ) (B : ℤ) : ℤ :=
  let lo : ℕ := if B < 0 then 0 else (B / 3 + 1).toNat
  if b ≤ lo then 0
  else
    (Fz b - Fz lo)
      - (dprogF 2 (B + 1) lo b - dprogF 2 (B - 2) lo b)
      + (dprogF 5 (2 * B) lo b - dprogF 5 (2 * B - 3) lo b)
      - (dprogF 8 (3 * B - 2) lo b - dprogF 8 (3 * B - 3) lo b)

def lossFn (b : ℕ) (c : ℕ) (B : ℤ) : ℤ :=
  rawLoss b B - (if 3 * (c + 1) < b then rawLoss (b - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) else 0)

def rawPrefix (b : ℕ) (B : ℤ) : ℤ :=
  let lo : ℕ := if B < 0 then 0 else (B / 3 + 1).toNat
  if b ≤ lo + 1 then 0
  else
    let hi := b - 1
    ((Pz b - Pz (lo + 1 : ℕ)) - ((b - 1 - lo : ℕ) : ℤ) * Fz lo)
      - (dwprogF 2 (B + 1) lo hi - dwprogF 2 (B - 2) lo hi)
      + (dwprogF 5 (2 * B) lo hi - dwprogF 5 (2 * B - 3) lo hi)
      - (dwprogF 8 (3 * B - 2) lo hi - dwprogF 8 (3 * B - 3) lo hi)

def prefixFn (b : ℕ) (c : ℕ) (B : ℤ) : ℤ :=
  rawPrefix b B - (if 3 * (c + 1) < b then rawPrefix (b - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) else 0)

/-- Binary search returning a valid split `hi ∈ [first, min b T]` (soundness needs no cap). -/
def chooseHi (t m T c B : ℤ) (cN : ℕ) (At : ℤ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let y := (lo + hi) / 2
      let M : ℕ := (m + (y : ℤ) - t).toNat
      if cappedFn Fz t M c - lossFn M cN B + cappedFn Fz t y c - discardedFn t m T c y > At
      then chooseHi t m T c B cN At fuel lo y
      else chooseHi t m T c B cN At fuel y hi
    else hi

/-- Evaluate one `t`-layer: returns `(hits_t, moment_t, rank_t)`. -/
def layerEval (m W c B t : ℕ) : ℤ × ℤ × ℤ :=
  let b : ℕ := min (W + 1) ((B + t) / 3 + 1)
  let At : ℤ := cappedFn Fz t b c - lossFn b c B
  if m + b - 1 ≤ t then (At, (t : ℤ) * At, 0)
  else
    let T : ℤ := (b : ℤ) - (m : ℤ) + (t : ℤ)
    let first : ℕ := max 1 (if t + 1 ≤ m then 0 else t + 1 - m)
    let hi0 : ℕ := min b (if T ≤ 0 then 0 else T.toNat)
    let hi : ℕ := chooseHi t m T c B c At 20 (first - 1) hi0
    let M : ℕ := (m + (hi : ℤ) - (t : ℤ)).toNat
    let rk : ℤ :=
      cappedFn Pz t M c - prefixFn M c B
        - discardedSumFn t m T c first hi
        + ((b - hi : ℕ) : ℤ) * At - cappedFn Pz t b c + prefixFn b c B
        - prefixFn first c B + cappedFn Pz t hi c
    (At, (t : ℤ) * At, rk)

/-- Sum `layerEval` over `t ∈ [lo, lo + cnt)` with tail recursion. -/
def sumLayersAux (m W c B : ℕ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ × ℤ × ℤ
  | 0, _, ah, am, ar => (ah, am, ar)
  | cnt + 1, t, ah, am, ar =>
    let r := layerEval m W c B t
    sumLayersAux m W c B cnt (t + 1) (ah + r.1) (am + r.2.1) (ar + r.2.2)

def sumLayers (m W c B lo cnt : ℕ) : ℤ × ℤ × ℤ :=
  sumLayersAux m W c B cnt lo 0 0 0

/-- Exact `Finset.sum` characterization of `sumLayers` and `progF`/`dprogF`/`dwprogF`. -/
theorem sumLayersAux_eq (m W c B cnt t : ℕ) (ah am ar : ℤ) :
    sumLayersAux m W c B cnt t ah am ar =
      (ah + ∑ i ∈ range cnt, (layerEval m W c B (t + i)).1,
       am + ∑ i ∈ range cnt, (layerEval m W c B (t + i)).2.1,
       ar + ∑ i ∈ range cnt, (layerEval m W c B (t + i)).2.2) := by
  induction cnt generalizing t ah am ar with
  | zero => simp [sumLayersAux]
  | succ k ih =>
    simp only [sumLayersAux, ih, sum_range_succ']
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    · simp only [Nat.add_zero]
      have h : ∀ i : ℕ, t + 1 + i = t + (i + 1) := fun i => by omega
      simp_rw [h]; ring

theorem sumLayers_add (m W c B lo a b : ℕ) :
    sumLayers m W c B lo (a + b) =
      let x := sumLayers m W c B lo a
      let y := sumLayers m W c B (lo + a) b
      (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2) := by
  unfold sumLayers
  simp only [sumLayersAux_eq, sum_range_add, zero_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
  · have h : ∀ i : ℕ, lo + a + i = lo + (a + i) := fun i => by omega
    simp_rw [h]

/-- Exact sum identity for `FsumZ` (and `HsumZ`, `GsumZ`). -/
theorem FsumZ_step (s : ℕ) (n : ℤ) (hs : 0 < s) :
    FsumZ s n - FsumZ s (n - s) = Fz n := by
  by_cases hn : n ≤ 0
  · simp [FsumZ, Fz, hn, show n - s ≤ 0 by omega]
  · simp only [FsumZ, Fz, ite_eq_right hn]
    have hnn : 0 ≤ n := by omega
    rw [Fsum_eq_sum s n.toNat hs]
    by_cases hlt_s : n < s
    · rw [ite_eq_left (by omega : n - s ≤ 0), sub_zero]
      have hlt : n.toNat < s := (Int.toNat_lt hnn).mpr hlt_s
      rw [Nat.div_eq_of_lt hlt]; simp
    · by_cases heq_s : n = s
      · rw [ite_eq_left (by omega : n - s ≤ 0), sub_zero]
        have hn_eq : n.toNat = s := by omega
        rw [hn_eq, Nat.div_self hs, sum_range_succ, sum_range_one]
        simp only [Nat.mul_zero, Nat.mul_one, Nat.sub_zero, Nat.sub_self,
          show F 0 = 0 by simp [F, Fnum, poly3], add_zero]
      · have hpos_sub : ¬ (n - s ≤ 0) := by omega
        rw [ite_eq_right hpos_sub, show (n - s).toNat = n.toNat - s by omega,
          Fsum_eq_sum s (n.toNat - s) hs]
        have hd : n.toNat / s = (n.toNat - s) / s + 1 := by
          conv_lhs => rw [show n.toNat = (n.toNat - s) + s by omega]
          exact Nat.add_div_right _ hs
        rw [hd, sum_range_succ']
        simp only [Nat.mul_zero, Nat.sub_zero]
        have heq : ∑ k ∈ range ((n.toNat - s) / s + 1), (F (n.toNat - s * (k + 1)) : ℤ) =
            ∑ k ∈ range ((n.toNat - s) / s + 1), (F (n.toNat - s - s * k) : ℤ) := by
          refine sum_congr rfl fun k _ => ?_
          congr 2; ring_nf; omega
        push_cast; rw [heq]; ring

theorem HsumZ_step (s : ℕ) (n : ℤ) (hs : 0 < s) :
    HsumZ s n - HsumZ s (n - s) = Hz n := by
  by_cases hn : n ≤ 0
  · simp [HsumZ, Hz, hn, show n - s ≤ 0 by omega]
  · simp only [HsumZ, Hz, ite_eq_right hn]
    have hnn : 0 ≤ n := by omega
    rw [Hsum_eq_sum s n.toNat hs]
    by_cases hlt_s : n < s
    · rw [ite_eq_left (by omega : n - s ≤ 0), sub_zero]
      have hlt : n.toNat < s := (Int.toNat_lt hnn).mpr hlt_s
      rw [Nat.div_eq_of_lt hlt]; simp
    · by_cases heq_s : n = s
      · rw [ite_eq_left (by omega : n - s ≤ 0), sub_zero]
        have hn_eq : n.toNat = s := by omega
        rw [hn_eq, Nat.div_self hs, sum_range_succ, sum_range_one]
        simp only [Nat.mul_zero, Nat.mul_one, Nat.sub_zero, Nat.sub_self,
          show H 0 = 0 by simp [H, Hnum, poly3], add_zero]
      · have hpos_sub : ¬ (n - s ≤ 0) := by omega
        rw [ite_eq_right hpos_sub, show (n - s).toNat = n.toNat - s by omega,
          Hsum_eq_sum s (n.toNat - s) hs]
        have hd : n.toNat / s = (n.toNat - s) / s + 1 := by
          conv_lhs => rw [show n.toNat = (n.toNat - s) + s by omega]
          exact Nat.add_div_right _ hs
        rw [hd, sum_range_succ']
        simp only [Nat.mul_zero, Nat.sub_zero]
        have heq : ∑ k ∈ range ((n.toNat - s) / s + 1), (H (n.toNat - s * (k + 1)) : ℤ) =
            ∑ k ∈ range ((n.toNat - s) / s + 1), (H (n.toNat - s - s * k) : ℤ) := by
          refine sum_congr rfl fun k _ => ?_
          congr 2; ring_nf; omega
        push_cast; rw [heq]; ring

theorem GsumZ_step (s : ℕ) (n : ℤ) (hs : 0 < s) :
    GsumZ s n - GsumZ s (n - s) = Gz n := by
  by_cases hn : n ≤ 0
  · simp [GsumZ, Gz, hn, show n - s ≤ 0 by omega]
  · simp only [GsumZ, Gz, ite_eq_right hn]
    have hnn : 0 ≤ n := by omega
    rw [Gsum_eq_sum s n.toNat hs]
    by_cases hlt_s : n < s
    · rw [ite_eq_left (by omega : n - s ≤ 0), sub_zero]
      have hlt : n.toNat < s := (Int.toNat_lt hnn).mpr hlt_s
      rw [Nat.div_eq_of_lt hlt]; simp
    · by_cases heq_s : n = s
      · rw [ite_eq_left (by omega : n - s ≤ 0), sub_zero]
        have hn_eq : n.toNat = s := by omega
        rw [hn_eq, Nat.div_self hs, sum_range_succ, sum_range_one]
        simp only [Nat.mul_zero, Nat.mul_one, Nat.sub_zero, Nat.sub_self,
          show G 0 = 0 by simp [G, Gcoeffs, poly3], add_zero]
      · have hpos_sub : ¬ (n - s ≤ 0) := by omega
        rw [ite_eq_right hpos_sub, show (n - s).toNat = n.toNat - s by omega,
          Gsum_eq_sum s (n.toNat - s) hs]
        have hd : n.toNat / s = (n.toNat - s) / s + 1 := by
          conv_lhs => rw [show n.toNat = (n.toNat - s) + s by omega]
          exact Nat.add_div_right _ hs
        rw [hd, sum_range_succ']
        simp only [Nat.mul_zero, Nat.sub_zero]
        have heq : ∑ k ∈ range ((n.toNat - s) / s + 1), (G (n.toNat - s * (k + 1)) : ℤ) =
            ∑ k ∈ range ((n.toNat - s) / s + 1), (G (n.toNat - s - s * k) : ℤ) := by
          refine sum_congr rfl fun k _ => ?_
          congr 2; ring_nf; omega
        push_cast; rw [heq]; ring

theorem progF_eq_sum (s : ℕ) (off : ℤ) (lo hi : ℕ) (hs : 0 < s) :
    progF s off lo hi = ∑ y ∈ Ico lo hi, Fz ((s : ℤ) * (y : ℤ) + off) := by
  unfold progF
  by_cases h : hi ≤ lo
  · simp [h]
  · rw [ite_eq_right h]
    induction hi with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = lo
      · rw [hk]; simp only [Nat.Ico_succ_singleton, sum_singleton]
        have := FsumZ_step s ((s : ℤ) * (lo : ℤ) + off) hs
        rw [show (s : ℤ) * (lo : ℤ) + off - s = (s : ℤ) * ((lo : ℤ) - 1) + off by ring] at this
        simpa using this
      · have hlt : lo < k := by omega
        rw [sum_Ico_succ_top hlt.le, ← ih (by omega)]
        have := FsumZ_step s ((s : ℤ) * (k : ℤ) + off) hs
        rw [show (s : ℤ) * (k : ℤ) + off - s = (s : ℤ) * ((k : ℤ) - 1) + off by ring] at this
        push_cast at *; rw [add_sub_cancel_right]; linarith

theorem progH_eq_sum (s : ℕ) (off : ℤ) (lo hi : ℕ) (hs : 0 < s) :
    progH s off lo hi = ∑ y ∈ Ico lo hi, Hz ((s : ℤ) * (y : ℤ) + off) := by
  unfold progH
  by_cases h : hi ≤ lo
  · simp [h]
  · rw [ite_eq_right h]
    induction hi with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = lo
      · rw [hk]
        simp only [Nat.Ico_succ_singleton, sum_singleton]
        have := HsumZ_step s ((s : ℤ) * (lo : ℤ) + off) hs
        rw [show (s : ℤ) * (lo : ℤ) + off - s = (s : ℤ) * ((lo : ℤ) - 1) + off by ring] at this
        simpa using this
      · have hlt : lo < k := by omega
        rw [sum_Ico_succ_top hlt.le, ← ih (by omega)]
        have := HsumZ_step s ((s : ℤ) * (k : ℤ) + off) hs
        rw [show (s : ℤ) * (k : ℤ) + off - s = (s : ℤ) * ((k : ℤ) - 1) + off by ring] at this
        push_cast at *; rw [add_sub_cancel_right]; linarith

theorem progG_eq_sum (s : ℕ) (off : ℤ) (lo hi : ℕ) (hs : 0 < s) :
    progG s off lo hi = ∑ y ∈ Ico lo hi, Gz ((s : ℤ) * (y : ℤ) + off) := by
  unfold progG
  by_cases h : hi ≤ lo
  · simp [h]
  · rw [ite_eq_right h]
    induction hi with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = lo
      · rw [hk]
        simp only [Nat.Ico_succ_singleton, sum_singleton]
        have := GsumZ_step s ((s : ℤ) * (lo : ℤ) + off) hs
        rw [show (s : ℤ) * (lo : ℤ) + off - s = (s : ℤ) * ((lo : ℤ) - 1) + off by ring] at this
        simpa using this
      · have hlt : lo < k := by omega
        rw [sum_Ico_succ_top hlt.le, ← ih (by omega)]
        have := GsumZ_step s ((s : ℤ) * (k : ℤ) + off) hs
        rw [show (s : ℤ) * (k : ℤ) + off - s = (s : ℤ) * ((k : ℤ) - 1) + off by ring] at this
        push_cast at *; rw [add_sub_cancel_right]; linarith

theorem dprogF_eq_sum (s : ℕ) (off : ℤ) (lo hi : ℕ) (hs : 0 < s) :
    dprogF s off lo hi = ∑ w ∈ Ico lo hi, Fz (off - (s : ℤ) * (w : ℤ)) := by
  unfold dprogF
  by_cases h : hi ≤ lo
  · simp [h]
  · rw [ite_eq_right h]
    induction hi with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = lo
      · rw [hk]
        simp only [Nat.Ico_succ_singleton, sum_singleton]
        have := FsumZ_step s (off - (s : ℤ) * (lo : ℤ)) hs
        rw [show off - (s : ℤ) * (lo : ℤ) - s =
          off - (s : ℤ) * ((lo + 1 : ℕ) : ℤ) by push_cast; ring] at this
        exact this
      · have hlt : lo < k := by omega
        rw [sum_Ico_succ_top hlt.le, ← ih (by omega)]
        have := FsumZ_step s (off - (s : ℤ) * (k : ℤ)) hs
        rw [show off - (s : ℤ) * (k : ℤ) - s =
          off - (s : ℤ) * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this
        linarith

theorem dwprogF_eq_sum (s : ℕ) (off : ℤ) (lo hi : ℕ) (hs : 0 < s) :
    dwprogF s off lo hi = ∑ w ∈ Ico lo hi, ((hi - w : ℕ) : ℤ) * Fz (off - (s : ℤ) * (w : ℤ)) := by
  unfold dwprogF
  by_cases h : hi ≤ lo
  · simp [h]
  · rw [ite_eq_right h]
    have hstep : ∀ (n : ℤ) (m : ℕ),
        (m : ℤ) * FsumZ s n - FwsumZi s n + FwsumZi s (n - (s : ℤ) * (m : ℤ)) =
          ∑ j ∈ range m, ((m - j : ℕ) : ℤ) * Fz (n - (s : ℤ) * (j : ℤ)) := by
      intro n m
      induction m generalizing n with
      | zero => simp
      | succ k ih =>
        have hf : FsumZ s n = Fz n + FsumZ s (n - s) := by
          linarith [FsumZ_step s n hs]
        have hwf : FwsumZi s n = FwsumZi s (n - s) + FsumZ s (n - s) := by
          by_cases hn : n ≤ 0
          · simp [FwsumZi, FsumZ, hn, show n - s ≤ 0 by omega]
          · simp only [FwsumZi, ite_eq_right hn]
            rw [FwsumZ_eq_sum s n.toNat hs]
            have hnn : 0 ≤ n := by omega
            by_cases hlt_s : n < s
            · rw [ite_eq_left (by omega : n - s ≤ 0), FsumZ, ite_eq_left (by omega : n - s ≤ 0),
                Nat.div_eq_of_lt ((Int.toNat_lt hnn).mpr hlt_s)]
              simp
            · by_cases heq_s : n = s
              · rw [ite_eq_left (by omega : n - s ≤ 0), FsumZ, ite_eq_left (by omega : n - s ≤ 0),
                  show n.toNat = s by omega, Nat.div_self hs, sum_range_succ, sum_range_one]
                simp [F, Fnum, poly3]
              · have hle : ¬ (n - s ≤ 0) := by omega
                rw [ite_eq_right hle, FsumZ, ite_eq_right hle,
                  show (n - s).toNat = n.toNat - s by omega,
                  FwsumZ_eq_sum s (n.toNat - s) hs, Fsum_eq_sum s (n.toNat - s) hs]
                have hd : n.toNat / s = (n.toNat - s) / s + 1 := by
                  conv_lhs => rw [show n.toNat = (n.toNat - s) + s by omega]
                  exact Nat.add_div_right _ hs
                rw [hd, sum_range_succ']
                simp only [Nat.cast_zero, zero_mul, add_zero]
                push_cast
                rw [← sum_add_distrib]
                refine sum_congr rfl fun j _ => ?_
                have hsub : n.toNat - s * (j + 1) = n.toNat - s - s * j := by ring_nf; omega
                rw [hsub]; ring
        have heq_n : n - (s : ℤ) * ((k + 1 : ℕ) : ℤ) = (n - s) - (s : ℤ) * (k : ℤ) := by
          push_cast; ring
        rw [heq_n, sum_range_succ']
        have hsum := ih (n - s)
        have hshift : ∑ j ∈ range k,
            ((k + 1 - (j + 1) : ℕ) : ℤ) * Fz (n - (s : ℤ) * ((j + 1 : ℕ) : ℤ)) =
            ∑ j ∈ range k, ((k - j : ℕ) : ℤ) * Fz ((n - s) - (s : ℤ) * (j : ℤ)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [show k + 1 - (j + 1) = k - j by omega,
            show n - (s : ℤ) * ((j + 1 : ℕ) : ℤ) = (n - s) - (s : ℤ) * (j : ℤ) by push_cast; ring]
        rw [hshift, ← hsum, hf, hwf]
        simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero]
        push_cast; ring
    have hmain := hstep (off - (s : ℤ) * (lo : ℤ)) (hi - lo)
    dsimp only
    rw [hmain]
    refine sum_bij (fun j _ => lo + j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_range, mem_Ico] at hj ⊢; omega
    · intro j1 _ j2 _ he; omega
    · intro w hw; simp only [mem_Ico] at hw
      exact ⟨w - lo, mem_range.mpr (by omega), by omega⟩
    · intro j hj; simp only [mem_range] at hj
      congr 1
      · congr 1; omega
      · congr 1; push_cast; ring

#print axioms sumLayers_add
#print axioms progF_eq_sum
#print axioms progH_eq_sum
#print axioms progG_eq_sum
#print axioms dprogF_eq_sum
#print axioms dwprogF_eq_sum
end ProximityGap.TiltedHilbertEval
