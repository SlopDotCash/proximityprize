/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertEval

/-! # Exact O(1) 2D Faulhaber summation for order-three tilted Taylor-Hilbert bounds

Proves universal O(1) identities summing affine-indexed evaluations of `F`, `P`, `H`, `G`,
their Faulhaber stride sums (`Fsum`, `Hsum`, `Gsum`), and weighted stride sums (`FwsumZ`)
over arbitrary intervals `Ico t0 t1`, weighted by an affine factor `wt0 + wt1 * t`.
-/
set_option autoImplicit false
namespace ProximityGap.TiltedHilbertSum2D
open Finset ProximityGap.TiltedHilbertQuasi ProximityGap.TiltedHilbertEval

/-- Exact `ℤ`-valued Faulhaber sums `∑_{k < m} k^d` for `d = 0..6`. -/
def sumPowZ (d : ℕ) (m : ℕ) : ℤ :=
  let n : ℤ := m
  match d with
  | 0 => n
  | 1 => n * (n - 1) / 2
  | 2 => n * (n - 1) * (2 * n - 1) / 6
  | 3 => let t := n * (n - 1) / 2; t * t
  | 4 => n * (n - 1) * (2 * n - 1) * (3 * n * n - 3 * n - 1) / 30
  | 5 => let t := n * (n - 1); t * t * (2 * n * n - 2 * n - 1) / 12
  | 6 => n * (n - 1) * (2 * n - 1) * (3 * n ^ 4 - 6 * n ^ 3 + 3 * n + 1) / 42
  | _ => 0

private theorem ediv_eq_of_mul_eq {a b c : ℤ} (hb : 0 < b) (h : b * c = a) : a / b = c := by
  have := Int.mul_ediv_cancel_left c hb.ne'
  rw [← h, this]

theorem sumPowZ_eq (d m : ℕ) (hd : d ≤ 6) :
    sumPowZ d m = ∑ k ∈ range m, (k : ℤ) ^ d := by
  interval_cases d
  · simp [sumPowZ]
  · unfold sumPowZ; dsimp only
    apply ediv_eq_of_mul_eq (by decide : (0 : ℤ) < 2)
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  · unfold sumPowZ; dsimp only
    apply ediv_eq_of_mul_eq (by decide : (0 : ℤ) < 6)
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  · unfold sumPowZ; dsimp only
    have h2 : 2 * ((m : ℤ) * ((m : ℤ) - 1) / 2) = (m : ℤ) * ((m : ℤ) - 1) := by
      apply Int.mul_ediv_cancel'
      have : 2 * ∑ k ∈ range m, (k : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
        induction m with
        | zero => simp
        | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
      exact ⟨∑ k ∈ range m, (k : ℤ), this.symm⟩
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    have hsq : ∀ x : ℤ, 4 * (x * x) = (2 * x) * (2 * x) := fun x => by ring
    change 4 * (((m : ℤ) * ((m : ℤ) - 1) / 2) * ((m : ℤ) * ((m : ℤ) - 1) / 2)) = _
    rw [hsq, h2]; clear h2
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ← ih]; push_cast; ring
  · unfold sumPowZ; dsimp only
    apply ediv_eq_of_mul_eq (by decide : (0 : ℤ) < 30)
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  · unfold sumPowZ; dsimp only
    apply ediv_eq_of_mul_eq (by decide : (0 : ℤ) < 12)
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  · unfold sumPowZ; dsimp only
    apply ediv_eq_of_mul_eq (by decide : (0 : ℤ) < 42)
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- Dense `List ℤ` univariate polynomial arithmetic for degree ≤ 6. -/
def evalPoly (p : List ℤ) (x : ℤ) : ℤ :=
  match p with
  | [] => 0
  | c :: cs => c + x * evalPoly cs x

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (s : ℤ) (p : List ℤ) : List ℤ := p.map (s * ·)

def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyCompLin (p : List ℤ) (a b : ℤ) : List ℤ :=
  match p with
  | [] => []
  | [c] => [c]
  | c :: cs => polyAdd [c] (polyMul [a, b] (polyCompLin cs a b))

def sumPolyDegAux (p : List ℤ) (d : ℕ) (cnt : ℕ) : ℤ :=
  match p with
  | [] => 0
  | c :: cs => (if c = 0 then 0 else c * sumPowZ d cnt) + sumPolyDegAux cs (d + 1) cnt

def sumPolyDeg (p : List ℤ) (cnt : ℕ) : ℤ := sumPolyDegAux p 0 cnt

theorem evalPoly_polyAdd (p q : List ℤ) (x : ℤ) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly]
    | cons b q => simp only [polyAdd, evalPoly, ih]; ring

theorem evalPoly_polyScale (s : ℤ) (p : List ℤ) (x : ℤ) :
    evalPoly (polyScale s p) x = s * evalPoly p x := by
  induction p with
  | nil => simp [polyScale, evalPoly]
  | cons a p ih => simp only [polyScale, List.map_cons, evalPoly] at ih ⊢; rw [ih]; ring

theorem evalPoly_polyMul (p q : List ℤ) (x : ℤ) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [polyMul, evalPoly]
    | cons b q =>
      simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly, ih]; ring

theorem evalPoly_polyCompLin (p : List ℤ) (a b x : ℤ) :
    evalPoly (polyCompLin p a b) x = evalPoly p (a + b * x) := by
  induction p with
  | nil => simp [polyCompLin, evalPoly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [polyCompLin, evalPoly]
    | cons d ds =>
      simp only [polyCompLin, evalPoly_polyAdd, evalPoly_polyMul, evalPoly, ih]; ring

theorem sumPolyDegAux_eq (p : List ℤ) (d cnt : ℕ) (hd : d + p.length ≤ 7) :
    sumPolyDegAux p d cnt = ∑ q ∈ range cnt, (q : ℤ) ^ d * evalPoly p (q : ℤ) := by
  induction p generalizing d with
  | nil => simp [sumPolyDegAux, evalPoly]
  | cons c cs ih =>
    simp only [List.length_cons] at hd
    simp only [sumPolyDegAux, evalPoly]
    rw [ih (d + 1) (by omega)]
    have hc : (if c = 0 then (0 : ℤ) else c * sumPowZ d cnt) =
        c * ∑ q ∈ range cnt, (q : ℤ) ^ d := by
      split_ifs with hz
      · subst hz; simp
      · rw [sumPowZ_eq d cnt (by omega)]
    rw [hc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [pow_succ]; ring

theorem sumPolyDeg_eq (p : List ℤ) (cnt : ℕ) (hp : p.length ≤ 7) :
    sumPolyDeg p cnt = ∑ q ∈ range cnt, evalPoly p (q : ℤ) := by
  simpa only [sumPolyDeg, pow_zero, one_mul] using sumPolyDegAux_eq p 0 cnt (by omega)

/-- `60 * ∑_{k < m} k^d` as exact integer polynomials for `d = 0..4`. -/
def faulhaberPoly : ℕ → List ℤ
  | 0 => [0, 60]
  | 1 => [0, -30, 30]
  | 2 => [0, 10, -30, 20]
  | 3 => [0, 0, 15, -30, 15]
  | 4 => [0, -2, 0, 20, -30, 12]
  | _ => []

theorem faulhaberPoly_eq (d m : ℕ) (hd : d ≤ 4) :
    evalPoly (faulhaberPoly d) (m : ℤ) = 60 * ∑ k ∈ range m, (k : ℤ) ^ d := by
  interval_cases d
  · simp [faulhaberPoly, evalPoly]; ring
  · have h := sumPowZ_eq 1 m (by decide)
    rw [← h]; unfold sumPowZ; dsimp only
    have h2 : 2 * ((m : ℤ) * ((m : ℤ) - 1) / 2) = (m : ℤ) * ((m : ℤ) - 1) := by
      apply Int.mul_ediv_cancel'
      exact ⟨∑ k ∈ range m, (k : ℤ), by
        clear h; induction m with
        | zero => simp
        | succ k ih => rw [sum_range_succ, mul_add, ← ih]; push_cast; ring⟩
    simp only [faulhaberPoly, evalPoly]; linarith
  · have h := sumPowZ_eq 2 m (by decide)
    rw [← h]; unfold sumPowZ; dsimp only
    have h6 : 6 * ((m : ℤ) * ((m : ℤ) - 1) * (2 * m - 1) / 6) =
        (m : ℤ) * ((m : ℤ) - 1) * (2 * m - 1) := by
      apply Int.mul_ediv_cancel'
      exact ⟨∑ k ∈ range m, (k : ℤ) ^ 2, by
        clear h; induction m with
        | zero => simp
        | succ k ih => rw [sum_range_succ, mul_add, ← ih]; push_cast; ring⟩
    simp only [faulhaberPoly, evalPoly]; linarith
  · have h := sumPowZ_eq 3 m (by decide)
    rw [← h]; unfold sumPowZ; dsimp only
    have h2 : 2 * ((m : ℤ) * ((m : ℤ) - 1) / 2) = (m : ℤ) * ((m : ℤ) - 1) := by
      apply Int.mul_ediv_cancel'
      exact ⟨∑ k ∈ range m, (k : ℤ), by
        clear h; induction m with
        | zero => simp
        | succ k ih => rw [sum_range_succ, mul_add, ← ih]; push_cast; ring⟩
    have h4 : 4 * (((m : ℤ) * ((m : ℤ) - 1) / 2) * ((m : ℤ) * ((m : ℤ) - 1) / 2)) =
        ((m : ℤ) * ((m : ℤ) - 1)) * ((m : ℤ) * ((m : ℤ) - 1)) := by
      calc _ = (2 * ((m : ℤ) * ((m : ℤ) - 1) / 2)) * (2 * ((m : ℤ) * ((m : ℤ) - 1) / 2)) := by ring
      _ = _ := by rw [h2]
    simp only [faulhaberPoly, evalPoly]; linarith
  · have h := sumPowZ_eq 4 m (by decide)
    rw [← h]; unfold sumPowZ; dsimp only
    have h30 : 30 * ((m : ℤ) * ((m : ℤ) - 1) * (2 * m - 1) * (3 * m * m - 3 * m - 1) / 30) =
        (m : ℤ) * ((m : ℤ) - 1) * (2 * m - 1) * (3 * m * m - 3 * m - 1) := by
      apply Int.mul_ediv_cancel'
      exact ⟨∑ k ∈ range m, (k : ℤ) ^ 4, by
        clear h; induction m with
        | zero => simp
        | succ k ih => rw [sum_range_succ, mul_add, ← ih]; push_cast; ring⟩
    simp only [faulhaberPoly, evalPoly]; linarith

/-- Length upper bounds for our dense polynomial ops. -/
theorem length_polyAdd (p q : List ℤ) : (polyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q => simp only [polyAdd, List.length_cons]; have := ih q; omega

theorem length_polyScale (s : ℤ) (p : List ℤ) : (polyScale s p).length = p.length := by
  simp [polyScale]

theorem length_polyMul_tight (p q : List ℤ) (hq : 0 < q.length) :
    (polyMul p q).length ≤ p.length + q.length - 1 := by
  induction p with
  | nil => simp [polyMul]
  | cons a p ih =>
    cases q with
    | nil => simp at hq
    | cons b q =>
      cases p with
      | nil =>
        change (polyAdd (polyScale a (b :: q)) [0]).length ≤ (a :: []).length + (b :: q).length - 1
        have h1 := length_polyAdd (polyScale a (b :: q)) [0]
        rw [length_polyScale] at h1; simp only [List.length_cons, List.length_nil] at h1 ⊢; omega
      | cons c p =>
        change (polyAdd (polyScale a (b :: q)) (0 :: polyMul (c :: p) (b :: q))).length ≤ _
        have h1 := length_polyAdd (polyScale a (b :: q)) (0 :: polyMul (c :: p) (b :: q))
        rw [length_polyScale, List.length_cons] at h1
        simp only [List.length_cons] at h1 ih ⊢; omega

theorem length_polyCompLin_le (p : List ℤ) (a b : ℤ) : (polyCompLin p a b).length ≤ p.length := by
  induction p with
  | nil => simp [polyCompLin]
  | cons c cs ih =>
    cases cs with
    | nil => simp [polyCompLin]
    | cons d ds =>
      change (polyAdd [c] (polyMul [a, b] (polyCompLin (d :: ds) a b))).length ≤ _
      have h1 := length_polyAdd [c] (polyMul [a, b] (polyCompLin (d :: ds) a b))
      have hpos : 0 < (polyCompLin (d :: ds) a b).length := by
        cases ds with
        | nil => simp [polyCompLin]
        | cons e es =>
          change 0 < (polyAdd [d] (polyMul [a, b] (polyCompLin (e :: es) a b))).length
          cases polyMul [a, b] (polyCompLin (e :: es) a b) <;> simp [polyAdd]
      have h2 := length_polyMul_tight [a, b] (polyCompLin (d :: ds) a b) hpos
      simp only [List.length_cons, List.length_nil] at h1 h2 ih ⊢; omega

/-- Quasipolynomial table wrapper for `F`, `P`, `H`, `G`. -/
def Fpoly (r : ℕ) : List ℤ := let c := Fcoeffs r; [c.1, c.2.1, c.2.2.1, c.2.2.2]
def Hpoly (r : ℕ) : List ℤ := let c := Hcoeffs r; [c.1, c.2.1, c.2.2.1, c.2.2.2]
def Gpoly (r : ℕ) : List ℤ := let c := Gcoeffs r; [c.1, c.2.1, c.2.2.1, c.2.2.2]
def Ppoly : ℕ → List ℤ
  | 0 => [0, 0, 8, 24, 18]
  | 1 => [0, 5, 23, 36, 18]
  | 2 => [2, 16, 44, 48, 18]
  | 3 => [6, 35, 71, 60, 18]
  | 4 => [14, 64, 104, 72, 18]
  | _ => [28, 105, 143, 84, 18]

theorem Fz_eq_eval (n : ℕ) (hn : 0 < n) :
    (2 : ℤ) * Fz n = evalPoly (Fpoly (n % 6)) (n / 6 : ℕ) := by
  have h1 : (2 : ℤ) * Fz n = (Fnum n : ℤ) := by
    simp only [Fz, ite_eq_right (by omega : ¬ ((n : ℤ) ≤ 0)), Int.toNat_natCast]
    exact_mod_cast Nat.mul_div_cancel' (Fnum_even n)
  rw [h1, Fnum_eq_Fcoeffs]; unfold Fpoly poly3; simp only [evalPoly]; push_cast; ring

theorem Hz_eq_eval (n : ℕ) (hn : 0 < n) :
    (6 : ℤ) * Hz n = evalPoly (Hpoly (n % 2)) (n / 2 : ℕ) := by
  have h1 : (6 : ℤ) * Hz n = (Hnum n : ℤ) := by
    simp only [Hz, ite_eq_right (by omega : ¬ ((n : ℤ) ≤ 0)), Int.toNat_natCast]
    exact_mod_cast Nat.mul_div_cancel' (Hnum_dvd n)
  rw [h1, Hnum_eq_Hcoeffs]; unfold Hpoly poly3; simp only [evalPoly]; push_cast; ring

theorem Gz_eq_eval (n : ℕ) (hn : 0 < n) :
    (1 : ℤ) * Gz n = evalPoly (Gpoly (n % 24)) (n / 24 : ℕ) := by
  simp only [one_mul, Gz, ite_eq_right (by omega : ¬ ((n : ℤ) ≤ 0)), Int.toNat_natCast]
  unfold G Gpoly poly3; simp only [evalPoly]; push_cast; ring

theorem Pz_eq_eval (n : ℕ) (hn : 0 < n) :
    (2 : ℤ) * Pz n = evalPoly (Ppoly (n % 6)) (n / 6 : ℕ) := by
  have h1 : (2 : ℤ) * Pz n = (Pnum n : ℤ) := by
    simp only [Pz, ite_eq_right (by omega : ¬ ((n : ℤ) ≤ 0)), Int.toNat_natCast]
    exact_mod_cast Nat.mul_div_cancel' (Pnum_even n)
  rw [h1]; have hm : n % 6 < 6 := Nat.mod_lt n (by decide)
  unfold Pnum Ppoly; interval_cases n % 6 <;> (simp only [evalPoly]; push_cast; ring)

/-- Universal O(1) sum `∑_{t ∈ [t0, t1)} (wt0 + wt1 * t) * f(a0 + a1 * t)`. -/
def sumQpLinAux (polys : ℕ → List ℤ) (den : ℤ) (per : ℕ)
    (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) : ℤ :=
  if t1 ≤ t0 then 0
  else if a1 = 0 then
    if a0 ≤ 0 then 0
    else
      let q := a0.toNat / per
      let r := a0.toNat % per
      let m := t1 - t0
      (evalPoly (polys r) q * ((wt0 + wt1 * t0) * m + wt1 * sumPowZ 1 m)) / den
  else
    let lo := if a0 + a1 * t0 ≤ 0 then max t0 (((-a0) / a1 + 1).toNat) else t0
    if t1 ≤ lo then 0
    else
      let tot := ∑ r ∈ range (min per (t1 - lo)),
        let ts := lo + r
        let cnt := (t1 - 1 - ts) / per + 1
        let ns := (a0 + a1 * ts).toNat
        let fp := polyCompLin (polys (ns % per)) (ns / per) a1
        let wp : List ℤ := [wt0 + wt1 * ts, wt1 * per]
        sumPolyDeg (polyMul fp wp) cnt
      tot / den

def sumQpLin (polys : ℕ → List ℤ) (den : ℤ) (per : ℕ)
    (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) : ℤ :=
  if a1 < 0 then
    sumQpLinAux polys den per (a0 + a1 * (t1 - 1 : ℤ)) (-a1) 0 (t1 - t0)
      (wt0 + wt1 * (t1 - 1 : ℤ)) (-wt1)
  else
    sumQpLinAux polys den per a0 a1 t0 t1 wt0 wt1

/-- Universal O(1) sum `∑_{t ∈ [t0, t1)} (wt0 + wt1 * t) * strideSum(s, a0 + a1 * t)`
(and weighted stride sum when `wsum = true`). -/
def sumStrideLinAux (polys : ℕ → List ℤ) (den : ℤ) (per s : ℕ)
    (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (wsum : Bool) : ℤ :=
  if t1 ≤ t0 then 0
  else if a1 = 0 then
    if a0 ≤ 0 then 0
    else
      let g := Nat.gcd per s
      let step := per / g
      let dq := (s * step) / per
      let n := a0.toNat
      let qmax := n / s
      let tot := ∑ r ∈ range (min step (qmax + 1)),
        let cnt := (qmax - r) / step + 1
        let base := n - s * r
        let ac : ℤ := (base / per - dq * (cnt - 1) : ℕ)
        let p := polys (base % per)
        let c0 := p.getD 0 0; let c1 := p.getD 1 0; let c2 := p.getD 2 0; let c3 := p.getD 3 0
        let A0 := c0 + c1 * ac + c2 * ac ^ 2 + c3 * ac ^ 3
        let A1 := c1 * dq + 2 * c2 * ac * dq + 3 * c3 * ac ^ 2 * dq
        let A2 := c2 * dq ^ 2 + 3 * c3 * ac * dq ^ 2
        let A3 := c3 * dq ^ 3
        if wsum then
          let j0 : ℤ := (r + step * (cnt - 1) : ℕ)
          j0 * (A0 * sumPowZ 0 cnt + A1 * sumPowZ 1 cnt + A2 * sumPowZ 2 cnt + A3 * sumPowZ 3 cnt)
            - (step : ℤ) * (A0 * sumPowZ 1 cnt + A1 * sumPowZ 2 cnt + A2 * sumPowZ 3 cnt
              + A3 * sumPowZ 4 cnt)
        else
          A0 * sumPowZ 0 cnt + A1 * sumPowZ 1 cnt + A2 * sumPowZ 2 cnt + A3 * sumPowZ 3 cnt
      let m := t1 - t0
      ((tot / den) * ((wt0 + wt1 * t0) * m + wt1 * sumPowZ 1 m))
  else
    let lo0 := if a0 + a1 * t0 ≤ 0 then max t0 (((-a0) / a1 + 1).toNat) else t0
    if t1 ≤ lo0 then 0
    else
      let g := Nat.gcd per s
      let step := per / g
      let dq := (s * step) / per
      let Pt := s * step
      let tot60 := ∑ r ∈ range step,
        let sr : ℤ := (s * r : ℕ)
        let lo := if a0 + a1 * lo0 < sr then max lo0 (((sr - a0 + a1 - 1) / a1).toNat) else lo0
        if t1 ≤ lo then 0
        else
          ∑ rt ∈ range (min Pt (t1 - lo)),
            let ts := lo + rt
            let m := (t1 - 1 - ts) / Pt + 1
            let ns := (a0 + a1 * ts).toNat
            let qmax0 := ns / s
            let cnt0 : ℤ := ((qmax0 - r) / step + 1 : ℕ)
            let base0 := ns - s * r
            let ac : ℤ := (base0 / per - dq * (cnt0.toNat - 1) : ℕ)
            let p := polys (base0 % per)
            let c0 := p.getD 0 0; let c1 := p.getD 1 0; let c2 := p.getD 2 0; let c3 := p.getD 3 0
            let A0 := c0 + c1 * ac + c2 * ac ^ 2 + c3 * ac ^ 3
            let A1 := c1 * dq + 2 * c2 * ac * dq + 3 * c3 * ac ^ 2 * dq
            let A2 := c2 * dq ^ 2 + 3 * c3 * ac * dq ^ 2
            let A3 := c3 * dq ^ 3
            let pA := polyAdd (polyAdd (polyScale A0 (faulhaberPoly 0))
                                       (polyScale A1 (faulhaberPoly 1)))
                              (polyAdd (polyScale A2 (faulhaberPoly 2))
                                       (polyScale A3 (faulhaberPoly 3)))
            let pq := if wsum then
                let pB := polyAdd (polyAdd (polyScale A0 (faulhaberPoly 1))
                                           (polyScale A1 (faulhaberPoly 2)))
                                  (polyAdd (polyScale A2 (faulhaberPoly 3))
                                           (polyScale A3 (faulhaberPoly 4)))
                let jp : List ℤ := [(r : ℤ) + (step : ℤ) * (cnt0 - 1), (step : ℤ) * a1]
                polyAdd (polyMul jp (polyCompLin pA cnt0 a1))
                        (polyScale (-(step : ℤ)) (polyCompLin pB cnt0 a1))
              else
                polyCompLin pA cnt0 a1
            let wp : List ℤ := [wt0 + wt1 * ts, wt1 * Pt]
            sumPolyDeg (polyMul pq wp) m
      tot60 / (60 * den)

def sumStrideLin (polys : ℕ → List ℤ) (den : ℤ) (per s : ℕ)
    (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (wsum : Bool := false) : ℤ :=
  if a1 < 0 then
    sumStrideLinAux polys den per s (a0 + a1 * (t1 - 1 : ℤ)) (-a1) 0 (t1 - t0)
      (wt0 + wt1 * (t1 - 1 : ℤ)) (-wt1) wsum
  else
    sumStrideLinAux polys den per s a0 a1 t0 t1 wt0 wt1 wsum

#print axioms sumPowZ_eq
#print axioms sumPolyDeg_eq
#print axioms faulhaberPoly_eq
#print axioms Fz_eq_eval
#print axioms Hz_eq_eval
#print axioms Gz_eq_eval
#print axioms Pz_eq_eval
end ProximityGap.TiltedHilbertSum2D
