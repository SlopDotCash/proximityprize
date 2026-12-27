/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertEval
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Exact scaled-integer Euler-Maclaurin polynomial bounds for tilted Hilbert slices

Replaces quasipolynomial period sums by single degree-4/5 pure integer polynomials scaled by
`D = 6912000`, proving exact sandwich bounds on `Fz`, `Hz`, `Gz`, `Pz`, `FsumZ`, `HsumZ`,
`GsumZ`, and `FwsumZi` with zero `List ℤ` arithmetic and zero period splitting.
-/
set_option autoImplicit false
namespace ProximityGap.TiltedHilbertEM
open Finset ProximityGap.TiltedHilbertQuasi ProximityGap.TiltedHilbertEval

def D : ℤ := 6912000
abbrev Q5 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

@[inline] def evalQ5 (q : Q5) (x : ℤ) : ℤ :=
  q.1 + x * (q.2.1 + x * (q.2.2.1 + x * (q.2.2.2.1 + x * (q.2.2.2.2.1 + x * q.2.2.2.2.2))))

def qFlo : Q5 := (0, 2880000, 1440000, 192000, 0, 0)
def qFhi : Q5 := (2400000, 2880000, 1440000, 192000, 0, 0)
def qHlo : Q5 := (0, 2880000, 2592000, 576000, 0, 0)
def qHhi : Q5 := (864000, 2880000, 2592000, 576000, 0, 0)
def qGlo : Q5 := (0, 1332000, 252000, 12000, 0, 0)
def qGhi : Q5 := (4884000, 1764000, 252000, 12000, 0, 0)
def qPlo : Q5 := (0, -1200000, 768000, 384000, 48000, 0)
def qPhi : Q5 := (0, 1200000, 768000, 384000, 48000, 0)

def qFsumLo : ℕ → Q5
  | 2 => (0, 1920000, 1536000, 336000, 24000, 0)
  | 3 => (0, 2160000, 1344000, 256000, 16000, 0)
  | 4 => (0, 2400000, 1272000, 216000, 12000, 0)
  | 5 => (0, 2640000, 1248000, 192000, 9600, 0)
  | 8 => (-294000, 3360000, 1284000, 156000, 6000, 0)
  | _ => (0, 0, 0, 0, 0, 0)

def qFsumHi : ℕ → Q5
  | 2 => (1896000, 3120000, 1536000, 336000, 24000, 0)
  | 3 => (2336000, 2960000, 1344000, 256000, 16000, 0)
  | 4 => (2448000, 3000000, 1272000, 216000, 12000, 0)
  | 5 => (2630400, 3120000, 1248000, 192000, 9600, 0)
  | 8 => (3336000, 3660000, 1284000, 156000, 6000, 0)
  | _ => (0, 0, 0, 0, 0, 0)

def qHsumLo : ℕ → Q5
  | 1 => (0, 1872000, 2880000, 1152000, 144000, 0)
  | 2 => (0, 2304000, 2304000, 720000, 72000, 0)
  | 3 => (0, 2736000, 2208000, 576000, 48000, 0)
  | _ => (0, 0, 0, 0, 0, 0)

def qHsumHi : ℕ → Q5
  | 1 => (0, 2736000, 2880000, 1152000, 144000, 0)
  | 2 => (1080000, 2736000, 2304000, 720000, 72000, 0)
  | 3 => (1344000, 3024000, 2208000, 576000, 48000, 0)
  | _ => (0, 0, 0, 0, 0, 0)

def qGsumLo : ℕ → Q5
  | 2 => (0, 750000, 465000, 48000, 1500, 0)
  | 4 => (0, 834000, 304500, 27000, 750, 0)
  | 10 => (0, 1086000, 222600, 14400, 300, 0)
  | 12 => (0, 1170000, 217500, 13000, 250, 0)
  | _ => (0, 0, 0, 0, 0, 0)

def qGsumHi : ℕ → Q5
  | 2 => (2881500, 3408000, 573000, 48000, 1500, 0)
  | 4 => (4254750, 2271000, 358500, 27000, 750, 0)
  | 10 => (4862700, 1790400, 244200, 14400, 300, 0)
  | 12 => (4904000, 1793000, 235500, 13000, 250, 0)
  | _ => (0, 0, 0, 0, 0, 0)

def qFwLo : ℕ → Q5
  | 2 => (-210000, -1054400, -420000, 104000, 30000, 2400)
  | 5 => (-78336, -560000, -168000, 3200, 4800, 384)
  | 8 => (0, -257150, -138750, -8500, 1875, 150)
  | _ => (0, 0, 0, 0, 0, 0)

def qFwHi : ℕ → Q5
  | 2 => (90000, 493600, 480000, 104000, 30000, 2400)
  | 5 => (567552, 206080, -24000, 3200, 4800, 384)
  | 8 => (1440000, 346600, -82500, -8500, 1875, 150)
  | _ => (0, 0, 0, 0, 0, 0)

private def em3Rem (c0 c1 c2 c3 s a : ℤ) : ℤ :=
  -(12 * c0 * a + 6 * c1 * a ^ 2 + 4 * c2 * a ^ 3 + 3 * c3 * a ^ 4
    - 6 * s * (c0 + c1 * a + c2 * a ^ 2 + c3 * a ^ 3)
    + s ^ 2 * (c1 + 2 * c2 * a + 3 * c3 * a ^ 2))

private def em3Main (c0 c1 c2 c3 s n : ℤ) : ℤ :=
  12 * c0 * n + 6 * c1 * n ^ 2 + 4 * c2 * n ^ 3 + 3 * c3 * n ^ 4
    + 6 * s * (c0 + c1 * n + c2 * n ^ 2 + c3 * n ^ 3)
    + s ^ 2 * (c1 + 2 * c2 * n + 3 * c3 * n ^ 2)

private def em4Rem (c0 c1 c2 c3 s a : ℤ) : ℤ :=
  -(360 * c0 * a ^ 2 + 240 * c1 * a ^ 3 + 180 * c2 * a ^ 4 + 144 * c3 * a ^ 5
    - 360 * s * (a * (c0 + c1 * a + c2 * a ^ 2 + c3 * a ^ 3))
    + 60 * s ^ 2 * (c0 + 2 * c1 * a + 3 * c2 * a ^ 2 + 4 * c3 * a ^ 3)
    - s ^ 4 * (6 * c2 + 24 * c3 * a))

private def em4Main (c0 c1 c2 c3 s n : ℤ) : ℤ :=
  360 * c0 * n ^ 2 + 240 * c1 * n ^ 3 + 180 * c2 * n ^ 4 + 144 * c3 * n ^ 5
    + 360 * s * (n * (c0 + c1 * n + c2 * n ^ 2 + c3 * n ^ 3))
    + 60 * s ^ 2 * (c0 + 2 * c1 * n + 3 * c2 * n ^ 2 + 4 * c3 * n ^ 3)
    - s ^ 4 * (6 * c2 + 24 * c3 * n)

theorem em3_step (c0 c1 c2 c3 s a : ℤ) (m : ℕ) :
    12 * s * ∑ k ∈ range m,
        (c0 + c1 * (a + s * k) + c2 * (a + s * k) ^ 2 + c3 * (a + s * k) ^ 3) =
      em3Main c0 c1 c2 c3 s (a + s * (m - 1 : ℤ)) + em3Rem c0 c1 c2 c3 s a := by
  induction m with
  | zero => simp [em3Main, em3Rem]; ring
  | succ k ih =>
    rw [sum_range_succ, mul_add]
    cases k with
    | zero => simp [em3Main, em3Rem]; ring
    | succ k' => rw [ih]; simp only [em3Main, em3Rem]; push_cast; ring

theorem em4_step (c0 c1 c2 c3 s a : ℤ) (m : ℕ) :
    720 * s * ∑ k ∈ range m,
        (a + s * k) * (c0 + c1 * (a + s * k) + c2 * (a + s * k) ^ 2 + c3 * (a + s * k) ^ 3) =
      em4Main c0 c1 c2 c3 s (a + s * (m - 1 : ℤ)) + em4Rem c0 c1 c2 c3 s a := by
  induction m with
  | zero => simp [em4Main, em4Rem]; ring
  | succ k ih =>
    rw [sum_range_succ, mul_add]
    cases k with
    | zero => simp [em4Main, em4Rem]; ring
    | succ k' => rw [ih]; simp only [em4Main, em4Rem]; push_cast; ring

private theorem sum_rev_stride (f : ℤ → ℤ) (s n : ℕ) (hn : 0 < n) :
    ∑ j ∈ range ((n - 1) / s + 1), f ((n : ℤ) - (s : ℤ) * (j : ℤ)) =
      ∑ k ∈ range ((n - 1) / s + 1), f ((((n - 1) % s + 1 : ℕ) : ℤ) + (s : ℤ) * (k : ℤ)) := by
  let a : ℕ := (n - 1) % s + 1
  let m : ℕ := (n - 1) / s + 1
  have hm : m - 1 = (n - 1) / s := Nat.add_sub_cancel _ 1
  have hn1 : a + s * (m - 1) = n := by
    have hd := Nat.div_add_mod (n - 1) s; dsimp only [a]; rw [hm]; omega
  have ha_eq : (n : ℤ) - (s : ℤ) * ((m - 1 : ℕ) : ℤ) = (a : ℤ) := by
    have : (a : ℤ) + (s : ℤ) * ((m - 1 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hn1
    linarith
  refine sum_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_range, m] at hj ⊢; omega
  · intro j1 h1 j2 h2 he; simp only [mem_range] at h1 h2; omega
  · intro k hk; simp only [mem_range] at hk
    exact ⟨m - 1 - k, mem_range.mpr (by omega), by omega⟩
  · intro j hj; simp only [mem_range] at hj
    congr 1
    have hjz : ((m - 1 - j : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) - (j : ℤ) := by omega
    rw [hjz]; linarith [ha_eq]

private theorem sum_range_drop_zero {f : ℕ → ℤ} (hf0 : f 0 = 0) (s n : ℕ)
    (hs : 0 < s) (hn : 0 < n) :
    ∑ j ∈ range (n / s + 1), f (n - s * j) = ∑ j ∈ range ((n - 1) / s + 1), f (n - s * j) := by
  by_cases hd : s ∣ n
  · obtain ⟨q, rfl⟩ := hd
    have hq : 0 < q := Nat.pos_of_mul_pos_left hn
    have hsp : s * (q - 1) + s = s * q := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, show q - 1 + 1 = q by omega]
    rw [Nat.mul_div_right q hs, show (s * q - 1) / s = q - 1 by
      rw [show s * q - 1 = s * (q - 1) + (s - 1) by omega,
          Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega : s - 1 < s), add_zero]]
    rw [show q - 1 + 1 = q by omega, sum_range_succ, Nat.sub_self, hf0, add_zero]
  · congr 2
    have hdiv := Nat.div_add_mod n s; have hlt := Nat.mod_lt n hs
    have hne : n % s ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hsm : s * (n / s) + (n % s - 1) = n - 1 := by omega
    symm; rw [← hsm, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega : n % s - 1 < s), add_zero]

private theorem sum_range_drop_zero_w {f : ℕ → ℤ} (hf0 : f 0 = 0) (s n : ℕ)
    (hs : 0 < s) (hn : 0 < n) :
    ∑ j ∈ range (n / s + 1), (j : ℤ) * f (n - s * j) =
      ∑ j ∈ range ((n - 1) / s + 1), (j : ℤ) * f (n - s * j) := by
  by_cases hd : s ∣ n
  · obtain ⟨q, rfl⟩ := hd
    have hq : 0 < q := Nat.pos_of_mul_pos_left hn
    have hsp : s * (q - 1) + s = s * q := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, show q - 1 + 1 = q by omega]
    rw [Nat.mul_div_right q hs, show (s * q - 1) / s = q - 1 by
      rw [show s * q - 1 = s * (q - 1) + (s - 1) by omega,
          Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega : s - 1 < s), add_zero]]
    rw [show q - 1 + 1 = q by omega, sum_range_succ, Nat.sub_self, hf0, mul_zero, add_zero]
  · congr 2
    have hdiv := Nat.div_add_mod n s; have hlt := Nat.mod_lt n hs
    have hne : n % s ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hsm : s * (n / s) + (n % s - 1) = n - 1 := by omega
    symm; rw [← hsm, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega : n % s - 1 < s), add_zero]

private theorem em3_bounds_aux (f : ℕ → ℤ) (hf0 : f 0 = 0) (c0 c1 c2 c3 : ℤ)
    (s : ℕ) (hs : 0 < s) (gmin _gmax : ℤ) (qOut : Q5) (n : ℕ) (hn : 0 < n)
    (hlo : ∀ k : ℕ, c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3 ≤ D * f k)
    (hg : ∀ a : ℕ, 1 ≤ a → a ≤ s → gmin ≤ em3Rem c0 c1 c2 c3 s a)
    (hq : ∀ x : ℤ, 12 * (s : ℤ) * evalQ5 qOut x = em3Main c0 c1 c2 c3 s x + gmin) :
    evalQ5 qOut n ≤ D * ∑ j ∈ range (n / s + 1), f (n - s * j) := by
  rw [sum_range_drop_zero hf0 s n hs hn]
  let a : ℕ := (n - 1) % s + 1
  let m : ℕ := (n - 1) / s + 1
  have ha1 : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
  have ha2 : a ≤ s := by have := Nat.mod_lt (n - 1) hs; dsimp only [a]; omega
  have hend : (a : ℤ) + (s : ℤ) * ((m : ℤ) - 1) = (n : ℤ) := by
    have hd := Nat.div_add_mod (n - 1) s
    have h1 : a + s * ((n - 1) / s) = n := by dsimp only [a]; omega
    have h2 : (a : ℤ) + (s : ℤ) * (((n - 1) / s : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast h1
    dsimp only [m]; push_cast; linarith
  let p : ℤ → ℤ := fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3
  have h1 : ∑ j ∈ range m, p ((n : ℤ) - (s : ℤ) * j) ≤ D * ∑ j ∈ range m, f (n - s * j) := by
    rw [mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hle : s * j ≤ n :=
      (Nat.mul_le_mul_left s (by simp only [mem_range, m] at hj; omega : j ≤ (n - 1) / s)).trans
        ((Nat.mul_div_le (n - 1) s).trans (Nat.sub_le n 1))
    have := hlo (n - s * j)
    rwa [show ((n - s * j : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) * j by omega] at this
  have hrev : ∑ j ∈ range m, p ((n : ℤ) - (s : ℤ) * j) =
      ∑ k ∈ range m, p ((a : ℤ) + (s : ℤ) * k) := sum_rev_stride p s n hn
  have hst := em3_step c0 c1 c2 c3 s a m
  rw [hend] at hst
  have hgm := hg a ha1 ha2
  have hsz : (0 : ℤ) < 12 * (s : ℤ) := by omega
  nlinarith [hq n, h1, hrev, hst, hgm]

private theorem em3_upper_aux (f : ℕ → ℤ) (hf0 : f 0 = 0) (c0 c1 c2 c3 : ℤ)
    (s : ℕ) (hs : 0 < s) (gmax : ℤ) (qOut : Q5) (n : ℕ) (hn : 0 < n)
    (hhi : ∀ k : ℕ, D * f k ≤ c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3)
    (hg : ∀ a : ℕ, 1 ≤ a → a ≤ s → em3Rem c0 c1 c2 c3 s a ≤ gmax)
    (hq : ∀ x : ℤ, 12 * (s : ℤ) * evalQ5 qOut x = em3Main c0 c1 c2 c3 s x + gmax) :
    D * ∑ j ∈ range (n / s + 1), f (n - s * j) ≤ evalQ5 qOut n := by
  rw [sum_range_drop_zero hf0 s n hs hn]
  let a : ℕ := (n - 1) % s + 1
  let m : ℕ := (n - 1) / s + 1
  have ha1 : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
  have ha2 : a ≤ s := by have := Nat.mod_lt (n - 1) hs; dsimp only [a]; omega
  have hend : (a : ℤ) + (s : ℤ) * ((m : ℤ) - 1) = (n : ℤ) := by
    have hd := Nat.div_add_mod (n - 1) s
    have h1 : a + s * ((n - 1) / s) = n := by dsimp only [a]; omega
    have h2 : (a : ℤ) + (s : ℤ) * (((n - 1) / s : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast h1
    dsimp only [m]; push_cast; linarith
  let p : ℤ → ℤ := fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3
  have h1 : D * ∑ j ∈ range m, f (n - s * j) ≤ ∑ j ∈ range m, p ((n : ℤ) - (s : ℤ) * j) := by
    rw [mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hle : s * j ≤ n :=
      (Nat.mul_le_mul_left s (by simp only [mem_range, m] at hj; omega : j ≤ (n - 1) / s)).trans
        ((Nat.mul_div_le (n - 1) s).trans (Nat.sub_le n 1))
    have := hhi (n - s * j)
    rwa [show ((n - s * j : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) * j by omega] at this
  have hrev : ∑ j ∈ range m, p ((n : ℤ) - (s : ℤ) * j) =
      ∑ k ∈ range m, p ((a : ℤ) + (s : ℤ) * k) := sum_rev_stride p s n hn
  have hst := em3_step c0 c1 c2 c3 s a m
  rw [hend] at hst
  have hgm := hg a ha1 ha2
  have hsz : (0 : ℤ) < 12 * (s : ℤ) := by omega
  nlinarith [hq n, h1, hrev, hst, hgm]

private theorem emw_bounds_aux (f : ℕ → ℤ) (hf0 : f 0 = 0)
    (l0 l1 l2 l3 h0 h1 h2 h3 : ℤ) (s : ℕ) (hs : 0 < s)
    (gSl gSh gWl gWh : ℤ) (qLo qHi : Q5) (n : ℕ) (hn : 0 < n)
    (hb : ∀ k : ℕ, l0 + l1 * (k : ℤ) + l2 * (k : ℤ) ^ 2 + l3 * (k : ℤ) ^ 3 ≤ D * f k ∧
               D * f k ≤ h0 + h1 * (k : ℤ) + h2 * (k : ℤ) ^ 2 + h3 * (k : ℤ) ^ 3)
    (hgSl : ∀ a : ℕ, 1 ≤ a → a ≤ s → gSl ≤ em3Rem l0 l1 l2 l3 s a)
    (hgSh : ∀ a : ℕ, 1 ≤ a → a ≤ s → em3Rem h0 h1 h2 h3 s a ≤ gSh)
    (hgWl : ∀ a : ℕ, 1 ≤ a → a ≤ s → gWl ≤ em4Rem l0 l1 l2 l3 s a)
    (hgWh : ∀ a : ℕ, 1 ≤ a → a ≤ s → em4Rem h0 h1 h2 h3 s a ≤ gWh)
    (hqL : ∀ x : ℤ, 720 * (s : ℤ) ^ 2 * evalQ5 qLo x =
      60 * x * (em3Main l0 l1 l2 l3 s x + gSl) - (em4Main h0 h1 h2 h3 s x + gWh))
    (hqH : ∀ x : ℤ, 720 * (s : ℤ) ^ 2 * evalQ5 qHi x =
      60 * x * (em3Main h0 h1 h2 h3 s x + gSh) - (em4Main l0 l1 l2 l3 s x + gWl)) :
    evalQ5 qLo n ≤ D * ∑ j ∈ range (n / s + 1), (j : ℤ) * f (n - s * j) ∧
    D * ∑ j ∈ range (n / s + 1), (j : ℤ) * f (n - s * j) ≤ evalQ5 qHi n := by
  rw [sum_range_drop_zero_w hf0 s n hs hn]
  let a : ℕ := (n - 1) % s + 1
  let m : ℕ := (n - 1) / s + 1
  have ha1 : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
  have ha2 : a ≤ s := by have := Nat.mod_lt (n - 1) hs; dsimp only [a]; omega
  have hend : (a : ℤ) + (s : ℤ) * ((m : ℤ) - 1) = (n : ℤ) := by
    have hd := Nat.div_add_mod (n - 1) s
    have h1 : a + s * ((n - 1) / s) = n := by dsimp only [a]; omega
    have h2 : (a : ℤ) + (s : ℤ) * (((n - 1) / s : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast h1
    dsimp only [m]; push_cast; linarith
  have hdec : (s : ℤ) * (D * ∑ j ∈ range m, (j : ℤ) * f (n - s * j)) =
      (n : ℤ) * (D * ∑ j ∈ range m, f (n - s * j)) -
      D * ∑ j ∈ range m, ((n : ℤ) - (s : ℤ) * j) * f (n - s * j) := by
    calc (s : ℤ) * (D * ∑ j ∈ range m, (j : ℤ) * f (n - s * j))
        = D * ∑ j ∈ range m, ((s : ℤ) * (j : ℤ) * f (n - s * j)) := by
            rw [← mul_assoc, mul_comm (s : ℤ) D, mul_assoc, mul_sum]
            congr 1; refine sum_congr rfl fun _ _ => by ring
      _ = D * ∑ j ∈ range m,
            ((n : ℤ) * f (n - s * j) - ((n : ℤ) - (s : ℤ) * j) * f (n - s * j)) := by
            congr 1; refine sum_congr rfl fun _ _ => by ring
      _ = (n : ℤ) * (D * ∑ j ∈ range m, f (n - s * j)) -
            D * ∑ j ∈ range m, ((n : ℤ) - (s : ℤ) * j) * f (n - s * j) := by
            rw [sum_sub_distrib, mul_sub, ← mul_sum, ← mul_assoc, mul_comm D (n : ℤ), mul_assoc]
  let pl : ℤ → ℤ := fun x => l0 + l1 * x + l2 * x ^ 2 + l3 * x ^ 3
  let ph : ℤ → ℤ := fun x => h0 + h1 * x + h2 * x ^ 2 + h3 * x ^ 3
  have hSl_j : ∑ j ∈ range m, pl ((n : ℤ) - (s : ℤ) * j) ≤ D * ∑ j ∈ range m, f (n - s * j) := by
    rw [mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
    have hle : s * j ≤ n :=
      (Nat.mul_le_mul_left s (by simp only [mem_range, m] at hj; omega : j ≤ (n - 1) / s)).trans
        ((Nat.mul_div_le (n - 1) s).trans (Nat.sub_le n 1))
    have := (hb (n - s * j)).1
    rwa [show ((n - s * j : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) * j by omega] at this
  have hSh_j : D * ∑ j ∈ range m, f (n - s * j) ≤ ∑ j ∈ range m, ph ((n : ℤ) - (s : ℤ) * j) := by
    rw [mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
    have hle : s * j ≤ n :=
      (Nat.mul_le_mul_left s (by simp only [mem_range, m] at hj; omega : j ≤ (n - 1) / s)).trans
        ((Nat.mul_div_le (n - 1) s).trans (Nat.sub_le n 1))
    have := (hb (n - s * j)).2
    rwa [show ((n - s * j : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) * j by omega] at this
  have hWl_j : ∑ j ∈ range m, ((n : ℤ) - (s : ℤ) * j) * pl ((n : ℤ) - (s : ℤ) * j) ≤
      D * ∑ j ∈ range m, ((n : ℤ) - (s : ℤ) * j) * f (n - s * j) := by
    rw [mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
    have hle : s * j ≤ n :=
      (Nat.mul_le_mul_left s (by simp only [mem_range, m] at hj; omega : j ≤ (n - 1) / s)).trans
        ((Nat.mul_div_le (n - 1) s).trans (Nat.sub_le n 1))
    have hnn : (0 : ℤ) ≤ (n : ℤ) - (s : ℤ) * j := by omega
    have := (hb (n - s * j)).1
    rw [show ((n - s * j : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) * j by omega] at this
    nlinarith
  have hWh_j : D * ∑ j ∈ range m, ((n : ℤ) - (s : ℤ) * j) * f (n - s * j) ≤
      ∑ j ∈ range m, ((n : ℤ) - (s : ℤ) * j) * ph ((n : ℤ) - (s : ℤ) * j) := by
    rw [mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
    have hle : s * j ≤ n :=
      (Nat.mul_le_mul_left s (by simp only [mem_range, m] at hj; omega : j ≤ (n - 1) / s)).trans
        ((Nat.mul_div_le (n - 1) s).trans (Nat.sub_le n 1))
    have hnn : (0 : ℤ) ≤ (n : ℤ) - (s : ℤ) * j := by omega
    have := (hb (n - s * j)).2
    rw [show ((n - s * j : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) * j by omega] at this
    nlinarith
  have hrSl := sum_rev_stride pl s n hn; have hrSh := sum_rev_stride ph s n hn
  have hrWl := sum_rev_stride (fun x => x * pl x) s n hn
  have hrWh := sum_rev_stride (fun x => x * ph x) s n hn
  have heSl := em3_step l0 l1 l2 l3 s a m; rw [hend] at heSl
  have heSh := em3_step h0 h1 h2 h3 s a m; rw [hend] at heSh
  have heWl := em4_step l0 l1 l2 l3 s a m; rw [hend] at heWl
  have heWh := em4_step h0 h1 h2 h3 s a m; rw [hend] at heWh
  have g1 := hgSl a ha1 ha2; have g2 := hgSh a ha1 ha2
  have g3 := hgWl a ha1 ha2; have g4 := hgWh a ha1 ha2
  have hsp : (0 : ℤ) < (s : ℤ) := Nat.cast_pos.mpr hs
  have hpos : (0 : ℤ) < 720 * (s : ℤ) ^ 2 := mul_pos (by decide) (pow_pos hsp 2)
  have h60n : (0 : ℤ) ≤ 60 * (n : ℤ) := mul_nonneg (by decide) (Int.natCast_nonneg n)
  have hsc : 720 * (s : ℤ) ^ 2 * (D * ∑ j ∈ range m, (j : ℤ) * f (n - s * j)) =
      60 * n * (12 * s * (D * ∑ j ∈ range m, f (n - s * j))) -
      720 * s * (D * ∑ j ∈ range m, ((n : ℤ) - s * j) * f (n - s * j)) := by
    have hm := congrArg (fun x => 720 * (s : ℤ) * x) hdec
    calc 720 * (s : ℤ) ^ 2 * (D * ∑ j ∈ range m, (j : ℤ) * f (n - s * j))
        = 720 * (s : ℤ) * ((s : ℤ) * (D * ∑ j ∈ range m, (j : ℤ) * f (n - s * j))) := by ring
      _ = 720 * (s : ℤ) * ((n : ℤ) * (D * ∑ j ∈ range m, f (n - s * j)) -
            D * ∑ j ∈ range m, ((n : ℤ) - (s : ℤ) * j) * f (n - s * j)) := hm
      _ = _ := by ring
  constructor
  · have hA : em3Main l0 l1 l2 l3 s n + gSl ≤
        12 * s * (D * ∑ j ∈ range m, f (n - s * j)) := by
      have h0 : ∑ j ∈ range m, pl ((n : ℤ) - s * j) =
          ∑ k ∈ range m, (l0 + l1 * (a + s * k) + l2 * (a + s * k) ^ 2 + l3 * (a + s * k) ^ 3) :=
        hrSl
      rw [h0] at hSl_j
      have hsm := mul_le_mul_of_nonneg_left hSl_j (by omega : (0 : ℤ) ≤ 12 * s)
      linarith [hsm, heSl, g1]
    have hB : 720 * s * (D * ∑ j ∈ range m, ((n : ℤ) - s * j) * f (n - s * j)) ≤
        em4Main h0 h1 h2 h3 s n + gWh := by
      have h0 : ∑ j ∈ range m, ((n : ℤ) - s * j) * ph ((n : ℤ) - s * j) =
          ∑ k ∈ range m, (a + s * k) * (h0 + h1 * (a + s * k)
            + h2 * (a + s * k) ^ 2 + h3 * (a + s * k) ^ 3) := hrWh
      rw [h0] at hWh_j
      have hsm := mul_le_mul_of_nonneg_left hWh_j (by omega : (0 : ℤ) ≤ 720 * s)
      linarith [hsm, heWh, g4]
    have hA' := mul_le_mul_of_nonneg_left hA h60n
    exact le_of_mul_le_mul_left (by rw [hqL n, hsc]; linarith [hA', hB]) hpos
  · have hA : 12 * s * (D * ∑ j ∈ range m, f (n - s * j)) ≤
        em3Main h0 h1 h2 h3 s n + gSh := by
      have h0 : ∑ j ∈ range m, ph ((n : ℤ) - s * j) =
          ∑ k ∈ range m, (h0 + h1 * (a + s * k) + h2 * (a + s * k) ^ 2 + h3 * (a + s * k) ^ 3) :=
        hrSh
      rw [h0] at hSh_j
      have hsm := mul_le_mul_of_nonneg_left hSh_j (by omega : (0 : ℤ) ≤ 12 * s)
      linarith [hsm, heSh, g2]
    have hB : em4Main l0 l1 l2 l3 s n + gWl ≤
        720 * s * (D * ∑ j ∈ range m, ((n : ℤ) - s * j) * f (n - s * j)) := by
      have h0 : ∑ j ∈ range m, ((n : ℤ) - s * j) * pl ((n : ℤ) - s * j) =
          ∑ k ∈ range m, (a + s * k) * (l0 + l1 * (a + s * k)
            + l2 * (a + s * k) ^ 2 + l3 * (a + s * k) ^ 3) := hrWl
      rw [h0] at hWl_j
      have hsm := mul_le_mul_of_nonneg_left hWl_j (by omega : (0 : ℤ) ≤ 720 * s)
      linarith [hsm, heWl, g3]
    have hA' := mul_le_mul_of_nonneg_left hA h60n
    exact le_of_mul_le_mul_left (by rw [hqH n, hsc]; linarith [hA', hB]) hpos

theorem F_bounds (n : ℕ) :
    evalQ5 qFlo n ≤ D * (F n : ℤ) ∧ D * (F n : ℤ) ≤ evalQ5 qFhi n := by
  let q := n / 6; let r := n % 6
  have hn : n = 6 * q + r := (Nat.div_add_mod n 6).symm
  have hr : r < 6 := Nat.mod_lt n (by decide)
  have hfn : Fnum n = let c := Fcoeffs r; poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 q := Fnum_eq_Fcoeffs n
  have hF2 : 2 * (F n : ℤ) = (Fnum n : ℤ) := by
    have hd : 2 ∣ Fnum n := by
      rw [hfn]; interval_cases r <;> simp only [Fcoeffs, poly3] <;>
        refine Nat.dvd_of_mod_eq_zero ?_ <;>
        rcases Nat.mod_two_eq_zero_or_one q with hq | hq <;> simp [hq, Nat.add_mod, Nat.mul_mod]
    unfold F; exact_mod_cast Nat.mul_div_cancel' hd
  rw [hfn] at hF2
  have hnz : (n : ℤ) = 6 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hn
  interval_cases r <;> simp only [Fcoeffs, poly3] at hF2 <;>
    simp only [evalQ5, qFlo, qFhi, D, hnz] <;> constructor <;> push_cast at hF2 ⊢ <;> linarith

theorem H_bounds (n : ℕ) :
    evalQ5 qHlo n ≤ D * (H n : ℤ) ∧ D * (H n : ℤ) ≤ evalQ5 qHhi n := by
  let q := n / 2; let r := n % 2
  have hn : n = 2 * q + r := (Nat.div_add_mod n 2).symm
  have hr : r < 2 := Nat.mod_lt n (by decide)
  have hH6 : 6 * (H n : ℤ) = (Hnum n : ℤ) := by
    unfold H; exact_mod_cast Nat.mul_div_cancel' (Hnum_dvd n)
  have hhn : Hnum n = let c := Hcoeffs r; poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 q := Hnum_eq_Hcoeffs n
  rw [hhn] at hH6
  have hnz : (n : ℤ) = 2 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hn
  interval_cases r <;> simp only [Hcoeffs, poly3] at hH6 <;>
    simp only [evalQ5, qHlo, qHhi, D, hnz] <;> constructor <;> push_cast at hH6 ⊢ <;> linarith

theorem G_bounds (n : ℕ) :
    evalQ5 qGlo n ≤ D * (G n : ℤ) ∧ D * (G n : ℤ) ≤ evalQ5 qGhi n := by
  let q := n / 24; let r := n % 24
  have hn : n = 24 * q + r := (Nat.div_add_mod n 24).symm
  have hr : r < 24 := Nat.mod_lt n (by decide)
  have hG : (G n : ℤ) = ((let c := Gcoeffs r; poly3 c.1 c.2.1 c.2.2.1 c.2.2.2 q) : ℤ) := rfl
  have hnz : (n : ℤ) = 24 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hn
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  rw [hG]
  interval_cases r <;> simp only [Gcoeffs, poly3, evalQ5, qGlo, qGhi, D, hnz] <;>
    constructor <;> push_cast <;> nlinarith

theorem P_bounds (n : ℕ) :
    evalQ5 qPlo n ≤ D * (P n : ℤ) ∧ D * (P n : ℤ) ≤ evalQ5 qPhi n := by
  rw [P_eq_sum]
  induction n with
  | zero => simp [evalQ5, qPlo, qPhi]
  | succ k ih =>
    rw [sum_range_succ]; push_cast; rw [mul_add]
    have ⟨hlo, hhi⟩ := F_bounds k
    have hs1 : evalQ5 qPlo ((k + 1 : ℕ) : ℤ) - evalQ5 qPlo (k : ℤ) = evalQ5 qFlo (k : ℤ) := by
      simp only [evalQ5, qPlo, qFlo]; push_cast; ring
    have hs2 : evalQ5 qPhi ((k + 1 : ℕ) : ℤ) - evalQ5 qPhi (k : ℤ) = evalQ5 qFhi (k : ℤ) := by
      simp only [evalQ5, qPhi, qFhi]; push_cast; ring
    push_cast at ih hs1 hs2 ⊢
    constructor <;> linarith [ih.1, ih.2, hlo, hhi, hs1, hs2]

theorem FsumZ_bounds (s : ℕ) (hs : s ∈ [2, 3, 4, 5, 8]) (n : ℤ) :
    (if n ≤ 0 then 0 else evalQ5 (qFsumLo s) n) ≤ D * FsumZ s n ∧
    D * FsumZ s n ≤ (if n ≤ 0 then 0 else evalQ5 (qFsumHi s) n) := by
  by_cases hn : n ≤ 0
  · simp [FsumZ, hn]
  · simp only [ite_eq_right hn, FsumZ]
    have hnn : 0 < n.toNat := by omega
    have hnz : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have hlb : ∀ k : ℕ, 0 + 2880000 * (k : ℤ) + 1440000 * (k : ℤ) ^ 2
        + 192000 * (k : ℤ) ^ 3 ≤ D * (F k : ℤ) := fun k => by
      have := (F_bounds k).1; simp only [evalQ5, qFlo] at this; linarith
    have hub : ∀ k : ℕ, D * (F k : ℤ) ≤ 2400000 + 2880000 * (k : ℤ)
        + 1440000 * (k : ℤ) ^ 2 + 192000 * (k : ℤ) ^ 3 := fun k => by
      have := (F_bounds k).2; simp only [evalQ5, qFhi] at this; linarith
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · rw [Fsum_eq_sum 2 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
          0 2880000 1440000 192000 2 (by decide) (-11520000) (5184000) (qFsumLo 2)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qFsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
          2400000 2880000 1440000 192000 2 (by decide) (5184000) (qFsumHi 2)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qFsumHi, em3Main]; ring)⟩
    · rw [Fsum_eq_sum 3 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
          0 2880000 1440000 192000 3 (by decide) (-25920000) (14976000) (qFsumLo 3)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qFsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
          2400000 2880000 1440000 192000 3 (by decide) (14976000) (qFsumHi 3)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qFsumHi, em3Main]; ring)⟩
    · rw [Fsum_eq_sum 4 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
          0 2880000 1440000 192000 4 (by decide) (-46080000) (13824000) (qFsumLo 4)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qFsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
          2400000 2880000 1440000 192000 4 (by decide) (13824000) (qFsumHi 4)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qFsumHi, em3Main]; ring)⟩
    · rw [Fsum_eq_sum 5 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
          0 2880000 1440000 192000 5 (by decide) (-72000000) (13824000) (qFsumLo 5)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qFsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
          2400000 2880000 1440000 192000 5 (by decide) (13824000) (qFsumHi 5)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qFsumHi, em3Main]; ring)⟩
    · rw [Fsum_eq_sum 8 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
          0 2880000 1440000 192000 8 (by decide) (-212544000) (20736000) (qFsumLo 8)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qFsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
          2400000 2880000 1440000 192000 8 (by decide) (20736000) (qFsumHi 8)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qFsumHi, em3Main]; ring)⟩

theorem HsumZ_bounds (s : ℕ) (hs : s ∈ [1, 2, 3]) (n : ℤ) :
    (if n ≤ 0 then 0 else evalQ5 (qHsumLo s) n) ≤ D * HsumZ s n ∧
    D * HsumZ s n ≤ (if n ≤ 0 then 0 else evalQ5 (qHsumHi s) n) := by
  by_cases hn : n ≤ 0
  · simp [HsumZ, hn]
  · simp only [ite_eq_right hn, HsumZ]
    have hnn : 0 < n.toNat := by omega
    have hnz : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have hlb : ∀ k : ℕ, 0 + 2880000 * (k : ℤ) + 2592000 * (k : ℤ) ^ 2
        + 576000 * (k : ℤ) ^ 3 ≤ D * (H k : ℤ) := fun k => by
      have := (H_bounds k).1; simp only [evalQ5, qHlo] at this; linarith
    have hub : ∀ k : ℕ, D * (H k : ℤ) ≤ 864000 + 2880000 * (k : ℤ)
        + 2592000 * (k : ℤ) ^ 2 + 576000 * (k : ℤ) ^ 3 := fun k => by
      have := (H_bounds k).2; simp only [evalQ5, qHhi] at this; linarith
    rcases hs with rfl | rfl | rfl
    · rw [Hsum_eq_sum 1 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (H k : ℤ)) (by simp [H, Hnum, poly3])
          0 2880000 2592000 576000 1 (by decide) (-2880000) (-8064000) (qHsumLo 1)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a; decide)
          (fun x => by simp only [evalQ5, qHsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (H k : ℤ)) (by simp [H, Hnum, poly3])
          864000 2880000 2592000 576000 1 (by decide) (-8064000) (qHsumHi 1)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a; decide)
          (fun x => by simp only [evalQ5, qHsumHi, em3Main]; ring)⟩
    · rw [Hsum_eq_sum 2 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (H k : ℤ)) (by simp [H, Hnum, poly3])
          0 2880000 2592000 576000 2 (by decide) (-11520000) (4032000) (qHsumLo 2)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qHsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (H k : ℤ)) (by simp [H, Hnum, poly3])
          864000 2880000 2592000 576000 2 (by decide) (4032000) (qHsumHi 2)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qHsumHi, em3Main]; ring)⟩
    · rw [Hsum_eq_sum 3 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (H k : ℤ)) (by simp [H, Hnum, poly3])
          0 2880000 2592000 576000 3 (by decide) (-25920000) (6912000) (qHsumLo 3)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qHsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (H k : ℤ)) (by simp [H, Hnum, poly3])
          864000 2880000 2592000 576000 3 (by decide) (6912000) (qHsumHi 3)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qHsumHi, em3Main]; ring)⟩

theorem GsumZ_bounds (s : ℕ) (hs : s ∈ [2, 4, 10, 12]) (n : ℤ) :
    (if n ≤ 0 then 0 else evalQ5 (qGsumLo s) n) ≤ D * GsumZ s n ∧
    D * GsumZ s n ≤ (if n ≤ 0 then 0 else evalQ5 (qGsumHi s) n) := by
  by_cases hn : n ≤ 0
  · simp [GsumZ, hn]
  · simp only [ite_eq_right hn, GsumZ]
    have hnn : 0 < n.toNat := by omega
    have hnz : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have hlb : ∀ k : ℕ, 0 + 1332000 * (k : ℤ) + 252000 * (k : ℤ) ^ 2
        + 12000 * (k : ℤ) ^ 3 ≤ D * (G k : ℤ) := fun k => by
      have := (G_bounds k).1; simp only [evalQ5, qGlo] at this; linarith
    have hub : ∀ k : ℕ, D * (G k : ℤ) ≤ 4884000 + 1764000 * (k : ℤ)
        + 252000 * (k : ℤ) ^ 2 + 12000 * (k : ℤ) ^ 3 := fun k => by
      have := (G_bounds k).2; simp only [evalQ5, qGhi] at this; linarith
    rcases hs with rfl | rfl | rfl | rfl
    · rw [Gsum_eq_sum 2 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (G k : ℤ)) (by simp [G, Gcoeffs, poly3])
          0 1332000 252000 12000 2 (by decide) (-5328000) (3492000) (qGsumLo 2)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qGsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (G k : ℤ)) (by simp [G, Gcoeffs, poly3])
          4884000 1764000 252000 12000 2 (by decide) (3492000) (qGsumHi 2)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qGsumHi, em3Main]; ring)⟩
    · rw [Gsum_eq_sum 4 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (G k : ℤ)) (by simp [G, Gcoeffs, poly3])
          0 1332000 252000 12000 4 (by decide) (-21312000) (58788000) (qGsumLo 4)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qGsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (G k : ℤ)) (by simp [G, Gcoeffs, poly3])
          4884000 1764000 252000 12000 4 (by decide) (58788000) (qGsumHi 4)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qGsumHi, em3Main]; ring)⟩
    · rw [Gsum_eq_sum 10 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (G k : ℤ)) (by simp [G, Gcoeffs, poly3])
          0 1332000 252000 12000 10 (by decide) (-133200000) (114084000) (qGsumLo 10)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qGsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (G k : ℤ)) (by simp [G, Gcoeffs, poly3])
          4884000 1764000 252000 12000 10 (by decide) (114084000) (qGsumHi 10)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qGsumHi, em3Main]; ring)⟩
    · rw [Gsum_eq_sum 12 n.toNat (by decide), ← hnz]; push_cast
      refine ⟨em3_bounds_aux (fun k => (G k : ℤ)) (by simp [G, Gcoeffs, poly3])
          0 1332000 252000 12000 12 (by decide) (-191808000) (100512000) (qGsumLo 12)
          n.toNat hnn hlb (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qGsumLo, em3Main]; ring),
        em3_upper_aux (fun k => (G k : ℤ)) (by simp [G, Gcoeffs, poly3])
          4884000 1764000 252000 12000 12 (by decide) (100512000) (qGsumHi 12)
          n.toNat hnn hub (fun a ha1 ha2 => by interval_cases a <;> decide)
          (fun x => by simp only [evalQ5, qGsumHi, em3Main]; ring)⟩

theorem FwsumZi_bounds (s : ℕ) (hs : s ∈ [2, 5, 8]) (n : ℤ) :
    (if n ≤ 0 then 0 else evalQ5 (qFwLo s) n) ≤ D * FwsumZi s n ∧
    D * FwsumZi s n ≤ (if n ≤ 0 then 0 else evalQ5 (qFwHi s) n) := by
  by_cases hn : n ≤ 0
  · simp [FwsumZi, hn]
  · simp only [ite_eq_right hn, FwsumZi]
    have hnn : 0 < n.toNat := by omega
    have hnz : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have hfb : ∀ k : ℕ, 0 + 2880000 * (k : ℤ) + 1440000 * (k : ℤ) ^ 2 + 192000 * (k : ℤ) ^ 3
        ≤ D * (F k : ℤ) ∧ D * (F k : ℤ) ≤ 2400000 + 2880000 * (k : ℤ)
        + 1440000 * (k : ℤ) ^ 2 + 192000 * (k : ℤ) ^ 3 := fun k => by
      have ⟨h1, h2⟩ := F_bounds k; simp only [evalQ5, qFlo, qFhi] at h1 h2
      exact ⟨by linarith, by linarith⟩
    rcases hs with rfl | rfl | rfl
    · rw [FwsumZ_eq_sum 2 n.toNat (by decide), ← hnz]
      exact emw_bounds_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
        0 2880000 1440000 192000 2400000 2880000 1440000 192000 2 (by decide)
        (-11520000) (5184000) (-120960000) (167040000) (qFwLo 2) (qFwHi 2) n.toNat hnn hfb
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun x => by simp only [evalQ5, qFwLo, em3Main, em4Main]; ring)
        (fun x => by simp only [evalQ5, qFwHi, em3Main, em4Main]; ring)
    · rw [FwsumZ_eq_sum 5 n.toNat (by decide), ← hnz]
      exact emw_bounds_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
        0 2880000 1440000 192000 2400000 2880000 1440000 192000 5 (by decide)
        (-72000000) (13824000) (-4815936000) (3210048000) (qFwLo 5) (qFwHi 5) n.toNat hnn hfb
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun x => by simp only [evalQ5, qFwLo, em3Main, em4Main]; ring)
        (fun x => by simp only [evalQ5, qFwHi, em3Main, em4Main]; ring)
    · rw [FwsumZ_eq_sum 8 n.toNat (by decide), ← hnz]
      exact emw_bounds_aux (fun k => (F k : ℤ)) (by simp [F, Fnum, poly3])
        0 2880000 1440000 192000 2400000 2880000 1440000 192000 8 (by decide)
        (-212544000) (20736000) (-30965760000) (26173440000) (qFwLo 8) (qFwHi 8) n.toNat hnn hfb
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun a ha1 ha2 => by interval_cases a <;> decide)
        (fun x => by simp only [evalQ5, qFwLo, em3Main, em4Main]; ring)
        (fun x => by simp only [evalQ5, qFwHi, em3Main, em4Main]; ring)

/-- Exact `O(1)` polynomial-over-interval sum evaluator (zero loops, zero `List ℤ`). -/
def clipPos (e0 e1 : ℤ) (t0 t1 : ℕ) : ℕ × ℕ :=
  if t1 ≤ t0 then (t0, t0)
  else if e1 = 0 then if 0 < e0 then (t0, t1) else (t0, t0)
  else if 0 < e1 then
    let lo := if 0 < e0 + e1 * (t0 : ℤ) then t0 else max t0 (((-e0) / e1 + 1).toNat)
    if lo < t1 then (lo, t1) else (t0, t0)
  else
    if e0 + e1 * (t0 : ℤ) ≤ 0 then (t0, t0)
    else
      let hi := if 0 < e0 + e1 * ((t1 - 1 : ℕ) : ℤ) then t1
                else min t1 (((e0 - 1) / (-e1) + 1).toNat)
      if t0 < hi then (t0, hi) else (t0, t0)

@[inline] def clipLe0 (e0 e1 : ℤ) (t0 t1 : ℕ) : ℕ × ℕ := clipPos (1 - e0) (-e1) t0 t1
@[inline] def splitLe (e0 e1 f0 f1 : ℤ) (t0 t1 : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (clipLe0 (e0 - f0) (e1 - f1) t0 t1, clipPos (e0 - f0) (e1 - f1) t0 t1)

def polySumQ5 (q : Q5) (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) : ℤ :=
  let (a, b) := clipPos a0 a1 t0 t1
  if b ≤ a then 0
  else
    let m : ℤ := (b - a : ℕ)
    let u := a0 + a1 * (a : ℤ); let w := wt0 + wt1 * (a : ℤ)
    let q0 := q.1; let q1 := q.2.1; let q2 := q.2.2.1
    let q3 := q.2.2.2.1; let q4 := q.2.2.2.2.1; let q5 := q.2.2.2.2.2
    let u2 := u * u; let u3 := u2 * u; let u4 := u3 * u; let u5 := u4 * u
    let v1 := a1; let v2 := v1 * v1; let v3 := v2 * v1; let v4 := v3 * v1; let v5 := v4 * v1
    let p0 := q0 + q1 * u + q2 * u2 + q3 * u3 + q4 * u4 + q5 * u5
    let p1 := v1 * (q1 + 2 * q2 * u + 3 * q3 * u2 + 4 * q4 * u3 + 5 * q5 * u4)
    let p2 := v2 * (q2 + 3 * q3 * u + 6 * q4 * u2 + 10 * q5 * u3)
    let p3 := v3 * (q3 + 4 * q4 * u + 10 * q5 * u2)
    let p4 := v4 * (q4 + 5 * q5 * u)
    let p5 := v5 * q5
    let s1 := m * (m - 1) / 2
    let s2 := m * (m - 1) * (2 * m - 1) / 6
    let s3 := s1 * s1
    let s4 := m * (m - 1) * (2 * m - 1) * (3 * m * m - 3 * m - 1) / 30
    let s5 := s3 * (2 * m * m - 2 * m - 1) / 3
    let s6 := m * (m - 1) * (2 * m - 1) * (3 * m ^ 4 - 6 * m ^ 3 + 3 * m + 1) / 42
    w * (p0 * m + p1 * s1 + p2 * s2 + p3 * s3 + p4 * s4 + p5 * s5) +
      wt1 * (p0 * s1 + p1 * s2 + p2 * s3 + p3 * s4 + p4 * s5 + p5 * s6)

private theorem sumPow_ids (m : ℕ) :
    let mz : ℤ := m; let s1 := mz * (mz - 1) / 2
    (∑ k ∈ range m, (k : ℤ)) = s1 ∧
    (∑ k ∈ range m, (k : ℤ) ^ 2) = mz * (mz - 1) * (2 * mz - 1) / 6 ∧
    (∑ k ∈ range m, (k : ℤ) ^ 3) = s1 * s1 ∧
    (∑ k ∈ range m, (k : ℤ) ^ 4) =
      mz * (mz - 1) * (2 * mz - 1) * (3 * mz * mz - 3 * mz - 1) / 30 ∧
    (∑ k ∈ range m, (k : ℤ) ^ 5) = s1 * s1 * (2 * mz * mz - 2 * mz - 1) / 3 ∧
    (∑ k ∈ range m, (k : ℤ) ^ 6) =
      mz * (mz - 1) * (2 * mz - 1) * (3 * mz ^ 4 - 6 * mz ^ 3 + 3 * mz + 1) / 42 := by
  have hd : ∀ {a b c : ℤ}, 0 < b → b * c = a → c = a / b := fun hb h => by
    rw [← h, Int.mul_ediv_cancel_left _ hb.ne']
  have h1 : ∀ n : ℕ, 2 * ∑ k ∈ range n, (k : ℤ) = (n : ℤ) * (n - 1) := fun n => by
    induction n with | zero => simp | succ k ih => rw [sum_range_succ]; push_cast; linarith
  have h2 : ∀ n : ℕ, 6 * ∑ k ∈ range n, (k : ℤ) ^ 2 = (n : ℤ) * (n - 1) * (2 * n - 1) := fun n => by
    induction n with | zero => simp | succ k ih => rw [sum_range_succ]; push_cast; linarith
  have h3 : ∀ n : ℕ, 4 * ∑ k ∈ range n, (k : ℤ) ^ 3 = ((n : ℤ) * (n - 1)) ^ 2 := fun n => by
    induction n with | zero => simp | succ k ih => rw [sum_range_succ]; push_cast; linarith
  have h4 : ∀ n : ℕ, 30 * ∑ k ∈ range n, (k : ℤ) ^ 4 =
      (n : ℤ) * (n - 1) * (2 * n - 1) * (3 * n * n - 3 * n - 1) := fun n => by
    induction n with | zero => simp | succ k ih => rw [sum_range_succ]; push_cast; linarith
  have h5 : ∀ n : ℕ, 12 * ∑ k ∈ range n, (k : ℤ) ^ 5 =
      ((n : ℤ) * (n - 1)) ^ 2 * (2 * n * n - 2 * n - 1) := fun n => by
    induction n with | zero => simp | succ k ih => rw [sum_range_succ]; push_cast; linarith
  have h6 : ∀ n : ℕ, 42 * ∑ k ∈ range n, (k : ℤ) ^ 6 =
      (n : ℤ) * (n - 1) * (2 * n - 1) * (3 * n ^ 4 - 6 * n ^ 3 + 3 * n + 1) := fun n => by
    induction n with | zero => simp | succ k ih => rw [sum_range_succ]; push_cast; linarith
  have hs1 : ∑ k ∈ range m, (k : ℤ) = (m : ℤ) * (m - 1) / 2 := hd (by decide) (h1 m)
  refine ⟨hs1, hd (by decide) (h2 m), ?_, hd (by decide) (h4 m), ?_, hd (by decide) (h6 m)⟩
  · have h1m := h1 m; have h3m := h3 m; rw [← hs1, ← sq]
    have : 4 * (∑ k ∈ range m, (k : ℤ)) ^ 2 = ((m : ℤ) * (m - 1)) ^ 2 := by rw [← h1m]; ring
    linarith [h3m, this]
  · refine hd (by decide) ?_
    have h1m := h1 m; have h5m := h5 m; rw [← hs1]
    have h4sq : 4 * (∑ k ∈ range m, (k : ℤ)) ^ 2 = ((m : ℤ) * (m - 1)) ^ 2 := by rw [← h1m]; ring
    have h12 : 4 * (3 * ∑ k ∈ range m, (k : ℤ) ^ 5) =
        4 * (((∑ k ∈ range m, (k : ℤ)) * (∑ k ∈ range m, (k : ℤ))) *
          (2 * (m : ℤ) * m - 2 * m - 1)) := by
      calc 4 * (3 * ∑ k ∈ range m, (k : ℤ) ^ 5)
          = 12 * ∑ k ∈ range m, (k : ℤ) ^ 5 := by ring
        _ = ((m : ℤ) * (m - 1)) ^ 2 * (2 * (m : ℤ) * m - 2 * m - 1) := h5m
        _ = 4 * (∑ k ∈ range m, (k : ℤ)) ^ 2 * (2 * (m : ℤ) * m - 2 * m - 1) := by rw [← h4sq]
        _ = _ := by ring
    exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h12

theorem clipPos_mem (e0 e1 : ℤ) (t0 t1 : ℕ) :
    let (a, b) := clipPos e0 e1 t0 t1
    t0 ≤ a ∧ (t1 ≤ t0 ∨ b ≤ t1) ∧ ∀ t ∈ Ico t0 t1, (0 < e0 + e1 * (t : ℤ)) ↔ t ∈ Ico a b := by
  unfold clipPos
  by_cases h1 : t1 ≤ t0
  · simp only [ite_eq_left h1]
    exact ⟨le_rfl, Or.inl h1, fun t ht => by simp only [mem_Ico] at ht; omega⟩
  · have hlt : t0 < t1 := by omega
    simp only [ite_eq_right h1]
    by_cases h2 : e1 = 0
    · simp only [ite_eq_left h2]
      by_cases h3 : 0 < e0
      · simp only [ite_eq_left h3]; exact ⟨le_rfl, Or.inr le_rfl, fun t ht => by simp [ht, h2, h3]⟩
      · simp only [ite_eq_right h3]
        exact ⟨le_rfl, Or.inr hlt.le, fun t ht => by
          simp only [mem_Ico] at ht ⊢; constructor <;> intro hh <;> (try rw [h2] at hh) <;> omega⟩
    · simp only [ite_eq_right h2]
      by_cases h4 : 0 < e1
      · simp only [ite_eq_left h4]
        by_cases h5 : 0 < e0 + e1 * (t0 : ℤ)
        · simp only [ite_eq_left h5, ite_eq_left hlt]
          exact ⟨le_rfl, Or.inr le_rfl, fun t ht => by
            simp only [mem_Ico] at ht ⊢; exact ⟨fun _ => ht, fun _ => by nlinarith⟩⟩
        · simp only [ite_eq_right h5]
          let lo := max t0 (((-e0) / e1 + 1).toNat)
          have hq := Int.mul_ediv_add_emod (-e0) e1
          have hr := Int.emod_nonneg (-e0) h4.ne'
          have hru := Int.emod_lt_of_pos (-e0) h4
          have hnonneg : 0 ≤ (-e0) / e1 + 1 := by nlinarith
          by_cases h6 : lo < t1
          · have h6' : max t0 (((-e0) / e1 + 1).toNat) < t1 := h6
            simp only [ite_eq_left h6']
            refine ⟨le_max_left _ _, Or.inr le_rfl, fun t ht => ?_⟩
            simp only [mem_Ico] at ht ⊢
            constructor
            · intro hp; have hle : (-e0) / e1 + 1 ≤ (t : ℤ) := by nlinarith
              exact ⟨max_le ht.1 (by omega), ht.2⟩
            · intro ⟨hlo, _⟩
              have : ((-e0) / e1 + 1).toNat ≤ t := (le_max_right _ _).trans hlo
              have : (-e0) / e1 + 1 ≤ (t : ℤ) := by omega
              nlinarith
          · have h6' : ¬(max t0 (((-e0) / e1 + 1).toNat) < t1) := h6
            simp only [ite_eq_right h6']
            refine ⟨le_rfl, Or.inr hlt.le, fun t ht => ?_⟩
            simp only [mem_Ico] at ht ⊢
            constructor
            · intro hp; exfalso; have hle : (-e0) / e1 + 1 ≤ (t : ℤ) := by nlinarith
              exact h6' (max_lt hlt (by omega))
            · intro ⟨_, hbad⟩; omega
      · simp only [ite_eq_right h4]
        have hneg : 0 < -e1 := by omega
        by_cases h7 : e0 + e1 * (t0 : ℤ) ≤ 0
        · simp only [ite_eq_left h7]
          exact ⟨le_rfl, Or.inr hlt.le, fun t ht => by
            simp only [mem_Ico] at ht ⊢; constructor <;> intro hh <;> nlinarith⟩
        · simp only [ite_eq_right h7]
          by_cases h8 : 0 < e0 + e1 * ((t1 - 1 : ℕ) : ℤ)
          · simp only [ite_eq_left h8, ite_eq_left hlt]
            exact ⟨le_rfl, Or.inr le_rfl, fun t ht => by
              simp only [mem_Ico] at ht ⊢
              exact ⟨fun _ => ht, fun _ => by nlinarith [show (t : ℤ) ≤ (t1 - 1 : ℕ) by omega]⟩⟩
          · simp only [ite_eq_right h8]
            let hi := min t1 (((e0 - 1) / (-e1) + 1).toNat)
            have hq := Int.mul_ediv_add_emod (e0 - 1) (-e1)
            have hr := Int.emod_nonneg (e0 - 1) hneg.ne'
            have hru := Int.emod_lt_of_pos (e0 - 1) hneg
            have hnonneg : 0 ≤ (e0 - 1) / (-e1) + 1 := by nlinarith
            by_cases h9 : t0 < hi
            · have h9' : t0 < min t1 (((e0 - 1) / (-e1) + 1).toNat) := h9
              simp only [ite_eq_left h9']
              refine ⟨le_rfl, Or.inr (min_le_left _ _), fun t ht => ?_⟩
              simp only [mem_Ico] at ht ⊢
              constructor
              · intro hp; have : (t : ℤ) < (e0 - 1) / (-e1) + 1 := by nlinarith
                exact ⟨ht.1, lt_min ht.2 (by omega)⟩
              · intro ⟨_, hhi⟩
                have : t < ((e0 - 1) / (-e1) + 1).toNat := lt_of_lt_of_le hhi (min_le_right _ _)
                have : (t : ℤ) < (e0 - 1) / (-e1) + 1 := by omega
                nlinarith
            · have h9' : ¬(t0 < min t1 (((e0 - 1) / (-e1) + 1).toNat)) := h9
              simp only [ite_eq_right h9']
              refine ⟨le_rfl, Or.inr hlt.le, fun t ht => ?_⟩
              simp only [mem_Ico] at ht ⊢
              constructor
              · intro hp; exfalso; have : (t : ℤ) < (e0 - 1) / (-e1) + 1 := by nlinarith
                exact h9' (lt_min hlt (by omega))
              · intro ⟨_, hbad⟩; omega

theorem polySumQ5_eq_sum (q : Q5) (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) :
    polySumQ5 q a0 a1 t0 t1 wt0 wt1 =
      ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) *
        (if a0 + a1 * (t : ℤ) ≤ 0 then 0 else evalQ5 q (a0 + a1 * (t : ℤ))) := by
  by_cases h1 : t1 ≤ t0
  · have hc : clipPos a0 a1 t0 t1 = (t0, t0) := by simp [clipPos, h1]
    simp only [polySumQ5, hc, le_refl, ite_true, Ico_eq_empty_of_le h1, sum_empty]
  have hmem := clipPos_mem a0 a1 t0 t1
  dsimp only [polySumQ5]
  rcases hclip : clipPos a0 a1 t0 t1 with ⟨a, b⟩
  rw [hclip] at hmem; rcases hmem with ⟨hta, hbt0, hiff⟩
  have hbt : b ≤ t1 := hbt0.resolve_left h1
  have hsum_eq :
      ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) *
        (if a0 + a1 * (t : ℤ) ≤ 0 then 0 else evalQ5 q (a0 + a1 * (t : ℤ))) =
      ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * evalQ5 q (a0 + a1 * (t : ℤ)) := by
    rw [← sum_filter_add_sum_filter_not (s := Ico t0 t1) (p := fun t : ℕ => 0 < a0 + a1 * (t : ℤ))]
    have h0 : ∑ t ∈ (Ico t0 t1).filter (fun t : ℕ => ¬0 < a0 + a1 * (t : ℤ)),
        (wt0 + wt1 * (t : ℤ)) *
          (if a0 + a1 * (t : ℤ) ≤ 0 then 0 else evalQ5 q (a0 + a1 * (t : ℤ))) = 0 :=
      sum_eq_zero fun t ht => by
        simp only [mem_filter] at ht
        rw [ite_eq_left (by omega : a0 + a1 * (t : ℤ) ≤ 0), mul_zero]
    rw [h0, add_zero]
    have hf : (Ico t0 t1).filter (fun t : ℕ => 0 < a0 + a1 * (t : ℤ)) = Ico a b := by
      ext t; simp only [mem_filter]; constructor
      · rintro ⟨ht, hp⟩; exact (hiff t ht).mp hp
      · intro ht
        have ht0 : t ∈ Ico t0 t1 := by simp only [mem_Ico] at ht ⊢; omega
        exact ⟨ht0, (hiff t ht0).mpr ht⟩
    rw [hf]; refine sum_congr rfl fun t ht => ?_
    have ht0 : t ∈ Ico t0 t1 := by simp only [mem_Ico] at ht ⊢; omega
    have := (hiff t ht0).mpr ht
    rw [ite_eq_right (by omega : ¬(a0 + a1 * (t : ℤ) ≤ 0))]
  rw [hsum_eq]
  split_ifs with hba
  · simp [Ico_eq_empty_of_le hba]
  · let m := b - a
    have hbij : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * evalQ5 q (a0 + a1 * (t : ℤ)) =
        ∑ k ∈ range m, (wt0 + wt1 * ((a : ℤ) + (k : ℤ))) *
          evalQ5 q (a0 + a1 * ((a : ℤ) + (k : ℤ))) := by
      refine sum_bij (fun t _ => t - a) ?_ ?_ ?_ ?_
      · intro t ht; simp only [mem_Ico, mem_range, m] at ht ⊢; omega
      · intro t1 h1 t2 h2 he; simp only [mem_Ico] at h1 h2; omega
      · intro k hk; simp only [mem_range] at hk; exact ⟨a + k, mem_Ico.mpr (by omega), by omega⟩
      · intro t ht; simp only [mem_Ico] at ht
        rw [show (a : ℤ) + ((t - a : ℕ) : ℤ) = (t : ℤ) by omega]
    rw [hbij]
    have ⟨s1, s2, s3, s4, s5, s6⟩ := sumPow_ids m
    have hexp : ∀ k : ℕ,
        (wt0 + wt1 * ((a : ℤ) + (k : ℤ))) * evalQ5 q (a0 + a1 * ((a : ℤ) + (k : ℤ))) =
          let u := a0 + a1 * (a : ℤ); let w := wt0 + wt1 * (a : ℤ)
          let q0 := q.1; let q1 := q.2.1; let q2 := q.2.2.1
          let q3 := q.2.2.2.1; let q4 := q.2.2.2.2.1; let q5 := q.2.2.2.2.2
          let u2 := u * u; let u3 := u2 * u; let u4 := u3 * u; let u5 := u4 * u
          let v1 := a1; let v2 := v1 * v1; let v3 := v2 * v1; let v4 := v3 * v1; let v5 := v4 * v1
          let p0 := q0 + q1 * u + q2 * u2 + q3 * u3 + q4 * u4 + q5 * u5
          let p1 := v1 * (q1 + 2 * q2 * u + 3 * q3 * u2 + 4 * q4 * u3 + 5 * q5 * u4)
          let p2 := v2 * (q2 + 3 * q3 * u + 6 * q4 * u2 + 10 * q5 * u3)
          let p3 := v3 * (q3 + 4 * q4 * u + 10 * q5 * u2)
          let p4 := v4 * (q4 + 5 * q5 * u)
          let p5 := v5 * q5
          w * (p0 + p1 * (k : ℤ) + p2 * (k : ℤ) ^ 2 + p3 * (k : ℤ) ^ 3 +
            p4 * (k : ℤ) ^ 4 + p5 * (k : ℤ) ^ 5) +
          wt1 * (p0 * (k : ℤ) + p1 * (k : ℤ) ^ 2 + p2 * (k : ℤ) ^ 3 + p3 * (k : ℤ) ^ 4 +
            p4 * (k : ℤ) ^ 5 + p5 * (k : ℤ) ^ 6) := fun _ => by dsimp only [evalQ5]; ring
    have hcongr : ∑ k ∈ range m, (wt0 + wt1 * ((a : ℤ) + (k : ℤ))) *
        evalQ5 q (a0 + a1 * ((a : ℤ) + (k : ℤ))) =
        ∑ k ∈ range m,
          let u := a0 + a1 * (a : ℤ); let w := wt0 + wt1 * (a : ℤ)
          let q0 := q.1; let q1 := q.2.1; let q2 := q.2.2.1
          let q3 := q.2.2.2.1; let q4 := q.2.2.2.2.1; let q5 := q.2.2.2.2.2
          let u2 := u * u; let u3 := u2 * u; let u4 := u3 * u; let u5 := u4 * u
          let v1 := a1; let v2 := v1 * v1; let v3 := v2 * v1; let v4 := v3 * v1; let v5 := v4 * v1
          let p0 := q0 + q1 * u + q2 * u2 + q3 * u3 + q4 * u4 + q5 * u5
          let p1 := v1 * (q1 + 2 * q2 * u + 3 * q3 * u2 + 4 * q4 * u3 + 5 * q5 * u4)
          let p2 := v2 * (q2 + 3 * q3 * u + 6 * q4 * u2 + 10 * q5 * u3)
          let p3 := v3 * (q3 + 4 * q4 * u + 10 * q5 * u2)
          let p4 := v4 * (q4 + 5 * q5 * u)
          let p5 := v5 * q5
          (w * p0 + (w * p1 + wt1 * p0) * (k : ℤ) + (w * p2 + wt1 * p1) * (k : ℤ) ^ 2
            + (w * p3 + wt1 * p2) * (k : ℤ) ^ 3 + (w * p4 + wt1 * p3) * (k : ℤ) ^ 4
            + (w * p5 + wt1 * p4) * (k : ℤ) ^ 5 + wt1 * p5 * (k : ℤ) ^ 6) :=
      sum_congr rfl fun k _ => by dsimp only [evalQ5]; ring
    rw [hcongr]
    dsimp only
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
      s1, s2, s3, s4, s5, s6]
    ring

@[inline] def sF (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  polySumQ5 (if hi then qFhi else qFlo) a0 a1 t0 t1 wt0 wt1
@[inline] def sP (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  polySumQ5 (if hi then qPhi else qPlo) a0 a1 t0 t1 wt0 wt1
@[inline] def sFS (s : ℕ) (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool)
    (wsum : Bool := false) : ℤ :=
  let q := if wsum then (if hi then qFwHi s else qFwLo s)
           else (if hi then qFsumHi s else qFsumLo s)
  polySumQ5 q a0 a1 t0 t1 wt0 wt1
@[inline] def sHS (s : ℕ) (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  polySumQ5 (if hi then qHsumHi s else qHsumLo s) a0 a1 t0 t1 wt0 wt1
@[inline] def sGS (s : ℕ) (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  polySumQ5 (if hi then qGsumHi s else qGsumLo s) a0 a1 t0 t1 wt0 wt1

def sIprogF (s : ℕ) (off0 off1 lo0 lo1 hi0 hi1 : ℤ) (t0 t1 : ℕ) (hi : Bool) : ℤ :=
  let (a, b) := clipPos (hi0 - lo0) (hi1 - lo1) t0 t1
  if b ≤ a then 0
  else sFS s ((s : ℤ) * (hi0 - 1) + off0) ((s : ℤ) * hi1 + off1) a b 1 0 hi
     - sFS s ((s : ℤ) * (lo0 - 1) + off0) ((s : ℤ) * lo1 + off1) a b 1 0 (!hi)

def sIprogH (s : ℕ) (off0 off1 lo0 lo1 hi0 hi1 : ℤ) (t0 t1 : ℕ) (hi : Bool) : ℤ :=
  let (a, b) := clipPos (hi0 - lo0) (hi1 - lo1) t0 t1
  if b ≤ a then 0
  else sHS s ((s : ℤ) * (hi0 - 1) + off0) ((s : ℤ) * hi1 + off1) a b 1 0 hi
     - sHS s ((s : ℤ) * (lo0 - 1) + off0) ((s : ℤ) * lo1 + off1) a b 1 0 (!hi)

def sIprogG (s : ℕ) (off0 off1 lo0 lo1 hi0 hi1 : ℤ) (t0 t1 : ℕ) (hi : Bool) : ℤ :=
  let (a, b) := clipPos (hi0 - lo0) (hi1 - lo1) t0 t1
  if b ≤ a then 0
  else sGS s ((s : ℤ) * (hi0 - 1) + off0) ((s : ℤ) * hi1 + off1) a b 1 0 hi
     - sGS s ((s : ℤ) * (lo0 - 1) + off0) ((s : ℤ) * lo1 + off1) a b 1 0 (!hi)

def sDprogF (s : ℕ) (off lo b0 b1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  sFS s (off - (s : ℤ) * lo) 0 t0 t1 wt0 wt1 hi
    - sFS s (off - (s : ℤ) * b0) (-(s : ℤ) * b1) t0 t1 wt0 wt1 (!hi)

def sDwprogF (s : ℕ) (off lo hi0 hi1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  let (a, b) := clipPos (hi0 - lo) hi1 t0 t1
  if b ≤ a then 0
  else
    let n : ℤ := off - (s : ℤ) * lo
    if n ≤ 0 then 0
    else
      let m0 : ℤ := hi0 - lo; let m1 : ℤ := hi1
      let fsn := evalQ5 (if hi then qFsumHi s else qFsumLo s) n
      let fwsn := evalQ5 (if hi then qFwLo s else qFwHi s) n
      let cnt : ℤ := (b - a : ℕ)
      let s1 := cnt * (cnt - 1) / 2
      let s2 := cnt * (cnt - 1) * (2 * cnt - 1) / 6
      let c0 := (wt0 + wt1 * (a : ℤ)) * (m0 + m1 * (a : ℤ))
      let c1 := (wt0 + wt1 * (a : ℤ)) * m1 + wt1 * (m0 + m1 * (a : ℤ))
      let c2 := wt1 * m1
      fsn * (c0 * cnt + c1 * s1 + c2 * s2)
        - fwsn * ((wt0 + wt1 * (a : ℤ)) * cnt + wt1 * s1)
        + sFS s (n - (s : ℤ) * m0) (-(s : ℤ) * m1) a b wt0 wt1 hi true

def sRawLoss (b0 b1 B : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  let lo : ℤ := if B < 0 then 0 else B / 3 + 1
  let (a, b) := clipPos (b0 - lo) b1 t0 t1
  if b ≤ a then 0
  else
    (sF b0 b1 a b wt0 wt1 hi - sF lo 0 a b wt0 wt1 (!hi))
      - (sDprogF 2 (B + 1) lo b0 b1 a b wt0 wt1 (!hi) - sDprogF 2 (B - 2) lo b0 b1 a b wt0 wt1 hi)
      + (sDprogF 5 (2 * B) lo b0 b1 a b wt0 wt1 hi -
          sDprogF 5 (2 * B - 3) lo b0 b1 a b wt0 wt1 (!hi))
      - (sDprogF 8 (3 * B - 2) lo b0 b1 a b wt0 wt1 (!hi) -
          sDprogF 8 (3 * B - 3) lo b0 b1 a b wt0 wt1 hi)

def sLoss (b0 b1 c B : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  let r := sRawLoss b0 b1 B t0 t1 wt0 wt1 hi
  let sh : ℤ := 3 * (c + 1)
  let (a, b) := clipPos (b0 - sh) b1 t0 t1
  if b ≤ a then r else r - sRawLoss (b0 - sh) b1 (B - 8 * (c + 1)) a b wt0 wt1 (!hi)

def sRawPrefix (b0 b1 B : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  let lo : ℤ := if B < 0 then 0 else B / 3 + 1
  let (a, b) := clipPos (b0 - (lo + 1)) b1 t0 t1
  if b ≤ a then 0
  else
    let cnt : ℤ := (b - a : ℕ)
    let s1 := cnt * (cnt - 1) / 2
    let s2 := cnt * (cnt - 1) * (2 * cnt - 1) / 6
    let pl := if lo + 1 ≤ 0 then 0 else evalQ5 (if hi then qPlo else qPhi) (lo + 1)
    let fl := if lo ≤ 0 then 0 else evalQ5 (if hi then qFlo else qFhi) lo
    let t0a := sP b0 b1 a b wt0 wt1 hi
    let t0b := pl * ((wt0 + wt1 * (a : ℤ)) * cnt + wt1 * s1)
    let c0 := (wt0 + wt1 * (a : ℤ)) * (b0 - 1 - lo + b1 * (a : ℤ))
    let c1 := (wt0 + wt1 * (a : ℤ)) * b1 + wt1 * (b0 - 1 - lo + b1 * (a : ℤ))
    let c2 := wt1 * b1
    let t0c := fl * (c0 * cnt + c1 * s1 + c2 * s2)
    let h0 := b0 - 1
    let t1v := sDwprogF 2 (B + 1) lo h0 b1 a b wt0 wt1 (!hi) -
      sDwprogF 2 (B - 2) lo h0 b1 a b wt0 wt1 hi
    let t2v := sDwprogF 5 (2 * B) lo h0 b1 a b wt0 wt1 hi -
      sDwprogF 5 (2 * B - 3) lo h0 b1 a b wt0 wt1 (!hi)
    let t3v := sDwprogF 8 (3 * B - 2) lo h0 b1 a b wt0 wt1 (!hi) -
      sDwprogF 8 (3 * B - 3) lo h0 b1 a b wt0 wt1 hi
    (t0a - t0b - t0c) - t1v + t2v - t3v

def sPrefix (b0 b1 c B : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  let r := sRawPrefix b0 b1 B t0 t1 wt0 wt1 hi
  let sh : ℤ := 3 * (c + 1)
  let (a, b) := clipPos (b0 - sh) b1 t0 t1
  if b ≤ a then r else r - sRawPrefix (b0 - sh) b1 (B - 8 * (c + 1)) a b wt0 wt1 (!hi)

def sCount (fn : ℤ → ℤ → ℕ → ℕ → ℤ → ℤ → Bool → ℤ)
    (tc0 tc1 j0 j1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  let (a, b) := clipPos j0 j1 t0 t1
  if b ≤ a then 0
  else
    let u0 := j0 - tc0 - 1; let u1 := j1 - tc1
    let w0 := u0 - tc0 - 2; let w1 := u1 - tc1
    fn j0 j1 a b wt0 wt1 hi
      - (fn u0 u1 a b wt0 wt1 (!hi) + fn (u0 - 1) u1 a b wt0 wt1 (!hi)
        + fn (u0 - 2) u1 a b wt0 wt1 (!hi))
      + (fn w0 w1 a b wt0 wt1 hi + fn (w0 - 1) w1 a b wt0 wt1 hi + fn (w0 - 2) w1 a b wt0 wt1 hi)
      - fn (w0 - tc0 - 3) (w1 - tc1) a b wt0 wt1 (!hi)

def sCapped (fn : ℤ → ℤ → ℕ → ℕ → ℤ → ℤ → Bool → ℤ)
    (tc0 tc1 j0 j1 c : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool) : ℤ :=
  let tot := sCount fn tc0 tc1 j0 j1 t0 t1 wt0 wt1 hi
  let (a, b) := clipPos (tc0 - c) tc1 t0 t1
  if b ≤ a then tot else tot - sCount fn (tc0 - c - 1) tc1 (j0 - 3 * (c + 1)) j1 a b wt0 wt1 (!hi)

def sOmitted (tc0 tc1 m T0 T1 lo0 lo1 hi0 hi1 : ℤ) (t0 t1 : ℕ) (hi : Bool) : ℤ :=
  if t1 ≤ t0 then 0
  else
    let (p1, p2) := splitLe lo0 lo1 (T0 - tc0) (T1 - tc1) t0 t1
    let firstOn := fun (u0 u1 : ℕ) (a0 a1 : ℤ) =>
      let (pa, pb) := clipPos (hi0 - a0) (hi1 - a1) u0 u1
      if pb ≤ pa then 0
      else
        let (le, gt) := splitLe hi0 hi1 (tc0 + 1) tc1 pa pb
        let tLe := if le.2 ≤ le.1 then 0
          else sIprogF 4 (-3 * T0) (-3 * T1) a0 a1 hi0 hi1 le.1 le.2 hi
        let tGt := if gt.2 ≤ gt.1 then 0 else
          sIprogF 4 (-3 * T0) (-3 * T1) a0 a1 hi0 hi1 gt.1 gt.2 hi
          - (sIprogF 3 (-2 * T0 - tc0 - 1) (-2 * T1 - tc1) a0 a1 hi0 hi1 gt.1 gt.2 (!hi)
           + sIprogF 3 (-2 * T0 - tc0 - 2) (-2 * T1 - tc1) a0 a1 hi0 hi1 gt.1 gt.2 (!hi)
           + sIprogF 3 (-2 * T0 - tc0 - 3) (-2 * T1 - tc1) a0 a1 hi0 hi1 gt.1 gt.2 (!hi))
          + (sIprogF 2 (-T0 - 2 * tc0 - 3) (-T1 - 2 * tc1) a0 a1 hi0 hi1 gt.1 gt.2 hi
           + sIprogF 2 (-T0 - 2 * tc0 - 4) (-T1 - 2 * tc1) a0 a1 hi0 hi1 gt.1 gt.2 hi
           + sIprogF 2 (-T0 - 2 * tc0 - 5) (-T1 - 2 * tc1) a0 a1 hi0 hi1 gt.1 gt.2 hi)
          - (sP (hi0 - 3 * tc0 - 5) (hi1 - 3 * tc1) gt.1 gt.2 1 0 (!hi)
           - sP (a0 - 3 * tc0 - 5) (a1 - 3 * tc1) gt.1 gt.2 1 0 hi)
        tLe + tGt
    let tFirst := firstOn p1.1 p1.2 (T0 - tc0) (T1 - tc1) + firstOn p2.1 p2.2 lo0 lo1
    let rm0 := (4 * tc0 + 3 - m) / 2 + 1; let rm1 := 2 * tc1
    let (m1, m2) := splitLe lo0 lo1 rm0 rm1 t0 t1
    let gOn := fun (u0 u1 : ℕ) (mx0 mx1 : ℤ) =>
      if u1 ≤ u0 then 0
      else
        let (n1, n2) := splitLe hi0 hi1 mx0 mx1 u0 u1
        let go := fun (v0 v1 : ℕ) (md0 md1 : ℤ) =>
          if v1 ≤ v0 then 0
          else
            let cc0 := m - 4 * tc0 - 3; let cc1 := -4 * tc1
            sIprogG 4 cc0 cc1 lo0 lo1 md0 md1 v0 v1 hi
              - sIprogG 12 (cc0 - 8 * T0) (cc1 - 8 * T1) lo0 lo1 md0 md1 v0 v1 (!hi)
              + sIprogG 2 0 0 md0 md1 hi0 hi1 v0 v1 hi
              - sIprogG 10 (-8 * T0) (-8 * T1) md0 md1 hi0 hi1 v0 v1 (!hi)
        go n1.1 n1.2 hi0 hi1 + go n2.1 n2.2 mx0 mx1
    let tG := gOn m1.1 m1.2 rm0 rm1 + gOn m2.1 m2.2 lo0 lo1
    let tH := -sIprogH 1 (-tc0 - 1) (-tc1) lo0 lo1 hi0 hi1 t0 t1 (!hi)
              + sIprogH 3 (-tc0 - 1 - 2 * T0) (-tc1 - 2 * T1) lo0 lo1 hi0 hi1 t0 t1 hi
    tFirst + tG + tH

def sDiscarded (tc0 tc1 m T0 T1 c lo0 lo1 hi0 hi1 : ℤ) (t0 t1 : ℕ) (hi : Bool) : ℤ :=
  let (a, b) := clipPos (hi0 - lo0) (hi1 - lo1) t0 t1
  if b ≤ a then 0
  else
    let (x1, x2) := splitLe lo0 lo1 (T0 - c) T1 a b
    let onMx := fun (u0 u1 : ℕ) (mx0 mx1 : ℤ) =>
      if u1 ≤ u0 then 0
      else
        let (s1, s2) := splitLe hi0 hi1 mx0 mx1 u0 u1
        let onSp := fun (v0 v1 : ℕ) (sp0 sp1 : ℤ) =>
          if v1 ≤ v0 then 0
          else
            let om := sOmitted tc0 tc1 m T0 T1 sp0 sp1 hi0 hi1 v0 v1 hi
            let (pa, pb) := clipPos (tc0 - c) tc1 v0 v1
            let sub := if pb ≤ pa then 0 else
              sCount sP (tc0 - c - 1) tc1 (hi0 - 3 * (c + 1)) hi1 pa pb 1 0 (!hi)
                - sCount sP (tc0 - c - 1) tc1 (sp0 - 3 * (c + 1)) sp1 pa pb 1 0 hi
            let rm0 := (4 * tc0 + 3 - m) / 2 + 1; let rm1 := 2 * tc1
            let (m1, m2) := splitLe lo0 lo1 rm0 rm1 v0 v1
            let gOn := fun (w0 w1 : ℕ) (mx20 mx21 : ℤ) =>
              if w1 ≤ w0 then 0
              else
                let (n1, n2) := splitLe sp0 sp1 mx20 mx21 w0 w1
                let go := fun (q0 q1 : ℕ) (md0 md1 : ℤ) =>
                  if q1 ≤ q0 then 0
                  else
                    let bb0 := m - 4 * tc0 - 3; let bb1 := -4 * tc1
                    sIprogG 4 bb0 bb1 lo0 lo1 md0 md1 q0 q1 hi
                      - sIprogG 4 (bb0 - 8 * (c + 1)) bb1 lo0 lo1 md0 md1 q0 q1 (!hi)
                      + sIprogG 2 0 0 md0 md1 sp0 sp1 q0 q1 hi
                      - sIprogG 2 (-8 * (c + 1)) 0 md0 md1 sp0 sp1 q0 q1 (!hi)
                go n1.1 n1.2 sp0 sp1 + go n2.1 n2.2 mx20 mx21
            let tG := gOn m1.1 m1.2 rm0 rm1 + gOn m2.1 m2.2 lo0 lo1
            let tH1 := -sIprogH 1 (-tc0 - 1) (-tc1) lo0 lo1 sp0 sp1 v0 v1 (!hi)
                       + sIprogH 1 (-tc0 - 1 - 2 * (c + 1)) (-tc1) lo0 lo1 sp0 sp1 v0 v1 hi
            let rt0 := (4 * tc0 + 4 * T0 + 4 * c + 3 - m) / 8 + 1
            let rt1 := (tc1 + T1) / 2
            let (w1, w2) := splitLe (tc0 + c + 3) tc1 rt0 rt1 v0 v1
            let hOn := fun (z0 z1 : ℕ) (mn0 mn1 : ℤ) =>
              if z1 ≤ z0 then 0
              else
                let (y1, y2) := splitLe hi0 hi1 mn0 mn1 z0 z1
                let ho := fun (q0 q1 : ℕ) (tp0 tp1 : ℤ) =>
                  if q1 ≤ q0 then 0
                  else
                    let (e1, e2) := splitLe tp0 tp1 sp0 sp1 q0 q1
                    let tTs := sIprogH 3 (-2 * T0 - c) (-2 * T1) lo0 lo1 tp0 tp1 e1.1 e1.2 hi
                             + sIprogH 3 (-2 * T0 - c) (-2 * T1) lo0 lo1 sp0 sp1 e2.1 e2.2 hi
                    tTs + sIprogH 2 (-T0 - 2 * c - 1) (-T1) sp0 sp1 tp0 tp1 q0 q1 hi
                        - sIprogH 3 (-2 * T0 - 2 * c - 1) (-2 * T1) lo0 lo1 tp0 tp1 q0 q1 (!hi)
                ho y1.1 y1.2 hi0 hi1 + ho y2.1 y2.2 mn0 mn1
            let tH2 := hOn w1.1 w1.2 (tc0 + c + 3) tc1 + hOn w2.1 w2.2 rt0 rt1
            om - sub + tG + tH1 + tH2
        onSp s1.1 s1.2 hi0 hi1 + onSp s2.1 s2.2 mx0 mx1
    onMx x1.1 x1.2 (T0 - c) T1 + onMx x2.1 x2.2 lo0 lo1

/-- Fast tail-recursive `Finset.sum (range n)` for `decide +kernel`. -/
def sumRangeZ (f : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | n + 1, acc => sumRangeZ f n (acc + f n)

theorem sumRangeZ_eq (f : ℕ → ℤ) (n : ℕ) (acc : ℤ) :
    sumRangeZ f n acc = acc + ∑ r ∈ range n, f r := by
  induction n generalizing acc with
  | zero => simp [sumRangeZ]
  | succ k ih => rw [sumRangeZ, ih, sum_range_succ]; ring

def sumLayerSegEM (m W c B : ℕ) (bConst fstConst : Bool) (u w a0 p : ℕ) : ℤ :=
  if w ≤ u then 0
  else
    sumRangeZ (fun r =>
      let ts : ℤ := (u + r : ℕ)
      let cnt := (w - 1 - (u + r)) / 24 + 1
      let b0 : ℤ := if bConst then (W + 1 : ℕ) else ((B + u + r) / 3 + 1 : ℕ)
      let b1 : ℤ := if bConst then 0 else 8
      let f0 : ℤ := if fstConst then 1 else ts - (m : ℤ) + 1
      let f1 : ℤ := if fstConst then 0 else 24
      let h0 : ℤ := (a0 + (p * r) / 24 : ℕ)
      let h1 : ℤ := p
      let T0 : ℤ := b0 - (m : ℤ) + ts
      let T1 : ℤ := b1 + 24
      let M0 : ℤ := (m : ℤ) + h0 - ts
      let M1 : ℤ := h1 - 24
      sCapped sP ts 24 M0 M1 c 0 cnt 1 0 true
        - sPrefix M0 M1 c B 0 cnt 1 0 false
        - sDiscarded ts 24 m T0 T1 c f0 f1 h0 h1 0 cnt false
        + sCapped sF ts 24 b0 b1 c 0 cnt (b0 - h0) (b1 - h1) true
        - sLoss b0 b1 c B 0 cnt (b0 - h0) (b1 - h1) false
        - sCapped sP ts 24 b0 b1 c 0 cnt 1 0 false
        + sPrefix b0 b1 c B 0 cnt 1 0 true
        - sPrefix f0 f1 c B 0 cnt 1 0 false
        + sCapped sP ts 24 h0 h1 c 0 cnt 1 0 true) (min 24 (w - u)) 0

def sumPreEM (m W c B tT : ℕ) : ℤ :=
  if tT = 0 then 0
  else
    let tB := min tT (3 * W + 3 - B)
    let p1 := sumRangeZ (fun r =>
      let cnt := (tB - 1 - r) / 3 + 1
      let b0 : ℤ := ((B + r) / 3 + 1 : ℕ)
      sCapped sF r 3 b0 1 c 0 cnt ((m : ℤ) - r) (-3) true
        - sLoss b0 1 c B 0 cnt ((m : ℤ) - r) (-3) false) (min 3 tB) 0
    let p2 := if tT ≤ tB then 0 else
      let b0 : ℤ := (W + 1 : ℕ)
      sCapped sF 0 1 b0 0 c tB tT (m : ℤ) (-1) true
        - sLoss b0 0 c B tB tT (m : ℤ) (-1) false
    p1 + p2

/-- Returns `(hits_lo * D, moment_hi * D)` over `t ∈ [0, v + 1)`. -/
def sumSourceEM (W v c B : ℕ) : ℤ × ℤ :=
  let tCut := min (v + 1) (3 * W + 3 - B)
  let h1 := sumRangeZ (fun r =>
    let cnt := (tCut - 1 - r) / 3 + 1
    let b0 : ℤ := ((B + r) / 3 + 1 : ℕ)
    sCapped sF r 3 b0 1 c 0 cnt 1 0 false - sLoss b0 1 c B 0 cnt 1 0 true) (min 3 tCut) 0
  let m1 := sumRangeZ (fun r =>
    let cnt := (tCut - 1 - r) / 3 + 1
    let b0 : ℤ := ((B + r) / 3 + 1 : ℕ)
    sCapped sF r 3 b0 1 c 0 cnt r 3 true - sLoss b0 1 c B 0 cnt r 3 false) (min 3 tCut) 0
  let h2 := if v + 1 ≤ tCut then 0 else
    sCapped sF 0 1 (W + 1 : ℕ) 0 c tCut (v + 1) 1 0 false
      - sLoss (W + 1 : ℕ) 0 c B tCut (v + 1) 1 0 true
  let m2 := if v + 1 ≤ tCut then 0 else
    sCapped sF 0 1 (W + 1 : ℕ) 0 c tCut (v + 1) 0 1 true
      - sLoss (W + 1 : ℕ) 0 c B tCut (v + 1) 0 1 false
  (h1 + h2, m1 + m2)

#print axioms F_bounds
#print axioms H_bounds
#print axioms G_bounds
#print axioms P_bounds
#print axioms FsumZ_bounds
#print axioms HsumZ_bounds
#print axioms GsumZ_bounds
#print axioms FwsumZi_bounds
#print axioms polySumQ5_eq_sum
end ProximityGap.TiltedHilbertEM
