/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ExchangedColumns
import Mathlib.Data.Nat.Choose.Basic

/-!
# Parity weights for exchanged triples

At length 2h the complement of a marked set has e = h - 2 sites. The
complement of a column has e - 1. Their respective even counts are r and j.
The hypotheses below are the incidence counts and neighbor degree estimates
of §§1–4 of `exchanged-hits.md`. The finite ratio-product census is external.
-/

namespace ProximityGap.ExchangeBudget

open Finset ExchangedColumns

def scale : ℕ := 2^160

def occupied (h : ℕ) : ℕ :=
  let e := h - 2
  e + (h + 2) * (e * (e - 1) / 2)

def withinParity (h s : ℕ) : ℕ :=
  let g := h / 8
  4 * s * (s - 1) - 2 * (s - 2 * g) - 8 * (s - 4 * g) - 2 * (s - 6 * g)

def degree (h r : ℕ) : ℕ :=
  let s := h - 2 - r
  (6 * r * s + withinParity h r + withinParity h s) / 2

def weight (h r : ℕ) : ℕ :=
  let d := 2 * occupied h - 9 * degree h r
  (2 * scale + d - 1) / d

def cap (h j : ℕ) : ℕ :=
  max (max (weight h (j - 1)) (weight h j))
      (max (weight h (j + 1)) (weight h (min (h - 2) (j + 2))))

private def binomial (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

private theorem binomial_eq (n k : ℕ) : binomial n k = n.choose k := by
  unfold binomial
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

private def total (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => total h j + binomial h j * binomial h (h - 3 - j) * cap h j

private theorem total_eq (h t : ℕ) : total h t =
    ∑ j ∈ range t, h.choose j * h.choose (h - 3 - j) * cap h j := by
  induction t with
  | zero => simp [total]
  | succ t ih => rw [total, ih, binomial_eq, binomial_eq, sum_range_succ]

def check (h limit : ℕ) : Bool :=
  (List.range (h - 2 + 1)).all (fun r =>
    decide (9 * degree h r ≤ 2 * occupied h ∧
      2 * scale ≤ (2 * occupied h - 9 * degree h r) * weight h r)) &&
  decide (total h (h - 2) / scale = limit)

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem at64 : check 32 172485915256866 = true := by decide +kernel

theorem at128 : check 64 218670697233063495179375049609398 = true := by decide +kernel

private theorem cap_bound {h j r : ℕ} (hr : r ≤ h - 2)
    (hl : j ≤ r + 1) (hu : r ≤ j + 2) : weight h r ≤ cap h j := by
  have cases : r = j - 1 ∨ r = j ∨ r = j + 1 ∨ r = min (h - 2) (j + 2) := by omega
  unfold cap
  rcases cases with he | he | he | he <;> rw [he] <;> omega

variable {ι κ : Type*} [DecidableEq ι]

/-- Supplied incidence data for e + 1 parity classes of members. -/
structure Incidence (h : ℕ) (members : Finset ι) (columns : Finset κ)
    (hits : κ → Finset ι) (near : ι → Finset ι) (r : ι → ℕ) (j : κ → ℕ) : Prop where
  sub : ∀ c ∈ columns, hits c ⊆ members
  row : ∀ i ∈ members, r i ≤ h - 2
  col : ∀ c ∈ columns, j c < h - 2
  shift : ∀ c ∈ columns, ∀ i ∈ hits c, j c ≤ r i + 1 ∧ r i ≤ j c + 2
  mass : ∀ t ∈ range (h - 2),
    (columns.filter fun c => j c = t).card = h.choose t * h.choose (h - 3 - t)
  size : ∀ i ∈ members, (columns.filter fun c => i ∈ hits c).card = occupied h
  deg : ∀ i ∈ members, (near i).card ≤ degree h (r i)
  cover : ∀ i ∈ members, ∀ c ∈ columns, i ∈ hits c → (hits c).erase i ⊆ near i
  pair : ∀ i ∈ members, ∀ l ∈ near i,
    ((columns.filter fun c => i ∈ hits c).filter fun c => l ∈ hits c).card ≤ 9

/-- Bound the list size directly from the incidence estimates, using the checked
rounded weights for every member and the prescribed column histogram. -/
theorem bound {h limit : ℕ} {members : Finset ι} {columns : Finset κ}
    {hits : κ → Finset ι} {near : ι → Finset ι} {r : ι → ℕ} {j : κ → ℕ}
    (test : check h limit = true) (I : Incidence h members columns hits near r j) :
    members.card ≤ limit := by
  simp only [check, Bool.and_eq_true] at test
  obtain ⟨rows, lim⟩ := test
  have weights := List.all_eq_true.mp rows
  have htotal : ∑ c ∈ columns, cap h (j c) = total h (h - 2) := by
    have maps : ∀ c ∈ columns, j c ∈ range (h - 2) :=
      fun c hc => mem_range.mpr (I.col c hc)
    rw [← sum_fiberwise_of_maps_to maps, total_eq]
    refine sum_congr rfl fun t ht => ?_
    calc
      _ = ∑ _c ∈ columns.filter (fun c => j c = t), cap h t :=
        sum_congr rfl fun c hc => congrArg (cap h) (mem_filter.mp hc).2
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, I.mass t ht]
  have per (i : ι) (hi : i ∈ members) :
      2 * (scale : ℤ) ≤ ∑ c ∈ columns,
        charge (hits c) (fun l => (weight h (r l) : ℤ)) i := by
    have ok := of_decide_eq_true (weights (r i) (List.mem_range.mpr
      (Nat.lt_succ_of_le (I.row i hi))))
    have overlap := excess_bound columns hits i (near i) (degree h (r i))
      (Int.ofNat_le.mpr (I.deg i hi)) (I.cover i hi) (I.pair i hi)
    refine member_charge columns hits _ i (occupied h) (degree h (r i)) _
      (Int.natCast_nonneg _) (congrArg Int.ofNat (I.size i hi)) overlap ?_
    have w := Int.ofNat_le.mpr ok.2
    rw [Int.natCast_mul, Int.natCast_mul, Int.ofNat_sub ok.1, Int.natCast_mul,
      Int.natCast_mul] at w
    exact w
  have b := list_bound members columns hits (fun i => (weight h (r i) : ℤ))
    (fun c => (cap h (j c) : ℤ)) scale I.sub
    (fun _ _ => Int.natCast_nonneg _) (fun _ _ => Int.natCast_nonneg _)
    (fun c hc i hi => Int.ofNat_le.mpr (cap_bound (I.row i (I.sub c hc hi))
      (I.shift c hc i hi).1 (I.shift c hc i hi).2)) per
  rw [← Nat.cast_sum, htotal, ← Int.natCast_mul] at b
  rw [← of_decide_eq_true lim]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < scale)).mpr (Int.ofNat_le.mp b)

#print axioms at64
#print axioms at128
#print axioms bound

end ProximityGap.ExchangeBudget
