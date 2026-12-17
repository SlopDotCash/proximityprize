/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX - License - Identifier: MIT OR Apache - 2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite certificates for the common - agreement quotient

These are arithmetic statements. The normalization, quotient descent,
constant - weight packing, and shared - label bounds are written in the
companion note; they are not asserted as hypotheses - free Lean applications.
-/

namespace ProximityGap.CommonAgreementBudget

open Finset

def budget : ℕ := 154095187621958656428822154526901524485

def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Three constant-weight packing bounds at q=d+c+L sites. -/
def packing (d c L : ℕ) : ℕ :=
  if c < L then 1 else
  min (binom (d + c + L) (d + 1) / binom (d + L) (d + 1))
    (min (binom (d + c + L) (c - L + 1) / binom c (L - 1))
      (binom (d + c + L) c /
        (∑ j ∈ range ((L - 1) / 2 + 1), binom c j * binom (d + L) j)))

private def packCheck (S L ceiling d : ℕ) : Bool :=
  decide (packing (d + 1) (S - 1 - d) L ≤ ceiling)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction enumerates a finite table of binomial inequalities.
theorem packing_boundaries :
    (List.range 185).all (packCheck 186 17 16068612283150663260179209009122267408) = true ∧
    (List.range 139).all (packCheck 140 3 144749950953333286719520525668158497445) = true ∧
    (List.range 141).all (packCheck 142 4 83645778279028818780219197507736072510) = true ∧
    (List.range 133).all (packCheck 134 2 86218923998960285726185640663701108500) = true := by
  decide +kernel

theorem gap_seventeen_safe {d c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (hs : d + c = 186) : packing d c 17 < budget := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have h := of_decide_eq_true (show decide _ = true from
    List.all_eq_true.mp packing_boundaries.1 k (List.mem_range.mpr (by omega)))
  change packing (k + 1) (186 - 1 - k) 17 ≤ 16068612283150663260179209009122267408 at h
  have he : 186 - 1 - k = c := by omega
  rw [he] at h
  exact h.trans_lt (by decide)

/-- At combined affine dimension 133, multiply either family by all
parameter polynomials of degree at most L - 1. The error - side numerator
retains BOTH copies of L - 1 (including the received - word multiples). -/
def rankCap (r d c L : ℕ) : ℕ :=
  let s := 133 - r
  min (binom 133 r)
    (min (binom (r + c + L - 1) r / binom (r + L - 1) r)
      (binom (s + d + 2 * L - 1) s / binom (s + L - 1) s))

private def rankCheck (S L ceiling r d : ℕ) : Bool :=
  decide (1 ≤ r ∧ r ≤ 132 ∧ 1 ≤ d ∧ r ≤ d + 1 ∧ 133 - r ≤ S - d →
    rankCap r d (S - d) L ≤ ceiling)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction enumerates a finite table of binomial inequalities.
theorem rank_boundaries :
    (List.range 134).all (fun r => (List.range 187).all
      (rankCheck 186 10 62001106927676536445469462627786083020 r)) = true ∧
    (List.range 134).all (fun r => (List.range 146).all
      (rankCheck 145 3 141796436291674124915587402575207279900 r)) = true ∧
    (List.range 134).all (fun r => (List.range 137).all
      (rankCheck 136 2 86218923998960285726185640663701108500 r)) = true := by
  decide +kernel

private def tightCheck (r d : ℕ) : Bool :=
  decide (1 ≤ r ∧ r ≤ 132 ∧ 1 ≤ d ∧ r ≤ d + 1 ∧ 133 - r ≤ 137 - d →
    rankCap r d (137 - d) 2 ≤ budget ∨ (r=66 ∧ d=67) ∨ (r=67 ∧ d=68))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction enumerates a finite table of binomial inequalities.
theorem tight_profiles :
    (List.range 134).all (fun r => (List.range 138).all (tightCheck r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction enumerates a finite table of binomial inequalities.
theorem surviving_envelopes :
    rankCap 66 67 70 2 = 161612775849962579844093647570028073800 ∧
    rankCap 67 68 69 2 = 161612775849962579844093647570028073800 ∧
    budget < rankCap 68 91 95 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction enumerates a finite table of binomial inequalities.
/-- The packing envelope alone stops at intrinsic total degree 135. -/
theorem first_packing_survivor :
    packing 67 68 2 = 168742751255107987778391896727529312350 ∧
    budget < packing 67 68 2 := by decide +kernel

/-- The known combined-dimension floor forces quotient agreement gap at
least two whenever both series use the same parameter of height h. -/
theorem height_below_gap {d c h : ℕ} (hs : 132 ≤ d + c)
    (hd : d * h ≤ 536870911) (hc : c * h ≤ 524287869) : h < 12583044 := by
  by_contra hn
  have hh : 12583044 ≤ h := by omega
  have hdm := (Nat.mul_le_mul_left d hh).trans hd
  have hcm := (Nat.mul_le_mul_left c hh).trans hc
  omega

/-- The integer height interval forced by gap two and the first tight profile. -/
theorem first_tight_height {h : ℕ} (hg : 12583044 ≤ 2 * h)
    (hd : 67 * h ≤ 536870911) (hc : 70 * h ≤ 524287869) :
    6291522 ≤ h ∧ h ≤ 7489826 := by omega

theorem second_tight_height {h : ℕ} (hg : 12583044 ≤ 2 * h)
    (hd : 68 * h ≤ 536870911) (hc : 69 * h ≤ 524287869) :
    6291522 ≤ h ∧ h ≤ 7598374 := by omega

#print axioms binom_eq
#print axioms packing_boundaries
#print axioms gap_seventeen_safe
#print axioms rank_boundaries
#print axioms tight_profiles
#print axioms surviving_envelopes
#print axioms first_packing_survivor
#print axioms height_below_gap
#print axioms first_tight_height
#print axioms second_tight_height

end ProximityGap.CommonAgreementBudget
