/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineLinePencils
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Linarith

/-!
# Odd planes in a near-extremal three-line configuration

The local plane table and the geometric incidence arguments are in
`docs/research/proximity-gap/odd-plane-pencils.md`. This file checks
pencil parity, the three point-price bounds, disjointness from the
costly-line count and the final global inequality.
-/

set_option autoImplicit false

namespace ProximityGap.OddPlanePencils

open Finset AffineLinePencils

/-- The 30 points outside a full pair cannot be partitioned into plane
remainders with just one odd part. -/
theorem odd_partner {ι : Type*} (planes : Finset ι) (size : ι → ℕ) (π : ι)
    (hπ : π ∈ planes) (hs : 3 ≤ size π) (ho : size π % 2 = 1)
    (partition : ∑ j ∈ planes, (size j - 2) = 30) :
    ∃ j ∈ planes, j ≠ π ∧ size j % 2 = 1 := by
  classical
  by_contra h
  have he : 2 ∣ ∑ j ∈ planes.erase π, (size j - 2) := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    have : size j % 2 ≠ 1 := fun hodd => h ⟨j,hj',hne,hodd⟩
    omega
  have := Finset.sum_erase_add _ (fun j => size j - 2) hπ
  omega

/-- Three affine lower bounds on one point payment. -/
theorem site_prices (d : ℕ) (hd : d ∈ Set.Icc 1 15) :
    29*scale/16 ≤ debit d + (scale/4)*(d-1) ∧
    29*scale/12 ≤ debit d + (scale/2)*(d-1) ∧
    25*scale/8 ≤ debit d + scale*(d-1) := by
  obtain ⟨_,_⟩ := hd
  interval_cases d <;> decide

/-- Fixed shares of plane surplus, in units of one full scale.
Only the allowed active profiles are listed. -/
inductive Share : ℕ → ℕ → Prop
  | five : Share 1 (scale/4)
  | six : Share 3 (scale/20)
  | seven : Share 5 0
  | nine (c : ℕ) (hc : c ∈ Set.Icc 6 9) : Share c (3*scale/40)

theorem share_bound (c b : ℕ) (h : Share c b) :
    3*(scale/4) + scale/4*c ≤ price c+b ∧
    (c ≤ 3 → scale/2*c ≤ price c+b) ∧
    (c = 1 → scale*c ≤ price c+b) := by
  cases h with
  | five | six | seven => decide
  | nine c hc =>
    obtain ⟨_,_⟩ := hc
    interval_cases c <;> decide

/-- The local data needed for a full three-site line. Its payment
includes the fixed shares of the surpluses of the active planes. -/
structure Account where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : a ∈ Set.Icc 1 15
  hb : b ∈ Set.Icc 1 15
  hc : c ∈ Set.Icc 1 15

namespace Account

variable (q : Account)

def sites : ℕ := debit q.a + debit q.b + debit q.c

def total : ℕ := (q.a-1) + (q.b-1) + (q.c-1)

variable {ι : Type*} (P : Finset ι) (r s : ι → ℕ)
  (hs : ∀ j ∈ P, Share (r j) (s j)) (hr : ∑ j ∈ P, r j = q.total)

include hs hr in
theorem three_active (hP : 3 ≤ P.card) :
    7*scale + 11*scale/16 ≤ (∑ j ∈ P, (price (r j) + s j)) + q.sites := by
  have h := sum_le_sum (s := P) (fun j hj => (share_bound _ _ (hs j hj)).1)
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← Finset.mul_sum, hr] at h
  have ha := (site_prices q.a q.ha).1
  have hb := (site_prices q.b q.hb).1
  have hc := (site_prices q.c q.hc).1
  norm_num [scale,total,sites] at h ha hb hc ⊢
  linarith only [hP,h,ha,hb,hc]

include hs hr in
theorem outside_large (small : ∀ j ∈ P, r j ≤ 3) :
    7*scale + scale/4 ≤ (∑ j ∈ P, (price (r j) + s j)) + q.sites := by
  have h := sum_le_sum (s := P) (fun j hj => (share_bound _ _ (hs j hj)).2.1 (small j hj))
  rw [← Finset.mul_sum, hr] at h
  have := (site_prices q.a q.ha).2.1
  have := (site_prices q.b q.hb).2.1
  have := (site_prices q.c q.hc).2.1
  unfold total at h
  unfold sites
  unfold scale at *
  omega

include hs hr in
/-- If the first site has degree one, the table only permits 112.
The entire line payment then exceeds the remaining two units. -/
theorem one_site (ha : q.a = 1) (singles : ∀ j ∈ P, r j = 1) :
    9*scale < (∑ j ∈ P, (price (r j) + s j)) + q.sites := by
  have h := sum_le_sum (s := P) (fun j hj => (share_bound _ _ (hs j hj)).2.2 (singles j hj))
  rw [← Finset.mul_sum, hr] at h
  have := (site_prices q.b q.hb).2.2
  have := (site_prices q.c q.hc).2.2
  unfold total at h
  unfold sites
  rw [ha] at h ⊢
  have h₁ : debit 1 = 17*scale/4 := by decide
  unfold scale at *
  omega

end Account

/-- At a shared site of two large planes, the two stars have at most
one common line. The lines in just one star would all be costly. -/
theorem stars_disjoint {ι : Type*} [DecidableEq ι] (S T costly : Finset ι)
    (hc : costly.card ≤ 2) (hs : 2 ≤ S.card) (ht : 2 ≤ T.card)
    (hi : (S ∩ T).card ≤ 1)
    (strong : (S ∩ T).card = 1 → 3 ≤ S.card ∧ 3 ≤ T.card)
    (left : S \ T ⊆ costly) (right : T \ S ⊆ costly) : False := by
  have h := card_le_card (show (S \ T) ∪ (T \ S) ⊆ costly from union_subset left right)
  have hd : Disjoint (S \ T) (T \ S) := by
    apply Finset.disjoint_left.mpr
    intro i his hit
    exact (mem_sdiff.mp his).2 (mem_sdiff.mp hit).1
  rw [card_union_of_disjoint hd] at h
  have hS := card_sdiff_add_card_inter S T
  have hT := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at hT
  by_cases he : (S ∩ T).card = 1
  · have := strong he
    omega
  · omega

/-- Eight quarter units cannot cover both the outside-line count and
the demand for odd partners. Each inequality is used independently. -/
theorem parity_cap (M seven nine outside lines : ℕ)
    (sites : 7*seven + 9*nine + outside = 32) (incidence : 2*outside ≤ 3*lines)
    (line_bound : 4*M + lines ≤ 4*1376)
    (partners : 4*M + 3*seven + 6*nine ≤ 4*1376) :
    M ≤ 1373 := by omega

end ProximityGap.OddPlanePencils
