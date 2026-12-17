/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.OddPlanePencils

/-!
# Site charges in the 32-site plane problem

The finite local profile input and its geometric interpretation are in
`docs/research/proximity-gap/plane-site-debits.md`. The results here check
the per-site inequalities, the three-active price increment, cardinality
obstructions for overlapping stars and the global numerical alternatives.
-/

set_option autoImplicit false

namespace ProximityGap.PlaneSiteDebits

open Finset AffineLinePencils OddPlanePencils

/-- Remaining price per incident line, after paying one third of its constant. -/
def portion (d : ℕ) : ℕ := debit d + scale/2*(d-1) - 7*scale/3

theorem site (d : ℕ) (hd : d ∈ Set.Icc 1 15) :
    portion d + 7*scale/3 = debit d + scale/2*(d-1) ∧
    scale/12 ≤ portion d ∧ scale/4 ≤ d * portion d ∧
    (d * portion d = scale/4 → d = 3) := by
  obtain ⟨_,_⟩ := hd
  interval_cases d <;> decide

/-- No contribution from five-site planes is needed in this estimate.
The three terms on the right can thus be charged while reserving the
whole five-site surplus to pay for odd partners. -/
theorem small_line (q : Account) (singles threes : ℕ)
    (hp : singles + 3*threes = q.total) :
    7*scale + portion q.a + portion q.b + portion q.c ≤
      singles*price 1 + threes*(price 3 + scale/20) + q.sites := by
  have ha := (site _ q.ha).1
  have hb := (site _ q.hb).1
  have hc := (site _ q.hc).1
  norm_num [scale, price, Account.sites, Account.total] at ha hb hc hp ⊢
  omega

theorem exceptional_loss (c : ℕ) (hc : c ∈ Set.Icc 1 15) :
    3*(scale/4) + scale/4*c ≤ price c + scale/4 := by
  obtain ⟨_,_⟩ := hc
  interval_cases c <;> decide

theorem large_bonus (c s : ℕ) (h : Share c s) (hc : 5 ≤ c) :
    3*(scale/4) + scale/4*c + scale/24 ≤ price c + s := by
  cases h with
  | five | six => omega
  | seven => decide
  | nine c h =>
    obtain ⟨_,_⟩ := h
    interval_cases c <;> decide

/-- One incident large plane contributes an extra 1/24. This version
allows a total shortfall of `loss` in the other active-plane payments. -/
theorem costly {ι : Type*} (q : Account) (P : Finset ι) (r s : ι → ℕ)
    (j : ι) (hj : j ∈ P) (large : Share (r j) (s j)) (hc : 5 ≤ r j)
    (loss : ι → ℕ)
    (rest : ∀ i ∈ P, 3*(scale/4) + scale/4*r i ≤ price (r i) + s i + loss i)
    (hp : ∑ i ∈ P, r i = q.total) (hs : 3 ≤ P.card) :
    7*scale + 35*scale/48 ≤
      (∑ i ∈ P, (price (r i) + s i)) + (∑ i ∈ P, loss i) + q.sites := by
  classical
  have h := sum_le_sum (s := P.erase j)
    (fun i hi => rest i (Finset.mem_of_mem_erase hi))
  have hj' := large_bonus _ _ large hc
  have inc : (∑ i ∈ P, (3*(scale/4) + scale/4*r i)) + scale/24 ≤
      ∑ i ∈ P, (price (r i) + s i + loss i) := by
    rw [← sum_erase_add _ (fun i => 3*(scale/4) + scale/4*r i) hj,
        ← sum_erase_add _ (fun i => price (r i) + s i + loss i) hj]
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← Finset.mul_sum, hp,
    sum_add_distrib] at inc
  have ha := (site_prices _ q.ha).1
  have hb := (site_prices _ q.hb).1
  have hd := (site_prices _ q.hc).1
  norm_num [scale, Account.sites, Account.total] at inc ha hb hd ⊢
  omega

/-- A triple in two large planes forces at least six distinct costly lines.
At each of three sites, either both local degrees are high, or one of the
planes has its unique low site there. -/
theorem shared_triple (both leftLow rightLow : ℕ)
    (split : both + leftLow + rightLow ≤ 3)
    (all : 4 ≤ 2*both + leftLow + rightLow) :
    6 ≤ 4*both + leftLow + rightLow := by omega

/-- Two distinct sites with at least four costly lines each would force
seven costly lines, since at most one line contains both sites. -/
theorem two_stars {ι : Type*} [DecidableEq ι] (S T C : Finset ι)
    (hs : S ⊆ C) (ht : T ⊆ C) (hS : 4 ≤ S.card) (hT : 4 ≤ T.card)
    (common : (S ∩ T).card ≤ 1) : 7 ≤ C.card := by
  have := card_le_card (show S ∪ T ⊆ C from union_subset hs ht)
  have := card_union_add_card_inter S T
  omega

/-- Multiplying by 240 clears all the prices. -/
theorem overlap_limit (k : ℕ) (budget : 175*k ≤ 4*240) : k ≤ 5 := by omega

theorem overlap_exception (k : ℕ) (budget : 516 + (175-60)*k ≤ 4*240) :
    k ≤ 3 := by omega

/-- One overlapping pair. Here j counts the nine-site members of the pair.
Only the other nine-site planes pay their whole plane charge. -/
theorem one_star (u v j outside : ℕ) (hj : j ≤ v)
    (sites : 7*u + 9*v + outside = 33)
    (budget : 175*(4+j) + 60*outside + 180*(v-j) ≤ 4*240) :
    False := by
  have h : u + v ≤ 4 := by omega
  omega

/-- Disjoint large planes and one exceptional plane. The latter serves t
demands and therefore meets the large planes in at least 2t sites. -/
theorem exceptional (u v t outside : ℕ) (sites : 7*u + 9*v ≤ 32)
    (served : t ≤ u+v) (cover : 32 + 2*t ≤ outside + 7*u + 9*v + 13)
    (budget : 516 + 60*(outside + 3*u + 9*v) ≤ 4*240 + 60*t) :
    False := by omega

/-- In the disjoint case equality forces four seven-site planes, leaving four
outside sites. If all outside incidences stay outside, a degree-three site
would require six distinct neighbours among the three other sites. -/
theorem disjoint_cap (M u v outside : ℕ)
    (sites : 7*u + 9*v + outside = 32)
    (budget : 4*M + outside + 3*u + 9*v ≤ 4*1376)
    (neighbors : 4*M + outside + 3*u + 9*v = 4*1376 →
      0 < outside → 1 + 2*3 ≤ outside) :
    M ≤ 1371 := by omega

end ProximityGap.PlaneSiteDebits
