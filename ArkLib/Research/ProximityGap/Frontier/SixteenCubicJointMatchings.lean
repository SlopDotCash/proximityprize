/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint matching charges for cubic MCA on sixteen roots

The finite forbidden-pair implication and rational energy accounting for the
written bound 67. The exhaustive joint search, characteristic transfer, Gram
realization and global MCA assembly are not formalized in this module.
See `sixteen-cubic-joint-matchings.md` for the complete written statement.
-/
set_option autoImplicit false
namespace ProximityGap.SixteenCubicJointMatchings

/-- Two sites of a second full six-core cannot be used as a fresh pair when
the cores intersect in two sites. `closed` is the four-anchor closure property. -/
theorem forbidden_pair {α : Type*} [DecidableEq α] (c d p : Finset α)
    (hd : d.card = 6) (hcd : (c ∩ d).card = 2) (hp : p.card = 2)
    (hdis : Disjoint c p) (hsub : p ⊆ d)
    (closed : 4 ≤ ((c ∪ p) ∩ d).card → d ⊆ c ∪ p) : False := by
  have hdis' : Disjoint (c ∩ d) p := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact Finset.disjoint_left.mp hdis (Finset.mem_inter.mp hx).1 hx'
  have heq : (c ∪ p) ∩ d = (c ∩ d) ∪ p := by
    ext x
    constructor
    · intro hx
      obtain ⟨hu, hd'⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp hu with hc | hp'
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hc, hd'⟩))
      · exact Finset.mem_union.mpr (Or.inr hp')
    · intro hx
      rcases Finset.mem_union.mp hx with hc | hp'
      · obtain ⟨hc', hd'⟩ := Finset.mem_inter.mp hc
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hc'), hd'⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hp'), hsub hp'⟩
  have hfour : ((c ∪ p) ∩ d).card = 4 := by
    rw [heq, Finset.card_union_of_disjoint hdis', hcd, hp]
  have hcontain := closed (by omega)
  have hle : d.card ≤ ((c ∪ p) ∩ d).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_inter.mpr ⟨hcontain hx, hx⟩
  omega

def price (t : ℚ) : ℚ := (t - 4) * (t - 1) * (8 * t - 11) / 48

theorem critical_baseline : (4057 / 60 : ℚ) - 533 / 8 = 119 / 120 := by norm_num

theorem four_section_excess (w : ℚ) :
    120 * (4 * price 8 + 12 * price 6 + 2 * w * price 5 - 4 * (4057 / 60)) = 580 * w - 6516 := by
  norm_num [price]
  ring

theorem five_section_excess (w : ℚ) :
    120 * (5 * price 8 + 20 * price 6 + 2 * w * (price 5 + 2 * price 3) - 5 * (4057 / 60)) =
      320 * w - 3520 := by
  norm_num [price]
  ring

/-- Families avoiding the five expensive dihedral types cannot exceed the
joint-search threshold. This is only the arithmetic part of orbit reduction. -/
theorem inexpensive_family {h : ℕ} (hh : h ≤ 11) : 320 * h < 5120 := by omega

theorem joint_excess_units : (5120 / 120 : ℚ) = 128 / 3 := by norm_num

/-- The joint search gives `j ≤ 128/3`; the frozen incidence theorem gives
`c ≤ 50`. The baseline is paid once per selected critical support. -/
theorem support_weighted_energy {n c j energy : ℚ} (hc : c ≤ 50)
    (hj : j ≤ 128 / 3)
    (hi : energy ≤ (533 / 8) * (n - c) + (4057 / 60) * c + j) :
    energy ≤ (533 / 8) * n + 369 / 4 := by linarith

theorem weak_margin : (68 : ℚ) ^ 2 - ((533 / 8) * 68 + 369 / 4) = 5 / 4 := by norm_num

theorem weak_cutoff {n : ℕ} {energy : ℚ}
    (lo : (n : ℚ) ^ 2 ≤ energy) (hi : energy ≤ (533 / 8) * n + 369 / 4) : n ≤ 67 := by
  by_contra h
  have hn : (68 : ℚ) ≤ n := by exact_mod_cast (show 68 ≤ n by omega)
  nlinarith

theorem one_rich_outsiders {n : ℕ} {energy : ℚ}
    (lo : (5813 / 5000 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (533 / 8) * n + 369 / 4) : n ≤ 58 := by
  by_contra h
  have hn : (59 : ℚ) ≤ n := by exact_mod_cast (show 59 ≤ n by omega)
  nlinarith

theorem two_rich_high_outsiders {n : ℕ} {energy : ℚ}
    (lo : (269 / 200 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (533 / 8) * n + 369 / 4) : n ≤ 50 := by
  by_contra h
  have hn : (51 : ℚ) ≤ n := by exact_mod_cast (show 51 ≤ n by omega)
  nlinarith

theorem conditioner_numbers :
    (5 / 3 : ℚ) * (19241201145325 / 11520230401152) ≤ (48102425 / 28800288) ^ 2 ∧
    (7 / 4 : ℚ) * (2561957146609 / 1440000000000) ≤ (5123779 / 2880000) ^ 2 := by
  norm_num

theorem first_three_outsiders {n : ℕ} {energy : ℚ}
    (lo : (5 / 3 : ℚ) * (n : ℚ) ^ 2 ≤ energy) (hi : energy ≤ (279 / 4) * n) : n ≤ 41 := by
  by_contra h
  have hn : (42 : ℚ) ≤ n := by exact_mod_cast (show 42 ≤ n by omega)
  nlinarith

theorem second_three_outsiders {n : ℕ} {energy : ℚ}
    (lo : (7 / 4 : ℚ) * (n : ℚ) ^ 2 ≤ energy) (hi : energy ≤ (279 / 4) * n) : n ≤ 39 := by
  by_contra h
  have hn : (40 : ℚ) ≤ n := by exact_mod_cast (show 40 ≤ n by omega)
  nlinarith

/-- These numerical sector totals are not an assertion of geometric coverage. -/
theorem sector_totals : 58 + 9 ≤ 67 ∧ 49 + 18 ≤ 67 ∧ 50 + 17 ≤ 67 ∧
    41 + 25 ≤ 67 ∧ 39 + 26 ≤ 67 := by norm_num

#print axioms forbidden_pair
#print axioms critical_baseline
#print axioms four_section_excess
#print axioms five_section_excess
#print axioms inexpensive_family
#print axioms joint_excess_units
#print axioms support_weighted_energy
#print axioms weak_margin
#print axioms weak_cutoff
#print axioms one_rich_outsiders
#print axioms two_rich_high_outsiders
#print axioms conditioner_numbers
#print axioms first_three_outsiders
#print axioms second_three_outsiders
#print axioms sector_totals
end ProximityGap.SixteenCubicJointMatchings
