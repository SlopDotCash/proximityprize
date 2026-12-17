/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A marked contact table and a joint local budget

The concrete rank numbers are outputs of `marked_contact_half.py`. This module
checks their envelope, its marked-set application for every nonnegative excess,
and the exact endpoint of that comparison. It does not identify these numbers
with chart ranks or formalize the residual geometry or a full LIST bound.
-/
set_option autoImplicit false
namespace ProximityGap.MarkedContactHalf
open Finset

/-- A joint local contact cap can be summed before either height budget is spent. -/
theorem joint_budget {ι : Type*} (s : Finset ι) (g h c : ι → ℚ)
    (H C : ℚ) (hloc : ∀ i ∈ s, 16 * g i ≤ 162 + 38 * h i + c i)
    (hh : ∑ i ∈ s, h i ≤ H) (hc : ∑ i ∈ s, c i ≤ C) :
    16 * ∑ i ∈ s, g i ≤ 162 * s.card + 38 * H + C := by
  have hs := sum_le_sum hloc
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  linarith

/-- Finite cost table for degree 25, last degree 2, grade 32. -/
def cost : Fin 37 → ℤ :=
  ![3206323733007694784313265656,
    3231780933263196069402036347,
    3256657736969649213896611594,
    3280856406934510987374477463,
    3304276086359307491428702704,
    3326812834647458245957614837,
    3348360012841145318468549062,
    3368809233604641618460322427,
    3388052411902438248331217347,
    3405984028670998048274663729,
    3422502984906975024810680341,
    3437513434899655824732596862,
    3450924704686301063408148963,
    3462651258546153708319028776,
    3472612753514747032165775510,
    3480734171389222200284660123,
    3486946020670856629735947080,
    3491184479588465285022641143,
    3493391453864951381345399971,
    3493514553244593306611092846,
    3491507098021553837091994838,
    3487328586688958383564044386,
    3480954977238989573577731642,
    3472383109839879334688412139,
    3461604222571495596172633621,
    3448613458488030825124373799,
    3433410363730081441896446927,
    3415999161830219643295007301,
    3396388969151461804431905128,
    3374593952323035011736315190,
    3350633428536737354997254145,
    3324531908708741324653422461,
    3296319083503059293379699101,
    3266029752221849394175119296,
    3233710809756933178516855480,
    3199421513572350140647675698,
    3163216606338428062291028632]

def price : ℤ := 123099379641925265692875
def peak : ℤ := 3493514553244593306611092846
def intercept : ℤ := 3491175665031396726562928221

/-- Every contact has both an absolute cap and the marked affine cap. -/
theorem cost_caps (g : Fin 37) :
    cost g ≤ peak ∧ cost g ≤ intercept + price * (g.val : ℤ) := by
  fin_cases g <;> norm_num [cost, peak, intercept, price]

/-- Two adjacent contacts lie on the supporting line. -/
theorem active_contacts :
    cost 18 = intercept + 18 * price ∧ cost 19 = intercept + 19 * price := by
  norm_num [cost, intercept, price]

/-- The marked supporting line is attained by an integer contact population
whenever its budget is between eighteen and nineteen contacts per mark.
This is an abstract table profile, not a family of polynomial trajectories. -/
theorem sharp_budget (A B : ℤ) (hlo : 18 * A ≤ B) (hhi : B ≤ 19 * A) :
    0 ≤ 19 * A - B ∧ 0 ≤ B - 18 * A ∧
    (19 * A - B) + (B - 18 * A) = A ∧
    18 * (19 * A - B) + 19 * (B - 18 * A) = B ∧
    (19 * A - B) * cost 18 + (B - 18 * A) * cost 19 = A * intercept + price * B := by
  obtain ⟨h18, h19⟩ := active_contacts
  refine ⟨by omega, by omega, by ring, by ring, ?_⟩
  rw [h18, h19]
  ring

def contactBudget (A e : ℤ) : ℤ := 25 * 536870911 - 11 + A - 536870911 + 4 + e

def comparisonLeft (A e : ℤ) : ℤ :=
  (A * 907750 - 9494 * (25 * 536870911 - 11 + A - 536870911 + 4)) * 14565189306513060908708 -
    536870911 * (83179344449185728210558772694776 - 83168571518262699042273535532496) +
    63108638695108795504904862403183 - 63100811769969177079689715611944 +
    (25 * 536870911 - 11) * 139068144932493249089586745 + e * 786237656458248822312993

/-- A polynomial identity, with a strictly positive remaining excess coefficient. -/
theorem margin_formula (A e : ℤ) :
    comparisonLeft A e - ((1073741824 - A) * peak + A * intercept + price * contactBudget A e) =
      67214168440520801927461870 + (A - 722296513) * 13085484474544750694394884998 +
      e * 663138276816323556620118 := by
  unfold comparisonLeft peak intercept price contactBudget
  ring

/-- This exact affine certificate works for all nonnegative excesses precisely here.
Its failure at the predecessor is not a decoding counterexample. -/
theorem exact_comparison (A : ℤ) :
    (∀ e : ℤ, 0 ≤ e →
      (1073741824 - A) * peak + A * intercept + price * contactBudget A e < comparisonLeft A e) ↔
      722296513 ≤ A := by
  constructor
  · intro h
    have hp := h 0 (by omega)
    have hm := margin_formula A 0
    omega
  · intro h e he
    have hm := margin_formula A e
    omega

/-- Application of the table to arbitrary sites and one selected marked set.
The comparison holds uniformly for all allowed contact assignments. -/
theorem marked_comparison {ι : Type*}
    (sites marks : Finset ι) (g : ι → Fin 37) (e : ℤ)
    (hsub : marks ⊆ sites) (hn : sites.card = 1073741824)
    (hA : 722296513 ≤ marks.card) (he : 0 ≤ e)
    (hbudget : ∑ i ∈ marks, ((g i).val : ℤ) ≤ contactBudget marks.card e) :
    ∑ i ∈ sites, cost (g i) < comparisonLeft marks.card e := by
  classical
  have hout : ∑ i ∈ sites \ marks, cost (g i) ≤
      ((sites \ marks).card : ℤ) * peak := by
    calc
      _ ≤ ∑ _i ∈ sites \ marks, peak := sum_le_sum fun i _ => (cost_caps (g i)).1
      _ = _ := by simp
  have hin : ∑ i ∈ marks, cost (g i) ≤
      (marks.card : ℤ) * intercept + price * contactBudget marks.card e := by
    calc
      _ ≤ ∑ i ∈ marks, (intercept + price * ((g i).val : ℤ)) :=
        sum_le_sum fun i _ => (cost_caps (g i)).2
      _ = (marks.card : ℤ) * intercept + price * ∑ i ∈ marks, ((g i).val : ℤ) := by
        simp [sum_add_distrib, mul_sum]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hbudget (by norm_num [price]))
  have hcard : ((sites \ marks).card : ℤ) = 1073741824 - marks.card := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), hn]
    norm_num
  rw [hcard] at hout
  have hsplit := sum_sdiff (f := fun i => cost (g i)) hsub
  have hstrict := (exact_comparison (marks.card : ℤ)).mpr (by exact_mod_cast hA) e he
  linarith

theorem endpoint_gain :
    (2 ^ 30 : ℕ) - 722296513 + 1 = 351445312 ∧ 351445312 - 351443842 = (1470 : ℕ) := by
  norm_num

#print axioms joint_budget
#print axioms cost_caps
#print axioms active_contacts
#print axioms sharp_budget
#print axioms margin_formula
#print axioms exact_comparison
#print axioms marked_comparison
#print axioms endpoint_gain
end ProximityGap.MarkedContactHalf
