/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Stopping on the second moment of unequal row classes

Finite subset packing, the stopping comparison, a curvature estimate
and the integral's algebraic envelope. The companion note proves the
geometric hypotheses and gives the rational integral certificate.
-/

set_option autoImplicit false
namespace ProximityGap.ListUnequalRows
open Finset

/-- At one level, shared contacts bound the number of common tests.
One extra test removes all multiplicity from subset charging. -/
theorem unique_charge {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : Finset α) (f : ι → Finset α) (q : ℕ)
    (incl : ∀ i ∈ s, f i ⊆ t)
    (contact : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i ∩ f j).card ≤ q) :
    ∑ i ∈ s, (f i).card.choose (q+1) ≤ t.card.choose (q+1) := by
  classical
  let g := fun i => powersetCard (q+1) (f i)
  have disjoint : (s : Set ι).PairwiseDisjoint g := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨sub, size⟩ := mem_powersetCard.mp ha
    have sub' := (mem_powersetCard.mp hb).1
    have h := card_le_card (show a ⊆ f i ∩ f j from
      fun _ hx => mem_inter.mpr ⟨sub hx, sub' hx⟩)
    have : (f i ∩ f j).card ≤ q := contact i hi j hj hne
    omega
  have contained : s.biUnion g ⊆ powersetCard (q+1) t := by
    intro a ha
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp ha
    obtain ⟨sub, size⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sub.trans (incl i hi), size⟩
  have count := card_le_card contained
  rw [card_biUnion disjoint] at count
  simpa only [g, card_powersetCard] using count

/-- If the additional subset is unavailable the payment is nonpositive,
except for the zero-level, zero-incidence case. -/
theorem no_charge (k q : ℕ) (h : k ≤ q) (hne : 0 < k ∨ 0 < q) :
    1+2*k ≤ 3*q := by
  omega

/-- A small symmetry group cannot pay more than half the remaining
mass in ordered correspondence pairs. -/
theorem small_group (e t s : ℝ) (he : 0 ≤ e) (hs : 0 ≤ s) (hs' : s ≤ 1 / 4)
    (lt : s ≤ t) (ht : t ≤ 1 - s) :
    (224+e)*s + 512/7*(t-s) + 34*(t-s)^2 ≤ 112+e/2 := by
  have a : (t-s)^2 ≤ (1-2*s)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-2*s-(t-s) by linarith)
      (show 0 ≤ 1-2*s+(t-s) by linarith)]
  have b : 4*s^2 ≤ s := by
    nlinarith [mul_nonneg hs (show 0 ≤ 1-4*s by linarith)]
  nlinarith [mul_nonneg he (show 0 ≤ 1/2-s by linarith)]

/-- The second moment alone triggers the stopping condition at all
residual masses up to four. -/
theorem late_stop (e S : ℝ) (he : 0 ≤ e) (he' : e ≤ 4)
    (cauchy : (224 + e) ^ 2 ≤ 256 * S) : 5*e^2+112+e/2 ≤ S := by
  nlinarith

/-- After charging for residual mass and squared mass, enlarge the
sum to the full power set and apply a one-coordinate majorant. -/
theorem product_majorant {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (choices : Finset (Finset ι)) (valid : choices ⊆ s.powerset)
    (w z L : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (bound : ∀ i ∈ s, w i + z i ≤ L i) :
    ∑ t ∈ choices, (∏ i ∈ t, w i) * ∏ i ∈ s \ t, z i ≤ ∏ i ∈ s, L i := by
  calc
    _ ≤ ∑ t ∈ s.powerset, (∏ i ∈ t, w i) * ∏ i ∈ s \ t, z i := by
      apply sum_le_sum_of_subset_of_nonneg valid
      intro t _ _
      exact mul_nonneg (prod_nonneg fun i _ => hw i) (prod_nonneg fun i _ => hz i)
    _ = ∏ i ∈ s, (w i + z i) := (Finset.prod_add w z s).symm
    _ ≤ _ := prod_le_prod₀ (fun i _ => add_nonneg (hw i) (hz i)) bound

/-- The curvature estimate for a nonzero class of mass b at time t.
The absolute second derivative of its log arrival probability is at
most the reciprocal square of the clock time. -/
theorem clock_curvature (b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    b^2 / (4 * Real.sinh (b*t/2)^2) ≤ 1/t^2 := by
  have h : 0 < b*t/2 := by positivity
  have a := Real.self_le_sinh_iff.mpr h.le
  have hpos := lt_of_lt_of_le h a
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have sq := pow_le_pow_left₀ h.le a 2
  linarith

/-- The exponent in the residual mass has its maximum at an endpoint.
This interpolation inequality is used for both exponential terms. -/
theorem quadratic_chord (l r u z b c : ℝ) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    z*((1-u)*l+u*r)^2+b*((1-u)*l+u*r)+c ≤
      (1-u)*(z*l^2+b*l+c)+u*(z*r^2+b*r+c) := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg hz hu) (sub_nonneg.mpr hu'))
    (sq_nonneg (l-r))
  linarith

#print axioms unique_charge
#print axioms no_charge
#print axioms small_group
#print axioms late_stop
#print axioms product_majorant
#print axioms clock_curvature
#print axioms quadratic_chord

end ProximityGap.ListUnequalRows
