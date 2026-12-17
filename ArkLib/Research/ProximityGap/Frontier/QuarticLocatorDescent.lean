/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicLocatorQuotient

/-!
# Quartic locator products at surplus three

The point-contraction count uses the same pair estimate as the cubic
locator bound. This module checks the numerical implication at all 25
dimension splits. The geometric reduction is in quartic-locator-descent.md.
-/

namespace ProximityGap.QuarticLocatorDescent

open PrizeMaximalSupport

/-- A lower bound on independent triples summed over the first coordinate. -/
def triples (r a : ℕ) : ℕ :=
  r * CubicLocatorQuotient.pairs (r - 1) ((r + a) / 2 + 2)

/-- The lower bound on quartic multiplier dimensions. -/
def slots (r a : ℕ) : ℕ :=
  let h := (r + a) / 2 + 3
  let p := triples r a
  1 + r + r * (r - 1) / 2 + p / 6 + p * (r - h) / 24

def ceiling : ℕ := 111272423642586774338761202641688198674

private def row (i a : ℕ) : Bool :=
  let r := 55 + i
  decide (3 * a ≤ r → 0 < slots r a ∧ 0 < binom (136 - r) 2 ∧
    (a + 1) * binom (139 - a) (134 - r) / binom (136 - r) 2 +
      binom 148 r / slots r a ≤ ceiling)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The integer estimate over all feasible splits and maximal vanishing dimensions. -/
theorem table :
    (List.range 25).all (fun i => (List.range 27).all (row i)) = true := by
  decide +kernel

/-- Conversion of the two written population estimates to a strict budget bound. -/
theorem population_bound {r a excess fixed rest : ℕ}
    (hr : 55 ≤ r) (hr' : r ≤ 79) (ha : 3 * a ≤ r) (hc : excess ≤ 10)
    (hf : fixed * (136 - r).choose 2 ≤ (a + 1) * (139 - a).choose (134 - r))
    (ht : rest * slots r a ≤ (138 + excess).choose r) :
    fixed + rest ≤ ceiling ∧ fixed + rest < budget := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h := List.all_eq_true.mp table i (List.mem_range.mpr (by omega))
  have h' := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
  unfold row at h'
  have hh := of_decide_eq_true h' ha
  simp only [binom_eq] at hh
  have htot : fixed + rest ≤ ceiling := by
    apply le_trans _ hh.2.2
    exact Nat.add_le_add ((Nat.le_div_iff_mul_le hh.2.1).mpr hf)
      ((Nat.le_div_iff_mul_le hh.1).mpr (ht.trans (Nat.choose_le_choose _ (by omega))))
  exact ⟨htot, htot.trans_lt (by decide)⟩

/-- Palette growth after the fourth-order bound. -/
theorem palette {r s d c q : ℕ} (hsum : r + s = 134) (hd : r + 4 ≤ d)
    (hc : s + 11 ≤ c) (hq : d + c + 3 ≤ q) : 152 ≤ q := by omega

#print axioms table
#print axioms population_bound
#print axioms palette

end ProximityGap.QuarticLocatorDescent
