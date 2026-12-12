/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaThirdTangent

/-! # First nonzero jet variation at an arbitrary multiplicity

The coefficient b is a maximal nonzero coefficient of the degree-r
variation. The local inputs are divisibility statements in one variable.
The Taylor expansion supplying them is external.
-/
set_option autoImplicit false

namespace ProximityGap.McaHigherVariation
open Polynomial Finset

variable {F : Type*} [Field F] {b : F[X]} {r D : ℕ}

/-- At least D+1 sites must lose order, even if the first r-1 derivatives
vanish. Each site can lose at most r. -/
theorem critical (sites : Finset F) (m : F → ℕ) (hb : b ≠ 0)
    (hit : ∀ x ∈ sites, (X - C x) ^ (m x) ∣ b * (X - C x) ^ r)
    (strict : b.natDegree + D * r < ∑ x ∈ sites, m x) :
    D < (sites.filter fun x => b.rootMultiplicity x < m x).card := by
  have total : ∑ x ∈ sites, m x ≤ b.natDegree +
      (sites.filter fun x => b.rootMultiplicity x < m x).card * r := by
    calc
      _ ≤ ∑ x ∈ sites, (b.rootMultiplicity x +
          if b.rootMultiplicity x < m x then r else 0) := by
        apply sum_le_sum
        intro x hx
        have hp := mul_ne_zero hb (pow_ne_zero r (X_sub_C_ne_zero x))
        have h := (le_rootMultiplicity_iff hp).mpr (hit x hx)
        rw [rootMultiplicity_mul_X_sub_C_pow hb] at h
        split <;> omega
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
        exact Nat.add_le_add_right (sum_rootMultiplicity_le_natDegree _) _
  by_contra! he
  exact (not_lt_of_ge (total.trans (Nat.add_le_add_left (Nat.mul_le_mul_right r he) _))) strict

/-- If a direction gives full contact wherever its value is nonzero,
it must vanish identically below the message degree bound. -/
theorem radical (sites : Finset F) (m : F → ℕ) (hb : b ≠ 0)
    (hit : ∀ x ∈ sites, (X - C x) ^ (m x) ∣ b * (X - C x) ^ r)
    (strict : b.natDegree + D * r < ∑ x ∈ sites, m x)
    (Q : F[X]) (hq : Q.natDegree ≤ D)
    (full : ∀ x ∈ sites, Q.eval x ≠ 0 → (X - C x) ^ (m x) ∣ b) : Q = 0 := by
  classical
  by_contra hn
  have h := critical sites m hb hit strict
  have sub : (sites.filter fun x => b.rootMultiplicity x < m x) ⊆ Q.roots.toFinset := by
    intro x hx
    obtain ⟨hs,hl⟩ := mem_filter.mp hx
    rw [Multiset.mem_toFinset, mem_roots hn]
    by_contra hq'
    exact (not_le.mpr hl) ((le_rootMultiplicity_iff hb).mpr (full x hs hq'))
  exact (not_lt_of_ge ((card_le_card sub).trans
    ((Multiset.toFinset_card_le Q.roots).trans ((card_roots' Q).trans hq)))) h

/-- The degree split for the one-factor, index-five quotient test. -/
theorem narrow_strip {δ m : ℕ} (contact : 3 * m + 4 * D ≤ 4 * δ) (small : δ < 5 * D) :
    m ≤ δ + D / 3 := by omega

/-- The pairs counted by the gain tails of the local rank. -/
theorem tail {s i j l W g m : ℕ} (cap : i + 2 * j + 3 * l ≤ W) (hg : g ≤ W) :
    let e := W - (i + 2 * j + 3 * l)
    let L := W - g
    let T := g - (g + 2) / 3
    (g ≤ min (3 * s) (min (3 * e) (min (e + i + j) ((6 * e + 3 * i) / 4))) ∧ s + g ≤ m) ↔
      (g + 2) / 3 ≤ s ∧ s + g ≤ m ∧ j + 3 * l ≤ L ∧
      i + 2 * j + 3 * l ≤ L + T ∧ i + 4 * j + 6 * l ≤ 2 * L + T := by
  dsimp only
  simp only [le_min_iff]
  omega

#print axioms critical
#print axioms radical
#print axioms narrow_strip
#print axioms tail

end ProximityGap.McaHigherVariation
