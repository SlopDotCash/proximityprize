/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Basic

/-! # The final single-factor comparisons at 722,667,000 agreements

Take the necessary conditions from the 722 million reduction. The cofactor
dimension estimates and existence of the three kinds of proper sections
are mathematical inputs. This file checks the comparisons on the actual
integers, the case split and the contradiction in population.
-/
set_option autoImplicit false
namespace ProximityGap.ListSingleFactorBudget

def surplus : ℕ :=
  480000 * 722667000 * 13248908623737154288269963 -
    4581964474556495392456612933174566430782

def gamma : ℕ := 722667000 - 536870911 + 4

def residual : ℕ := 146759943553630590310599705471681762236

/-- The regular section bound with its denominator 3 × 288 cleared. -/
def charge (d w a b : ℕ) : ℕ :=
  8 * 536870992^3 * (w+1)^2 *
    (12*(w+1)*(d*b+a*w) + (36*d-25*(w+1))*w*b)

theorem separation :
    gamma * 74230154885745100870327860015 < surplus ∧
    gamma * 74153885333318432125181498165 < surplus ∧
    gamma * 74374849559425988679746916449 < surplus := by decide

/-- Only the lower faces of the 268 triples are needed.
The three mass bounds are conditional on being in the indicated corner. -/
theorem survivors {q w d mass : ℕ} (hq : 1 ≤ q) (hw : 8 ≤ w)
    (hq' : 2 ≤ q → 10 ≤ w) (he : w = 8 → 21 ≤ d)
    (hn : w = 9 → 24 ≤ d) (ht : 10 ≤ w → 22 ≤ d)
    (critical : surplus ≤ gamma * mass)
    (c₈ : 29 ≤ d → 8 ≤ w → mass ≤ 74230154885745100870327860015)
    (c₉ : 26 ≤ d → 9 ≤ w → mass ≤ 74153885333318432125181498165)
    (c₁₀ : 22 ≤ d → 10 ≤ w → mass ≤ 74374849559425988679746916449) :
    q = 1 ∧ ((w = 8 ∧ 21 ≤ d ∧ d ≤ 28) ∨ (w = 9 ∧ 24 ≤ d ∧ d ≤ 25)) := by
  obtain ⟨s8,s9,s10⟩ := separation
  have ex {t : ℕ} (h : gamma*t < surplus) : t < mass := by
    exact Nat.lt_of_not_ge fun le => (Nat.not_lt_of_ge
      (Nat.le_trans critical (Nat.mul_le_mul_left gamma le))) h
  have a := ex s8
  have b := ex s9
  have c := ex s10
  omega

/-- In units of the cleared denominator the cofactor and both signed
sections leave more than the required reserve. -/
theorem prices :
    charge 49 15 645846 353662 < 864 * residual ∧
    charge 28 8 3400000 2057150 < 864 * residual ∧
    charge 25 9 3400000 2057150 < 864 * residual := by decide

/-- If every message is on the cofactor, pay its price. Otherwise use
criticality and the two signed-section bounds on the same population. -/
theorem no_population {q w d mass pop : ℕ} (large : residual ≤ pop)
    (hq : 1 ≤ q) (hw : 8 ≤ w) (hq' : 2 ≤ q → 10 ≤ w)
    (he : w = 8 → 21 ≤ d) (hn : w = 9 → 24 ≤ d) (ht : 10 ≤ w → 22 ≤ d)
    (cofactor : 864 * pop ≤ charge 49 15 645846 353662 ∨ surplus ≤ gamma * mass)
    (c₈ : 29 ≤ d → 8 ≤ w → mass ≤ 74230154885745100870327860015)
    (c₉ : 26 ≤ d → 9 ≤ w → mass ≤ 74153885333318432125181498165)
    (c₁₀ : 22 ≤ d → 10 ≤ w → mass ≤ 74374849559425988679746916449)
    (e : q = 1 → w = 8 → 21 ≤ d → d ≤ 28 → 864 * pop ≤ charge 28 8 3400000 2057150)
    (n : q = 1 → w = 9 → 24 ≤ d → d ≤ 25 → 864 * pop ≤ charge 25 9 3400000 2057150) :
    False := by
  obtain ⟨pc,pe,pn⟩ := prices
  have contra {t : ℕ} (low : t < 864 * residual) (hi : 864 * pop ≤ t) : False :=
    (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 864 large) hi)) low
  rcases cofactor with h | h
  · exact contra pc h
  obtain ⟨r, ⟨a,b,c⟩ | ⟨a,b,c⟩⟩ := survivors hq hw hq' he hn ht h c₈ c₉ c₁₀
  · exact contra pe (e r a b c)
  · exact contra pn (n r a b c)

#print axioms separation
#print axioms survivors
#print axioms prices
#print axioms no_population
end ProximityGap.ListSingleFactorBudget
