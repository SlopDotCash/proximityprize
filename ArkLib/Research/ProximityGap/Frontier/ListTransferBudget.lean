/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Init

/-! # Half-rate population comparison with 722,500,000 marked sites

The lower faces come from the 722 million reduction. The upper faces
are consequences of criticality at the larger marking. Keep the same
population when one trajectory escapes the cofactor section.
-/
set_option autoImplicit false
namespace ProximityGap.ListTransferBudget

def bls : Nat :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513
def paid : Nat := 6480995765648818804262219516799435850 + 854248302679247313960229538420326400
def target : Nat := 146759943553630590310599705471681762236

/-- Any over-budget list must leave at least the required population
after the two earlier payments. -/
theorem survivors {p total pop : Nat} (hp : bls ≤ p) (bad : p < 2^128 * total)
    (charge : total ≤ paid + pop) : target ≤ pop := by
  have h : 2^128 * (paid + target - 1) ≤ bls := by decide
  have h' := Nat.lt_of_le_of_lt (Nat.le_trans h hp) bad
  unfold target paid at *
  omega

/-- Only a single trajectory is required outside the cofactor. -/
theorem witness {pop inside : Nat} (h : target ≤ pop)
    (sec : inside ≤ 2658162900055927722120465083834651990) : inside < pop := by
  unfold target at h
  omega

/-- Criticality gives the same degree caps for all cases relevant to
the final population estimates. We weaken the high-weight caps to 18. -/
theorem no_population {q w d pop : Nat} (h : target ≤ pop)
    (low : (q = 1 ∧ 8 ≤ w) ∨ (q = 2 ∧ 10 ≤ w) ∨ (q = 3 ∧ 14 ≤ w))
    (lo8 : w = 8 → 21 ≤ d) (lo9 : w = 9 → 24 ≤ d) (lo10 : 10 ≤ w → 22 ≤ d)
    (hi8 : w = 8 → d ≤ 33) (hi9 : w = 9 → d ≤ 30)
    (hi10 : w = 10 → d ≤ 27) (hi11 : w = 11 → d ≤ 23) (hi12 : 12 ≤ w → d ≤ 18)
    (a : q = 1 → w = 8 → 21 ≤ d → d ≤ 33 → pop ≤ 91284449783346545738035165805226683)
    (b : q = 1 → w = 9 → 24 ≤ d → d ≤ 27 → pop ≤ 8753543108467532390229449244686745654)
    (c : q = 1 → w = 9 → 28 ≤ d → d ≤ 30 → pop ≤ 26144453923923397110647251048833024)
    (e : q = 1 → w = 10 → 22 ≤ d → d ≤ 27 → pop ≤ 3770150273819465109511321220407956876)
    (f : q = 2 → w = 10 → 22 ≤ d → d ≤ 27 → pop ≤ 7540300547638930219022642440815913697)
    (g : 1 ≤ q → q ≤ 2 → w = 11 → 22 ≤ d → d ≤ 23 →
      pop ≤ 2337029014807832018086640180936048660) : False := by
  have cap : w ≤ 11 := by
    clear a b c e f g hi8 hi9 hi10 hi11 lo8 lo9 h low
    omega
  have qs : 1 ≤ q ∧ q ≤ 2 := by
    clear a b c e f g hi8 hi9 hi10 hi11 hi12 lo8 lo9 lo10 h
    omega
  have small : w ≤ 9 → q = 1 := by
    clear a b c e f g hi8 hi9 hi10 hi11 hi12 lo8 lo9 lo10 h
    omega
  have ex {z : Nat} (h₀ : pop ≤ z) (hz : z < target) : False :=
    Nat.not_lt_of_le (Nat.le_trans h h₀) hz
  have ge : 8 ≤ w := by
    clear a b c e f g hi8 hi9 hi10 hi11 hi12 lo8 lo9 lo10 h
    omega
  clear low hi12
  by_cases he : w = 8
  · exact ex (a (small (Nat.le_trans (Nat.le_of_eq he) (by decide))) he (lo8 he) (hi8 he)) (by decide)
  clear lo8 hi8 a
  by_cases hn : w = 9
  · have hq := small (Nat.le_of_eq hn)
    by_cases hd : d ≤ 27
    · exact ex (b hq hn (lo9 hn) hd) (by decide)
    · exact ex (c hq hn (Nat.lt_of_not_ge hd) (hi9 hn)) (by decide)
  clear lo9 hi9 b c
  have hw : 10 ≤ w := by clear e f g lo10 hi10 hi11; omega
  have hd := lo10 hw
  by_cases ht : w = 10
  · by_cases hq : q = 1
    · exact ex (e hq ht hd (hi10 ht)) (by decide)
    · have heq : q = 2 := by clear e f g lo10 hi10 hi11; omega
      exact ex (f heq ht hd (hi10 ht)) (by decide)
  have hu : w = 11 := by clear e f g lo10 hi10 hi11; omega
  exact ex (g qs.1 qs.2 hu hd (hi11 hu)) (by decide)

#print axioms survivors
#print axioms witness
#print axioms no_population
end ProximityGap.ListTransferBudget
