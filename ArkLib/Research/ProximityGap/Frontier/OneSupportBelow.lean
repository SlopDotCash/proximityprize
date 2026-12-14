/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Basic

/-! # Three numerical margins for one support at 723 million agreements

The inputs for the number of jets, the two first moments, the rank
and upper bounds on loss masses come from the dimension computation.
Here the cutoff, curvature debit, margin, and population comparison
are checked by integer arithmetic. The primary geometric reduction
and the dimension computation are separate obligations.
-/
set_option autoImplicit false
namespace ProximityGap.OneSupportBelow

def n : ℕ := 2^30
def hits : ℕ := 723000000
def width : ℕ := 536870911
def jets : ℕ := 50232059044559
def total : ℕ := 102120302497348024
def weight : ℕ := 72342645491067140
def rank : ℕ := 33228102323651590
def tuples : ℕ := 19617008579
def slope : ℕ := 1992

/-- v is in hundred-thousandths, b in hundredths. -/
def band (v b mass : ℕ) : Prop :=
  (v = 400 ∧ b = 10 ∧ mass ≤ 2317973082258370) ∨
  (v = 250 ∧ b = 5 ∧ mass ≤ 1982930084991262) ∨
  (v = 185 ∧ b = 5 ∧ mass ≤ 1851135003507963)

def cutoff (v : ℕ) : ℕ := 2499 * hits + n * slope * v / 100000

def denom : ℕ := 14 * 100000

def debit (v b : ℕ) : ℕ :=
  tuples * n * (9 * slope^2 * v + 3 * slope * b * 14000)

def cost (v b : ℕ) : ℕ :=
  denom * (width * total + n * rank + 22499 * 2500 * jets) + debit v b

def loss (mass : ℕ) : ℕ := denom * (hits - width + 4) * mass

def available (v : ℕ) : ℕ := denom * (cutoff v * jets + weight)

theorem scale :
    slope * hits < 2500 * n ∧
    (2*slope-1) * 9 * tuples < 14 * jets ∧
    14 * jets < (2*slope+1) * 9 * tuples := by decide

theorem weighted {v b mass : ℕ} (h : band v b mass) :
    v ≤ 10*b^2 ∧ cost v b + loss mass ≤ available v := by
  have step {x y : ℕ} (hxy : x ≤ y) : loss x ≤ loss y :=
    Nat.mul_le_mul_left _ hxy
  rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩
  all_goals
    refine ⟨by decide, Nat.le_trans (Nat.add_le_add_left (step h) _) ?_⟩
    decide

/-- For the nine degree ranges, it is sufficient to certify three maxima. -/
theorem table :
    band 400 10 2317973082258370 ∧
    band 250 5 1939294270317172 ∧
    band 185 5 1835703308597608 ∧
    band 400 10 2061476767424841 ∧
    band 185 5 1851135003507963 ∧
    band 400 10 1861549970617893 ∧
    band 185 5 1757170983407106 ∧
    band 250 5 1982930084991262 ∧
    band 185 5 1838266450689404 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold band; decide

/-- The largest section, the three signed cases, all other isolated
cases, and the final paired case each fit after earlier removals. -/
theorem population {C : ℕ}
    (hc : C ≤ 1910322867520352479145748591274681 ∨
      C ≤ 179375697895829299416361644045866666 ∨
      C + 1965649119314279863359861636263569512 ≤ 64351097733841451100412195380929156952 ∨
      C ≤ 110289002167429374517533400170676048684) :
    C + 1965649119314279863359861636263569512 ≤ 112254651286743654380893261806939618196 ∧
    C + 1965649119314279863359861636263569512 < 154095187621958656428822154526901524485 := by
  omega

#print axioms scale
#print axioms weighted
#print axioms table
#print axioms population
end ProximityGap.OneSupportBelow
