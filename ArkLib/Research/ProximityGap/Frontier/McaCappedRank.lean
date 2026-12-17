/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring

/-! # A cap on the third derivative in the Taylor rank

Eliminate the two intermediate levels of the band recursion. The connection
with Taylor projection and the numerical cover are in mca-capped-rank.md.
-/

set_option autoImplicit false
namespace ProximityGap.McaCappedRank

/-- The last two coordinates in the compression recursion.
Here e is spare index, f is spare third-jet exponent. -/
def feasible (s i j e f g : ℕ) : Prop :=
  g ≤ e + i + j ∧ ∃ a v : ℕ, a ≤ f ∧ g ≤ e + i + a ∧
    a ≤ v ∧ v ≤ s ∧ v + a ≤ e ∧
    g + a ≤ e + v + min v f ∧ g ≤ 2 * v + min v f

/-- Eliminate the two variables. The final two constraints are coupled
because raising the second coordinate also costs index in the first. -/
theorem eliminate (s i j e f g : ℕ) :
    feasible s i j e f g ↔
      g ≤ 3 * s ∧ g ≤ 2 * s + f ∧ g ≤ 3 * e ∧ g ≤ 2 * e + f ∧
      g ≤ e + i + j ∧ g ≤ e + i + f ∧
      4 * g ≤ 6 * e + 3 * i ∧ 3 * g ≤ 4 * e + 2 * i + f := by
  constructor
  · rintro ⟨h, a, v, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    omega
  · rintro ⟨p, q, r, u, l, m, x, y⟩
    let a := g - (e + i)
    let v := min s (e - a)
    have ha : 3 * a ≤ g := by
      unfold a
      omega
    have hv : g ≤ 3 * v ∧ g ≤ 2 * v + f := by
      unfold v a
      omega
    have h₁ : a ≤ f ∧ g ≤ e + i + a ∧ a ≤ e := by
      unfold a
      omega
    have h₂ : v + a ≤ e ∧ v ≤ s := by
      unfold v
      omega
    exact ⟨l, a, v, by omega⟩

/-- Summing the two half-lines at one position. The correction M - I
cancels since compression preserves the cardinality of every band. -/
theorem exchange (m t M I : ℤ) :
    m - t + max 0 (M - I - m + t) = max 0 (m - t + I - M) + (M - I) := by
  omega

/-- Input index minus the endpoint of the compressed band yields
the order s + g in the elementary divisor calculation. -/
theorem order (s i j l g : ℕ) :
    (s + i + j + l) + (j + 2 * l + g) = (i + 2 * j + 3 * l) + (s + g) := by
  omega

/-- Reconstruct the two inner Bernstein coefficients from samples at
zero, one third, two thirds and one after mapping the interval to [0,1]. -/
theorem coefficients (a b c d : ℚ) :
    let p := fun x : ℚ => a * (1 - x)^3 + 3 * b * (1 - x)^2 * x +
      3 * c * (1 - x) * x^2 + d * x^3
    let y := p (1 / 3)
    let z := p (2 / 3)
    18 * y - 9 * z - 5 * a + 2 * d = 6 * b ∧
    18 * z - 9 * y - 5 * d + 2 * a = 6 * c := by
  dsimp
  constructor <;> ring

/-- The four supplied pairs of fixed and remaining costs fit the minimum
field budget. The first two comparisons cover complementary cases. -/
theorem bills :
    let budget : ℕ :=
      52435875175126190479447740508185965837690552500527637822603658699938581184513 / 2^128
    11224208388172755442878357730357491338 + 142570095639488886640197193120988480000 ≤ budget ∧
    14608475357518832637280850134819660084 + 138582411414449646166030413154606400000 ≤ budget ∧
    11115186475733414587390192737043550990 + 139336146365066651855020616386980926250 ≤ budget ∧
    12594122876427079602565403365137550426 + 134502297708036138374430785658346090547 ≤ budget ∧
    2^30 + 1 - 486422224 = (587319601 : ℕ) ∧
    2^30 + 1 - 322336000 = (751405825 : ℕ) ∧
    2^30 + 1 - 214390000 = (859351825 : ℕ) := by decide

#print axioms eliminate
#print axioms exchange
#print axioms order
#print axioms coefficients
#print axioms bills
end ProximityGap.McaCappedRank
