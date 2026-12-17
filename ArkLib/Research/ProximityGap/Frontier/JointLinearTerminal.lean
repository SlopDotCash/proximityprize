/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Simultaneous last-jet and combined-degree caps for index eight

The three volume derivatives have a strict order over the entire admissible
chamber. See `docs/research/proximity-gap/joint-linear-terminal.md` for the
filtered Hilbert argument. The geometric degree and persistence estimates
are written inputs, as is the volume polynomial.
-/

set_option autoImplicit false

namespace ProximityGap.JointLinearTerminal

/-- On a monomial of index at most eight linear in the last jet, the
combined degree is at most four. At index eight its jet degree is at least four. -/
theorem support (i j l : ℕ) (hl : l ≤ 1) (hw : i + 2*j + 3*l ≤ 8) :
    j + 2*l ≤ 4 ∧ (l = 1 → 2 ≤ j + 2*l) ∧
      (i + 2*j + 3*l = 8 → 4 ≤ i + j + l) := by omega

/-- Removing the divisible tail of the simultaneous filtration gives
a difference of two counts. The threshold includes the first excluded power. -/
theorem translate (r s i j l H V W U L : ℕ) :
    (s+i+j+(l+L+1) ≤ V ∧ r+s+i+j+(l+L+1) ≤ H ∧
      i+2*j+3*(l+L+1) ≤ W ∧ j+2*(l+L+1) ≤ U) ↔
    (s+i+j+l + (L+1) ≤ V ∧ r+s+i+j+l + (L+1) ≤ H ∧
      i+2*j+3*l + 3*(L+1) ≤ W ∧ j+2*l + 2*(L+1) ≤ U) := by omega

/-- The nonempty translated body and the full body are in the volume chamber. -/
theorem chamber (a b z : ℕ) (ha : b+1 ≤ a) (hb : 7 ≤ b) (hz : 2 ≤ z) (hw : z ≤ 4) :
    a ≥ b ∧ b ≥ 6 ∧ 6 ≥ 2*(z-1) ∧
    (3 ≤ z → a-1 ≥ b-1 ∧ b-1 ≥ 3 ∧ 3 ≥ 2*(z-3)) := by omega

/-- Directional derivative of 16P in the direction (h,d,w,z), grouped by variable. -/
def polar (H V W U h d w z : ℤ) : ℤ :=
  h*(480*V*W*U^2 - 560*V*U^3 - 240*W^2*U^2 + 320*W*U^3 - 50*U^4) +
  d*(480*H*W*U^2 - 560*H*U^3 - 480*V*W*U^2 + 560*V*U^3) +
  w*(480*H*V*U^2 - 480*H*W*U^2 + 320*H*U^3 - 240*V^2*U^2 +
      240*W^2*U^2 - 320*W*U^3 + 120*U^4) +
  z*(960*H*V*W*U - 1680*H*V*U^2 - 480*H*W^2*U + 960*H*W*U^2 -
      200*H*U^3 - 480*V^2*W*U + 840*V^2*U^2 + 160*W^3*U -
      480*W^2*U^2 + 480*W*U^3 - 235*U^4)

/-- Eight times the quartic coefficient at combined degree two. -/
def q2 (a b h d : ℤ) : ℤ :=
  9457 - 4392*a - 600*b^2 - 677*h + 1200*a*b + 232*(b*h+a*d-b*d)

/-- Eight times the quartic coefficient at combined degree three. -/
def q3 (a b h d : ℤ) : ℤ :=
  22680 - 11104*a - 1488*b^2 - 2000*h + 2976*a*b + 704*(b*h+a*d-b*d)

/-- Eight times the quartic coefficient at combined degree four. -/
def q4 (a b h d : ℤ) : ℤ :=
  29024 - 14528*a - 1920*b^2 - 2784*h + 3840*a*b + 992*(b*h+a*d-b*d)

/-- At combined degree two the tail is empty. -/
theorem degree_two (a b h d : ℤ) :
    polar a b 6 1 h d 8 2 = 10 * q2 a b h d := by unfold polar q2; ring

/-- At combined degree three the tail has zero leading derivative. -/
theorem degree_three (a b h d : ℤ) :
    polar a b 6 2 h d 8 3 - polar (a-1) (b-1) 3 0 (h-1) (d-1) 5 1 =
    10 * q3 a b h d := by unfold polar q3; ring

/-- At combined degree four the tail has a nontrivial shifted derivative. -/
theorem degree_four (a b h d : ℤ) :
    polar a b 6 3 h d 8 4 - polar (a-1) (b-1) 3 1 (h-1) (d-1) 5 2 =
    10 * q4 a b h d := by unfold polar q4; ring

/-- The largest actual combined degree always controls the maximum.
Proof by expanding in independent nonnegative chamber coordinates. -/
theorem strict_order (a b h d : ℤ) (ha : b+1 ≤ a) (hb : 7 ≤ b)
    (hh : 3 ≤ h) (hd : 3 ≤ d) :
    0 < q2 a b h d ∧ q2 a b h d < q3 a b h d ∧ q3 a b h d < q4 a b h d := by
  let u := b - 7
  let v := a - b - 1
  let x := h - 3
  let y := d - 3
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hv : 0 ≤ v := by dsimp [v]; omega
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hy : 0 ≤ y := by dsimp [y]; omega
  have e2 : q2 a b h d = 15658 + 5904*u + 4704*v + 947*x + 232*y +
      600*u^2 + 1200*u*v + 232*u*x + 232*v*y := by dsimp [u,v,x,y,q2]; ring
  have e3 : q3 a b h d - q2 a b h d = 22830 + 8912*u + 7136*v + 1981*x + 472*y +
      888*u^2 + 1776*u*v + 472*u*x + 472*v*y := by dsimp [u,v,x,y,q2,q3]; ring
  have e4 : q4 a b h d - q3 a b h d = 10728 + 4352*u + 3488*v + 1232*x + 288*y +
      432*u^2 + 864*u*v + 288*u*x + 288*v*y := by dsimp [u,v,x,y,q3,q4]; ring
  refine ⟨?_, sub_pos.mp ?_, sub_pos.mp ?_⟩
  · rw [e2]; positivity
  · rw [e3]; positivity
  · rw [e4]; positivity

/-- The simultaneous price at the displayed comparison point. -/
theorem price :
    ((2^26 + 2)^4 * q4 525 22 526 23 + 7) / 8 =
      145313422057709322409026597347434767744 := by norm_num [q4]

/-- Exact residual allowance of the graded run. -/
theorem graded_budget :
    (153972798657189644219506070747411003573 : ℕ) + 122388964769012209316083779490520912 =
    52435875175126190479447740508185965837690552500527637822603658699938581184513 / 2^128 ∧
    (2:ℕ)^30 - 213630000 + 1 = 860111825 := by norm_num

end ProximityGap.JointLinearTerminal
