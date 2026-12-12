/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX - License - Identifier: MIT OR Apache - 2.0
-/
import Mathlib.Data.Nat.Basic

/-! # Numerical part of the two-profile MCA quotient estimate

The input moments count monomials, their total jet degrees and local ranks.
The rank calculation and the geometric estimates are external to this file.
The checks include both interpolation inequalities, the dilation, the volume
comparisons, the entire fourth - power sum and the final BLS field budget.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace ProximityGap.McaQuotientBudget

private def n : ℕ := 2^30
private def scale : ℕ := 2^20
private def budget : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513 / 2^128

/-- The five support parameters and the three moments from the rank verifier. -/
structure Profile where
  m : ℕ
  w : ℕ
  a : ℕ
  v : ℕ
  h : ℕ
  columns : ℕ
  moment : ℕ
  ranks : ℕ

private def valid (x : Profile) (k A : ℕ) : Prop :=
  (k - 1) * x.v < x.m * A ∧ x.m * A < budget ∧ x.h < budget ∧
  x.v < k ∧ x.w + 1 < x.v ∧ x.v < x.h ∧ 2 * (x.a + 1) < x.w + 1 ∧ 0 < x.a

private instance (x : Profile) (k A : ℕ) : Decidable (valid x k A) := by
  unfold valid
  infer_instance

/-- Normalized volume when h > v > w > 2a > 0. -/
def vol (h v w a : ℕ) : ℕ :=
  12 * a * (w - a) * (h * (2 * v - w) - v^2) + w^4 - (w - a)^4 - a^4

/-- Sum of fourth powers of successive positive differences, starting at index one. -/
def quartics (top step : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => quartics top step i + (top - (i + 1) * step)^4

/-- Check the cleared inequalities using only natural arithmetic. -/
def check (r A : ℕ) (p x : Profile) (d top bot g stop : ℕ) : Bool :=
  let k := n / r
  let U := 2 * k * n
  let q := p.w + 1
  let P := vol p.h p.v q (p.a + 1)
  let first := 3 * q * (p.h * (2 * p.v - q) - p.v^2) + q^3
  let zeroth := 2 * p.h * p.v - p.v^2
  let exc := 4 * p.h * A^2 + ((d + 1) * P + first) * (U^2 + U * A + A^2) + zeroth * (U * A + A^2)
  let step := g + bot - top
  let loss := (A - (k - 1)) * quartics top step stop
  decide (r * k = n ∧ 4 ≤ k ∧ k < A ∧ A ≤ n ∧ valid p k A ∧ valid x k A ∧
    x.h ≤ d * p.h ∧ x.v ≤ d * p.v ∧ x.w ≤ d * q ∧ x.a ≤ d * (p.a + 1) ∧
    A * (n - A + 1) ≤ p.h * U ∧ n - A + 1 ≤ k * r ∧
    x.v + 3 < x.h + 4 - r ∧ 1 < x.a ∧
    vol (x.h + 4) (x.v + 3) (x.w + 3) (x.a + 1) * scale^4 ≤ top^4 ∧
    bot^4 ≤ vol (x.h + 4 - r) (x.v + 3) (x.w + 1) (x.a - 1) * scale^4 ∧
    0 < step ∧ top ≤ stop * step ∧
    (k - 1) * p.moment + n * p.ranks < p.m * A * p.columns ∧
    ((k - 1) * x.moment + n * x.ranks) * (24 * scale^4) + loss <
      x.m * A * x.columns * (24 * scale^4) ∧
    exc * scale^4 + 4 * k^3 * g^4 * A^2 ≤ budget * A^2 * scale^4)

theorem half : check 2 731866522
    ⟨868, 394, 188, 1183, 1083973, 41830490848545, 28721035217651805, 10387742702204844⟩
    ⟨11718, 5319, 2538, 15974, 4680814, 439377307126243434, 4072619158438457245866,
      1471744324255546574448⟩ 14 59759264582 59748609619 740633935 82 = true := by
  decide +kernel

theorem quarter : check 4 488192247
    ⟨1512, 966, 474, 2749, 523933, 277289997581950, 445474365097757550, 79255151566057875⟩
    ⟨13608, 8694, 4266, 24748, 9016744, 3470989737991852281, 50212123825287399929274,
      8911061569086389575668⟩ 18 100182816632 100172292880 1245312398 82 = true := by
  decide +kernel

theorem eighth : check 8 326336848
    ⟨1234, 962, 428, 3000, 3961904, 2290475728341515, 3968445969055722440, 362971806072513823⟩
    ⟨11723, 9139, 4066, 28503, 13938395, 6876200717988961737, 113175943172018280149603,
      10338844730432886986882⟩ 10 118853925477 118840535970 2093354061 58 = true := by
  decide +kernel

theorem sixteenth : check 16 219208651
    ⟨1524, 1446, 588, 4977, 8443258, 18170716875180745, 51590174124478838690,
      2429080938935487923⟩
    ⟨14478, 13737, 5586, 47289, 29753002, 54725798332210072584, 1476138367485971267879708,
      69411900994374680335989⟩ 10 199625222761 199608563655 3511386363 58 = true := by
  decide +kernel

#print axioms half
#print axioms quarter
#print axioms eighth
#print axioms sixteenth

end ProximityGap.McaQuotientBudget
