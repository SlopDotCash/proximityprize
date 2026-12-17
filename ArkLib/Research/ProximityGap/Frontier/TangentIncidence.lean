/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.DiscriminantCaps

/-!
# Terminal charges for two phases of auxiliary deletion

Check the complete terminal degree tables for the clipped supports of
`tangent_caps.py`. Every cell uses the same terminal degrees in both
deletion charges. The order of tangency, the residual boundaries and
the geometric bounds are inputs to this arithmetic calculation.
-/

namespace ProximityGap.TangentIncidence

open TerminalCaps

private def n : Nat := 2 ^ 30

/-- Early deletions carry multiplicity h+1. The late support is recorded
before adding the degree allowance for the second derivative. -/
structure Data where
  p : Profile
  early : Support
  late : Support
  h : Nat
  s : Nat
  t : Nat
  one : List Nat
  two : List Nat

def eighth : Data :=
  ⟨⟨n / 8, 312505147, 2352, 2799, 5399, 47, 51⟩,
   ⟨11035, 13030, 25693, 1827⟩, ⟨66000, 78200, 153670, 10700⟩, 6, 65, 18,
   [42, 40, 38, 34, 30, 25, 17, 12, 9, 6], [30, 16, 10, 7, 5]⟩

def sixteenth : Data :=
  ⟨⟨n / 16, 206116160, 1962, 2813, 5921, 40, 58⟩,
   ⟨10805, 15441, 33185, 2135⟩, ⟨64800, 92700, 199022, 12900⟩, 8, 90, 24,
   [55, 52, 50, 46, 42, 39, 34, 30, 23, 17, 12, 6], [42, 36, 30, 21, 14, 10, 7]⟩

/-- Common denominator. Linear multipliers have scale 7200 n and quadratic
multipliers have scale 7200 k n. The extra k n cancels against one power
of the incidence parameter k n / A. -/
def divisor (x : Data) : Nat :=
  (outside x.p).2 * 7200 * (x.h + 1) * x.p.A ^ 4

/-- Numerator for a terminal multiplier in units of 1 / (7200 k n).
Set discount to false for the control without tangent multiplicity. -/
def cost (x : Data) (d w mult : Nat) (discount : Bool := true) : Nat :=
  let p := x.p
  let a := deletion (p.v / p.ell - d) (p.W / p.ell - w) x.early
  let b := deletion (max (x.s - d) (x.t - w)) (x.t - w)
    {x.late with W := x.late.W + x.t, v := x.late.v + x.s}
  let j := (if discount then a else (x.h + 1) * a) + (x.h + 1) * b
  let (z, M) := outside p
  z * n ^ 3 * 7200 * (x.h + 1) * p.A +
    M * (p.k * n) ^ 3 * (25 * j * p.A + (x.h + 1) * mult)

/-- Both calls to deletion stay in the chamber with nonnegative coefficients. -/
def cell (x : Data) (limit d w mult : Nat) : Bool :=
  decide (d ≤ x.s ∧ w ≤ x.t) &&
    chamber (x.p.v / x.p.ell - d) (x.p.W / x.p.ell - w) &&
    chamber (max (x.s - d) (x.t - w)) (x.t - w) &&
    decide (cost x d w mult ≤ limit)

private def quadratic (x : Data) (d w : Nat) :=
  DiscriminantCaps.quadratic x.p.A x.p.k d w

/-- A linear factor of weight j in a split of a row (w,top) has
4 ≤ j ≤ w-4 and degree at most top-1. Enlarge to the degree cap of
the quadratic row at j+4. Check this containment for each possible j. -/
private def cover (x : Data) (w top : Nat) : Bool :=
  (List.range (w - 7)).all fun i => decide (top ≤ x.two[i]?.getD 0)

/-- Each possible summand costs at most 1000 in the original multiplier
units. For j = i+4, test every admissible degree strictly below the cap
for the row at j+4. This also covers the complementary summand. -/
def summands (x : Data) : Bool :=
  x.two.zipIdx.all fun e =>
    (List.range e.1).all fun d =>
      decide (4*d < e.2 + 4) || decide (linear x.p d (e.2 + 4) ≤ 1000 * 7200 * n)

private def rows (x : Data) (limit : Nat) (two : Bool) (caps : List Nat) : Bool :=
  caps.zipIdx.all fun entry =>
    let w := entry.2 + if two then 8 else 4
    let lo := (w + 3) / 4
    decide (lo ≤ entry.1) && (!two || cover x w entry.1) &&
      (List.range (entry.1 + 1 - lo)).all fun i =>
        let d := i + lo
        if two then cell x limit d w (max (quadratic x d w) (2000 * 7200 * x.p.k * n))
        else cell x limit d w (x.p.k * linear x.p d w)

private def count (start : Nat) (caps : List Nat) : Nat :=
  (caps.zipIdx.map fun e => e.1 + 1 - (start + e.2 + 3) / 4).sum

/-- The comparison uses the exact numerator at the claimed quadratic cell.
The two strict lower comparisons verify upward rounding in both controls. -/
def check (x : Data) (cells d w num den ceiling control : Nat) : Bool :=
  let m := quadratic x d w
  let top := cost x d w m
  let raw := cost x d w m false
  let D := divisor x
  decide (x.s ≤ x.p.v / x.p.ell ∧ x.t ≤ x.p.W / x.p.ell ∧
    1 + count 4 x.one + count 8 x.two = cells ∧
    8 ≤ w ∧ w ≤ 4*d ∧ d ≤ x.two[w-8]?.getD 0 ∧
    m * den = 7200 * x.p.k * n * num ∧
    (ceiling - 1) * D < top ∧ top ≤ ceiling * D ∧ ceiling < TelescopingQuotient.bls ∧
    TelescopingQuotient.bls * D < raw ∧ (control - 1) * D < raw ∧ raw ≤ control * D) &&
  summands x && cell x top 0 0 0 && rows x top false x.one && rows x top true x.two

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem eighth_max :
    check eighth 298 16 9 322861255066433 103079215104
      151695931890711028436763258897218885325
      166575826677137569170444576320194659013 = true := by decide +kernel

#print axioms eighth_max

theorem sixteenth_max :
    check sixteenth 531 21 11 15399617852815 1610612736
      153705165569418744118753781516858837283
      171507768040817853094581856202958499496 = true := by decide +kernel

#print axioms sixteenth_max

end ProximityGap.TangentIncidence
