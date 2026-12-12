/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TelescopingQuotient

/-!
# Comparing the coupled incidence bounds with the prize budget

The local ranks, monomial counts, largest loss and active residual cell
come from coupled_incidence.py. Lean recomputes the charge for this cell,
including the degrees left for deletion. The rank bounds, the proof that
the supplied cell is maximal and the geometric estimates remain external.
-/

namespace ProximityGap.CoupledIncidence

open TelescopingQuotient

/-- The parameters d and w0 are the final degrees. The numerator and denominator
give the multiplier for the last chart. The deleted factors use the remaining degrees.
The last two arguments enlarge only the deletion caps when the auxiliary
polynomial is multiplied by a further factor. -/
def checkWithPadding (den A m W v l b L r z4 p4 mAux Waux vaux Raux jets moment weight loss
    d w0 num denom extra dv dw : Nat) : Bool :=
  let n := 2 ^ 30
  let k := n / den
  let J := 10 * v + b * W
  let w := 10 + 4 * b
  let M := 10 * (10 + b) * (10 + 2 * b) * (10 + 3 * b) * w
  let U := (2 * J + l - 1) / l
  let V := 2 * v / l
  let E := w + k * (b + U)
  let D := w + k * (b + 2 * J)
  let R := w + k * (b + 2 * U)
  let C := E ^ 2 * (E + 3 * k * (U + b))
  let z := J ^ 3 * (D ^ 2 + J * D + J ^ 2) + U ^ 2 * (C + U * (R ^ 2 + U * R + U ^ 2))
    + w * (U * C + V * U ^ 2 * R ^ 2) + M * V * (V + 1) * (2 * k * V) ^ 2
  let j := 10 * (v / l) + b * (W / l)
  let s := v / l - d
  let t := W / l - w0
  let a := 2 * (s - 1)
  let f := 2 * t - 7
  let deletion := f ^ 2 * (12 * f * (s * (Waux + dw) + (vaux + dv) * t) +
    (36 * a - 25 * f) * t * (Waux + dw))
  let scale := 288 * denom
  let charge := 2 * z * n ^ 3 * A * scale + M *
    (deletion * (k * n) ^ 3 * A * denom + 288 * num * (k * n) ^ 4 + scale * extra * A ^ 4)
  let D0 := k - 1
  decide (n % den = 0 ∧ 6 ≤ k ∧ k < A ∧ A < n ∧ 4 ≤ l ∧ l ≤ m ∧
    l ^ 3 ≤ 108 * (l - 3) ^ 2 ∧ 10 ≤ b ∧ 2 ≤ V ∧ w ≤ j ∧
    max (l * J) (max n (2 * (Waux + dw) + (vaux + dv) + 1)) < bls ∧
    D0 * v < L ∧ L + (l - 1) * (A - D0) ≤ m * A ∧ n * r + L + D0 * p4 < L * z4 ∧
    D0 * vaux ≤ mAux * A ∧ weight ≤ Waux * jets ∧
    D0 * moment + n * Raux + loss < mAux * A * jets + weight ∧
    d + 2 ≤ v / l ∧ w0 + 4 ≤ W / l ∧ f ≤ a ∧ 0 < denom ∧
    charge < bls * M * scale * A ^ 4 ∧
    (extra = 0 ∨ (1 + W / l) * n ^ 2 ≤ extra))

/-- The original check uses the auxiliary support directly for deletion. -/
def check (den A m W v l b L r z4 p4 mAux Waux vaux Raux jets moment weight loss
    d w0 num denom extra : Nat) : Bool :=
  checkWithPadding den A m W v l b L r z4 p4 mAux Waux vaux Raux jets moment weight loss
    d w0 num denom extra 0 0

theorem rate_2 :
    check 2 724493539 2330 1601 3110 39 50 1680770730503
      17685913755502089 28257419174263 53093094054204330
      7600 5320 10187 22062865650432683601 10937125558069333
      67521196872029083812 45860170798037498884 281475632146939191657677947
      8 7 368767211351 1207959552 0 = true := by
  decide +kernel

#print axioms rate_2

theorem rate_4 :
    check 4 476146021 2330 2202 4099 44 49 1100360007448
      52638986006690597 131192090778516 327221488449687298
      8000 7520 14190 81529962451774407591 59888323937370819
      516466451320783725547 354371214284501076912 1944659869370527200043875430
      14 8 35808561509305 38654705664 58798996734949195776 = true := by
  decide +kernel

#print axioms rate_4

theorem rate_8 :
    check 8 313667735 2850 3249 6575 64 55 882508089986
      334290166596813304 1017061960659174 4013062112662827646
      8000 9040 18696 142578061077408952375 157104708085977301
      1761541925871909740508 1109824314157755170389 4707243024348724610068691583
      17 9 1908 1 58798996734949195776 = true := by
  decide +kernel

#print axioms rate_8

theorem rate_16 :
    check 16 207683305 2850 3734 8642 67 67 582615962286
      541467661842871322 2405946545370524 12224113927751286418
      8000 10600 24757 251401596398537735661 410363546295372989
      5978744875852802999152 3409708779761578284504 10638083432052861681133963699
      14 9 869635 96 0 = true := by
  decide +kernel

#print axioms rate_16

end ProximityGap.CoupledIncidence
