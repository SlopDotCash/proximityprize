/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TelescopingQuotient

/-!
# Final comparisons for the simultaneous filtration

The primary rank and source, auxiliary rank and moments, maximum loss
in X coefficients, and rounded geometric multiplier are inputs from
filtered_incidence.py. These checks cover contact and dimension margins,
the exceptional word allowance, and the final rational comparison with
the list budget. The derivations of the inputs are in filtered-incidence.md.
-/

namespace ProximityGap.FilteredIncidence

open TelescopingQuotient

/-- Use the full loss in coefficients, including partial boundary layers. -/
def check (den A m W v l b L r s mAux Waux vaux Raux jets moment weight loss cost extra : Nat) : Bool :=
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
  let jp := 10 * vaux + b * Waux
  let D0 := k - 1
  decide (n % den = 0 ∧ 6 ≤ k ∧ k < A ∧ A < n ∧ 4 ≤ l ∧ l ≤ m ∧
    l ^ 3 ≤ 108 * (l - 3) ^ 2 ∧ 10 ≤ b ∧ 2 ≤ V ∧ w ≤ j ∧
    max (l * J) (max n (2 * Waux + vaux + 1)) < bls ∧
    D0 * v < L ∧ L + (l - 1) * (A - D0) ≤ m * A ∧ n * r + L < s ∧
    D0 * vaux ≤ mAux * A ∧ weight ≤ Waux * jets ∧
    D0 * moment + n * Raux + loss < mAux * A * jets + weight ∧
    (2 * z + k ^ 3 * (j * jp * graph b j)) * n ^ 3 * A + M * cost * (k * n) ^ 4
      + extra * M * A ^ 4 < bls * M * A ^ 4 ∧
    (extra = 0 ∨ (1 + W / l) * n ^ 2 ≤ extra))

theorem rate_2 :
    check 2 724501697 2330 1601 3110 40 47 1680771351332
      17685930093721088 18990122837991428077923686
      7600 5320 10187 22062883690511154532 10937125558069333
      67521196872029083812 45860170798037498884 281488853977907235310960950 306 0 = true := by
  decide +kernel

#print axioms rate_2

theorem rate_4 :
    check 4 476187979 2330 2202 4099 45 46 1100361441648
      52639161240363585 56520869004094097979683778
      8000 7520 14191 81530280738475793258 59893749774325774
      516543449373011491952 354403724236557586179 1964421218633068101424461509 845 56493153725735501824 = true := by
  decide +kernel

#print axioms rate_4

theorem rate_8 :
    check 8 313671439 2850 3249 6575 64 52 882513741788
      334295520056083344 358947081460144653670482470
      8000 9040 18696 142582236045754214089 157104708085977301
      1761541925871909740508 1109824314157755170389 4707416392163787347226156373 1908 58798996734949195776 = true := by
  decide +kernel

#print axioms rate_8

theorem rate_16 :
    check 16 207687292 2850 3734 8642 67 68 582628478792
      541495707733373219 581426588910243029816604274
      8000 10600 24758 251413248508313939197 410383790828512103
      5979246090004261183564 3409878723641906697617 10638659276523200308947764137 9078 0 = true := by
  decide +kernel

#print axioms rate_16

end ProximityGap.FilteredIncidence
