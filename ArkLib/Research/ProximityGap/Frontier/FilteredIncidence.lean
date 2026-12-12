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
def check (den A m W v l b L r s mAux Waux vaux Raux jets moment loss cost extra : Nat) : Bool :=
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
    D0 * moment + n * Raux + loss < mAux * A * jets ∧
    (2 * z + k ^ 3 * (j * jp * graph b j)) * n ^ 3 * A + M * cost * (k * n) ^ 4
      + extra * M * A ^ 4 < bls * M * A ^ 4 ∧
    (extra = 0 ∨ (1 + W / l) * n ^ 2 ≤ extra))

theorem rate_2 :
    check 2 724512710 2330 1601 3110 40 47 1680771351332
      17685930093721088 18990122837991428077923686
      7600 5320 10228 22064750539549020393 10993448582938905
      68096142309897674788 282505034630315414051219556 306 0 = true := by
  decide +kernel

#print axioms rate_2

theorem rate_4 :
    check 4 476196039 2330 2202 4099 45 46 1100361441648
      52639161240363585 56520869004094097979683778
      8000 7520 14262 81530364617196158776 60278984198127579
      522024179520439771687 1964547414345299919640924371 845 56493153725735501824 = true := by
  decide +kernel

#print axioms rate_4

theorem rate_8 :
    check 8 313682856 2850 3249 6575 64 52 882513741788
      334295520056083344 358947081460144653670482470
      8000 9040 18836 142582236045754214089 158584604202747981
      1789314396347286706728 4707950232512224393651018947 1908 58798996734949195776 = true := by
  decide +kernel

#print axioms rate_8

theorem rate_16 :
    check 16 207700462 2850 3734 8642 67 68 582628478792
      541495707733373219 581426588910243029816604274
      8000 10600 25006 251413248508313939197 415404435047012375
      6104172269771094201604 10640561071943814398471906489 9078 0 = true := by
  decide +kernel

#print axioms rate_16

end ProximityGap.FilteredIncidence
