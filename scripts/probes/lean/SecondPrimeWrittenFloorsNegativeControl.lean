/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeWrittenFloors

/-! # Negative control for `SecondPrimeWrittenFloors` (unbuilt probe; EXPECTED TO FAIL)

This file lives outside the default build. Run it with the throttled wrapper `lean-check.sh`.
The expected outcome is a failure with exactly four errors, at `N1`–`N4`.

`P1` and `P2` restate the binding table entries of the two headline windows at the new floors.
They must be accepted. `N1`–`N4` state hypotheses of the same windows one error past the floors.
They must be rejected (`decide` proves each proposition false):

* rate `1/4`, `529,979,156` errors (`t = 543,762,668`, `H = 11,041,233`, `c = t - 47`, head cap
  `1,664,906,494` at `p = 4`): `N1`, `N2`;
* rate `1/2`, `310,289,902` errors (`t = 763,451,922`, `H = 1,212,070`, `c = t - 255`): `N3`, `N4`.

`scripts/probes/p2_written_floors/final_windows.py --next` is the integer analogue. The final
`#print axioms` lines give the full axiom lists of the headline theorems. -/

set_option autoImplicit false

namespace ProximityGapProbes.SecondPrimeWrittenFloorsNegativeControl

open ArkLib.ProximityGap.Frontier.SecondPrimeConditionedPipeline
open ArkLib.ProximityGap.Frontier.SecondPrimeAnchoredPipeline
open ArkLib.ProximityGap.Frontier.SecondPrimeWrittenFloors

/-- P1 (accepted): the binding entry `(34, 34)` of the certified rate-`1/4` table at `p = 4`. -/
theorem P1 : 34 * cost 1073741824 268435455 543762669 (quarterL 4) (quarterPrim 4)
    (quarterComp 4) 4 (quarterLevels 4) 34 34 ≤
      34 * (2147483648 - (quarterCap 4 + (quarterPrim 4).s)) := by
  decide +kernel

/-- P2 (accepted): the binding linear row `(36, 1)` of the certified rate-`1/2` table at `p = 0`. -/
theorem P2 : 36 * costA 1073741824 536870911 763451923 763451668 (halfAL 0) (halfAPrim 0)
    (halfAComp 0) 0 (halfALevels 0) 36 1 ≤
      1 * (2147483648 - (halfACap 0 + (halfAPrim 0).s)) := by
  decide +kernel

/-- N1 (must fail): one error later the rate-`1/4` companion `(39, 71, 883, 2)` of `p = 4` no
longer satisfies `Shape.ok`. -/
theorem N1 : (⟨39, 71, 883, 2⟩ : Shape).ok 1073741824 268435455 543762668 543762621 4 := by
  decide +kernel

/-- N2 (must fail): one error later, with companion scalar degree `884` and the least primary
`(19, 34, 150841, 1)`, the entry `(34, 34)` of the rate-`1/4` table at `p = 4` exceeds the
budget. -/
theorem N2 : 34 * cost 1073741824 268435455 543762668 11041233 ⟨19, 34, 150841, 1⟩
    ⟨39, 71, 884, 2⟩ 4 (quarterLevels 4) 34 34 ≤ 34 * (2147483648 - (1664906494 + 150841)) := by
  decide +kernel

/-- N3 (must fail): one error later the rate-`1/2` primary `(26, 36, 1026607, 0)` of `p = 0` no
longer satisfies `Shape.ok`. -/
theorem N3 : (⟨26, 36, 1026607, 0⟩ : Shape).ok 1073741824 536870911 763451922 763451667 0 := by
  decide +kernel

/-- N4 (must fail): one error later, with the least primary `(26, 36, 1027342, 0)`, the linear
row `(36, 1)` of the rate-`1/2` table at `p = 0` exceeds the budget. -/
theorem N4 : 36 * costA 1073741824 536870911 763451922 763451667 59638252 ⟨26, 36, 1027342, 0⟩
    ⟨41, 58, 1456, 0⟩ 0 (halfALevels 0) 36 1 ≤ 1 * (2147483648 - (0 + 1027342)) := by
  decide +kernel

#print axioms P1
#print axioms P2
#print axioms quarter_safety
#print axioms half_anchored_safety
#print axioms second_prime_written_floor_rates
#print axioms quarter_table
#print axioms halfA_table

end ProximityGapProbes.SecondPrimeWrittenFloorsNegativeControl
