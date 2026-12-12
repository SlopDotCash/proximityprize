/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaThirdBudget

/-!
# Third-order MCA interpolation with adjusted scalar heights

The moments and maximal losses are inputs computed in probe_mca_height_transfer.py.
These comparisons do not assert the geometric hypotheses or maximality of a loss.
-/

set_option autoImplicit false

namespace ProximityGap.McaThirdBudget

/-- The eighth-rate arithmetic at scalar heights 2148 and 27924. -/
theorem eighth_adjusted : check 8 324497023 6 749244802 2148 118 48 73550315520 13
    49 600 570 1450 27924 684348674 47130046992 4242824815
    168750785144840 143027275175593440 12098027517490126
    118130280861125899026404560432491357972 668441330000586879200640 190 8 5 = true := by
  decide +kernel

/-- The sixteenth-rate arithmetic at scalar heights 3302 and 99060. -/
theorem sixteenth_adjusted : check 16 215946738 13 857795087 3302 179 66 455840480700 30
    56 1200 1308 3861 99060 4111673698 424387749720 19783463476
    19796206050679006 43829783890075905624 1933938465479050925
    68005884427570715377777622784287725613 111993754121462226531889500 271 9 7 = true := by
  decide +kernel

/-- Arithmetic for the quarter-rate two-stage argument at the supplied
moments and strip maxima. The second embedding uses jet degree 22. -/
theorem quarter_adjusted :
    let n := 2^30
    let k := 2^28
    let A := 487024917
    let h := 2260
    let v := 96
    let q := 42
    let p := 41749884540
    let r := 55728000
    let room := 104695434876016026708066269574317414050
    let b := 52435875175126190479447740508185965837690552500527637822603658699938581184513
    let u := k * n
    let lower := 3 * q^2 * (h * (2 * v - q) - v^2) + 7 * q^4 / 8
    let first := 3 * q * (h * (2 * v - q) - v^2) + q^3
    let curve := 2 * u + A
    let surface := 3 * u^2 + A * curve
    let sing := 4 * u^3 + A * surface
    let exc := (5 * h + 4 * (3 * p + 845 * r) * k^3) * A^3 +
      (p + lower) * sing + first * A * surface + (2 * h * v - v^2) * A^2 * curve
    let fits := fun (m V C J R loss : ℕ) =>
      (k - 1) * V < m * A ∧ m * A < b ∧ (k - 1) * J + n * R + loss < m * A * C
    n - A + 1 = 586716908 ∧ n - A + 1 ≤ 3 * k ∧
    6300 ≤ 3 * h ∧ 286 ≤ 3 * v ∧ 126 ≤ 3 * q ∧
    507000 ≤ 845 * 600 ∧ 10885 ≤ 845 * 22 ∧ 4860 ≤ 845 * 12 ∧
    216 * p + 330 * h * q^4 = 360 * (2 * h * v - v^2) * q^3 + 85 * q^5 ∧
    216 * r + 330 * 600 * 12^4 = 360 * (2 * 600 * 22 - 22^2) * 12^3 + 85 * 12^5 ∧
    exc + room * A^3 ≤ (b / 2^128) * A^3 ∧
    fits 53 v 395174493 22390666928 3902168781 0 ∧
    fits 158 286 84720491471 14421560578194 2402965556515 66857012462454665724 ∧
    fits 6000 10885 2309752631073828226 14880060404595603869920 2489708841409186987546
      81578733745667597507453134932 ∧
    fits 4800 8708 5130067669178569375 26560534876394010262500 4344144445813857166736
      198368888090925094873610436702 := by
  decide +kernel

#print axioms quarter_adjusted
#print axioms eighth_adjusted
#print axioms sixteenth_adjusted

end ProximityGap.McaThirdBudget
