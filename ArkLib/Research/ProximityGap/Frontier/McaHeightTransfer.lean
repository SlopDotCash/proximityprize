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

#print axioms eighth_adjusted
#print axioms sixteenth_adjusted

end ProximityGap.McaThirdBudget
