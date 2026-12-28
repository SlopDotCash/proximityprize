/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Literature Routes Screen Counts (17 December 2026)

Exact partition identities for the four-table relevance screen reported in
`literature-routes-2026-12.md`: 91 references reduced to 88 distinct papers
(two double-counted papers and one HTML/abstract pair), classified into
`5 Used`, `41 Test`, `25 Boundary`, and `17 Outside`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.LiteratureRoutes202612

/-- Status counts across all four tables sum to 88 distinct papers. -/
theorem status_counts_sum :
    5 + 41 + 25 + 17 = (88 : ℕ) := by
  norm_num

/-- Section totals across the four tables sum to 88 distinct papers. -/
theorem section_counts_sum :
    25 + 24 + 14 + 25 = (88 : ℕ) := by
  norm_num

/-- Accounting for the two duplicate entries (`2612.20746`, `2610.34377`) and
the HTML/abstract pair (`2609.05870`) maps 91 raw references to 88 rows. -/
theorem raw_references_to_distinct :
    91 - 3 = (88 : ℕ) := by
  norm_num

/-- The per-section breakdown of Used papers sums to 5. -/
theorem used_by_section :
    4 + 1 + 0 + 0 = (5 : ℕ) := by
  norm_num

/-- The per-section breakdown of Test, Boundary, and Outside papers sums to
41, 25, and 17 respectively, and each section matches its row total. -/
theorem full_contingency_table :
    10 + 13 + 9 + 9 = (41 : ℕ) ∧
      9 + 5 + 3 + 8 = (25 : ℕ) ∧
      2 + 5 + 2 + 8 = (17 : ℕ) ∧
      4 + 10 + 9 + 2 = (25 : ℕ) ∧
      1 + 13 + 5 + 5 = (24 : ℕ) ∧
      0 + 9 + 3 + 2 = (14 : ℕ) ∧
      0 + 9 + 8 + 8 = (25 : ℕ) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.LiteratureRoutes202612
