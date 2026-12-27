/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Scalar-dependent pole choices reduce to one common pole (`mca-split-poles.md`)

Standalone Mathlib-only formalization of the uniform degree/triple inequalities, the affine
interpolation identity from a nonzero three-term linear relation, and the explicit
`F_257` three-row polynomial example (`P, Q, R`) from
`docs/research/proximity-gap/mca-split-poles.md`:

1. **`split_poles_degree_conditions`:** for `j k t r M q : ℕ` with `1 ≤ r`, `k + 3 * r ≤ t`,
   `2 * r < M`, `M ≤ q`, and `j < r`, proves:
   - `j + 1 ≤ r`,
   - `3 * (j + 1) ≤ t - k`,
   - `j + 1 ≤ t - k`,
   - `3 ≤ M`,
   - `M ≤ q`.
2. **`split_poles_affine_reduction`:** over any field `K`, for `l0 l1 l2 c0 c1 c2 a0 a1 a2 : K`
   with `l0 ≠ l1`, `c2 ≠ 0`, `c0 + c1 + c2 = 0`, `c0 * l0 + c1 * l1 + c2 * l2 = 0`, and
   `c0 * a0 + c1 * a1 + c2 * a2 = 0`, setting `a1s = (a1 - a0) / (l1 - l0)` and
   `a0s = a0 - a1s * l0`, proves `a2 = a0s + l2 * a1s`.
3. **`split_poles_f257_example`:** verifies over `ZMod 257`:
   - `Nat.Prime 257`, `(16 : ZMod 257) ^ 2 = -1`,
   - `∀ x : ZMod 257, ((x - 1) ^ 4 - 16) - (-8 * x * (x ^ 2 + 1)) = (x + 1) ^ 4 - 16`,
   - roots of `P(x) = -8*x*(x^2+1)` contain `16` and `-16`,
   - roots of `Q(x) = (x-1)^4 - 16` contain `1+2, 1-2, 1+32, 1-32`,
   - roots of `R(x) = (x+1)^4 - 16` contain `-1+2, -1-2, -1+32, -1-32`,
   - `Q(0) = -15`, `(-15 : ZMod 257) ≠ 0`, `P(0) = 0`.
4. **`split_poles_f257_counts`:** verifies `2 + 4 + 4 + 3 * 82 = 256`, `82 + 2 + 4 = 88`,
   `82 + 4 + 4 = 90`, and `5 + 1 + 1 < 88`.

This file does NOT formalize the rational polar-part separation proof, the converse transfer
construction, or `scripts/probes/probe_mca_split_poles.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaSplitPoles

/-! ### 1. Uniform degree/triple conditions -/

theorem split_poles_degree_conditions (j k t r M q : ℕ)
    (hr : 1 ≤ r) (ht : k + 3 * r ≤ t) (hM : 2 * r < M) (hMq : M ≤ q) (hj : j < r) :
    j + 1 ≤ r ∧ 3 * (j + 1) ≤ t - k ∧ j + 1 ≤ t - k ∧ 3 ≤ M ∧ M ≤ q := by
  omega

/-! ### 2. Affine dependence from a three-term scalar relation -/

theorem split_poles_affine_reduction {K : Type*} [Field K]
    (l0 l1 l2 c0 c1 c2 a0 a1 a2 : K)
    (hl : l0 ≠ l1) (hc2 : c2 ≠ 0)
    (h1 : c0 + c1 + c2 = 0)
    (h2 : c0 * l0 + c1 * l1 + c2 * l2 = 0)
    (h3 : c0 * a0 + c1 * a1 + c2 * a2 = 0) :
    let a1s : K := (a1 - a0) / (l1 - l0)
    let a0s : K := a0 - a1s * l0
    a2 = a0s + l2 * a1s := by
  dsimp only
  have hden : l1 - l0 ≠ 0 := sub_ne_zero.mpr hl.symm
  have hcomb : c2 * (a2 - (a0 + (l2 - l0) * ((a1 - a0) / (l1 - l0)))) = 0 := by
    have hc1l : c1 * (l1 - l0) + c2 * (l2 - l0) = 0 := by
      linear_combination h2 - l0 * h1
    have hc1a : c1 * (a1 - a0) + c2 * (a2 - a0) = 0 := by
      linear_combination h3 - a0 * h1
    field_simp [hden]
    linear_combination (l1 - l0) * hc1a - (a1 - a0) * hc1l
  have hzero := (mul_eq_zero.mp hcomb).resolve_left hc2
  linear_combination hzero

/-! ### 3. Explicit `F_257` polynomial identity and roots -/

theorem split_poles_f257_example :
    let P (x : ZMod 257) : ZMod 257 := -8 * x * (x ^ 2 + 1)
    let Q (x : ZMod 257) : ZMod 257 := (x - 1) ^ 4 - 16
    let R (x : ZMod 257) : ZMod 257 := (x + 1) ^ 4 - 16
    Nat.Prime 257 ∧
    (16 : ZMod 257) ^ 2 = -1 ∧
    (∀ x : ZMod 257, Q x - P x = R x) ∧
    (P 16 = 0 ∧ P (-16) = 0) ∧
    (Q 3 = 0 ∧ Q (-1) = 0 ∧ Q 33 = 0 ∧ Q (-31) = 0) ∧
    (R 1 = 0 ∧ R (-3) = 0 ∧ R 31 = 0 ∧ R (-33) = 0) ∧
    (Q 0 = -15 ∧ (-15 : ZMod 257) ≠ 0 ∧ P 0 = 0) := by
  refine ⟨by norm_num, by decide, fun x => by ring, by decide, by decide, by decide, by decide⟩

/-! ### 4. Support partition counts for `F_257^*` -/

theorem split_poles_f257_counts :
    2 + 4 + 4 + 3 * 82 = 256 ∧
    82 + 2 + 4 = 88 ∧
    82 + 4 + 4 = 90 ∧
    5 + 1 + 1 < 88 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaSplitPoles
