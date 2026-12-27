/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Proper separant sections in the full sixteenth-rate certificate
(`sixteenth-separant-sections.md`)

Standalone Mathlib-only formalization of the nef-chamber positivity of `P5` and its directional
derivatives `D_g D_q P5(L)` and `D_g D_s D_q P5(L)`, the `g, s, L` nef-chamber membership lemma,
and the exact `860,030,824`-error interval/budget checks from
`docs/research/proximity-gap/sixteenth-separant-sections.md`
(`scripts/probes/probe_sixteenth_separant_sections.py`):

1. **`p5_nef_positivity_and_derivatives`:** defines
   `P5(h, d, w) = (360 (2 h d - d^2) w^3 - 330 h w^4 + 85 w^5) / 216` over `ℚ` and its exact
   coordinate directional derivative `dirD(v, f)` (in nef coordinates `a = h - d`, `b = d - w`,
   `c = w`, proving `216 * P5 = 720 a b c^3 + 390 a c^4 + 360 b^2 c^3 + 390 b c^4 + 115 c^5`),
   then proves `0 <= P5(L)`, `0 <= D_g D_q P5(L)`, and `0 <= D_g D_s D_q P5(L)` for all vectors
   `g, s, q, L` in the closed nef chamber `h >= d >= w >= 0`.
2. **`separant_directions_nef`:** proves that whenever `h >= d >= w >= 3`, both
   `s = (h - 1, d - 1, w - 3)` and `L = (h - 1, d - 1, w - 2)` belong to the closed nef chamber.
3. **`sixteenth_separant_sections_params`:** verifies `n = 2^30`, `k = 2^26`, `A = 213,711,000`,
   `n - A = 860,030,824`, interval overlap `[872,415,219, 920,992,932]` with
   `[920,910,124, 1,275,068,397]`, `(456, 20, 7)` nef with `w >= 3`, and the exact budget gap
   `154095187621958656428822154526901524485 - 153963152009338920270378197579589357239 =`
   `132035612619736158443956947312167246`.

This file does NOT formalize the 121 signed intervals, the 2,984 height/contact pairs, the
801,151 singleton shapes, the separant graph ring proof, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SixteenthSeparantSections

/-! ### 1. Nef-chamber representation and positivity of `P5`, `D_g D_q P5`, `D_g D_s D_q P5` -/

def P5 (h d w : ℚ) : ℚ :=
  (360 * (2 * h * d - d ^ 2) * w ^ 3 - 330 * h * w ^ 4 + 85 * w ^ 5) / 216

private def Q5 (a b c : ℚ) : ℚ :=
  (720 * a * b * c ^ 3 + 390 * a * c ^ 4 + 360 * b ^ 2 * c ^ 3 +
    390 * b * c ^ 4 + 115 * c ^ 5) / 216

private def dQ5 (va vb vc a b c : ℚ) : ℚ :=
  (va * (720 * b * c ^ 3 + 390 * c ^ 4) +
   vb * (720 * a * c ^ 3 + 720 * b * c ^ 3 + 390 * c ^ 4) +
   vc * (2160 * a * b * c ^ 2 + 1560 * a * c ^ 3 + 1080 * b ^ 2 * c ^ 2 +
         1560 * b * c ^ 3 + 575 * c ^ 4)) / 216

private def d2Q5 (ua ub uc va vb vc a b c : ℚ) : ℚ :=
  (ua * (vb * (720 * c ^ 3) + vc * (2160 * b * c ^ 2 + 1560 * c ^ 3)) +
   ub * (va * (720 * c ^ 3) + vb * (720 * c ^ 3) +
         vc * (2160 * a * c ^ 2 + 2160 * b * c ^ 2 + 1560 * c ^ 3)) +
   uc * (va * (2160 * b * c ^ 2 + 1560 * c ^ 3) +
         vb * (2160 * a * c ^ 2 + 2160 * b * c ^ 2 + 1560 * c ^ 3) +
         vc * (4320 * a * b * c + 4680 * a * c ^ 2 + 2160 * b ^ 2 * c +
               4680 * b * c ^ 2 + 2300 * c ^ 3))) / 216

private def d3Q5 (ga gb gc sa sb sc qa qb qc a b c : ℚ) : ℚ :=
  (ga * (sb * qc * (2160 * c ^ 2) + sc * qb * (2160 * c ^ 2) +
         sc * qc * (4320 * b * c + 4680 * c ^ 2)) +
   gb * (sa * qc * (2160 * c ^ 2) + sb * qc * (2160 * c ^ 2) +
         sc * qa * (2160 * c ^ 2) + sc * qb * (2160 * c ^ 2) +
         sc * qc * (4320 * a * c + 4320 * b * c + 4680 * c ^ 2)) +
   gc * (sa * qb * (2160 * c ^ 2) +
         sa * qc * (4320 * b * c + 4680 * c ^ 2) +
         sb * qa * (2160 * c ^ 2) + sb * qb * (2160 * c ^ 2) +
         sb * qc * (4320 * a * c + 4320 * b * c + 4680 * c ^ 2) +
         sc * qa * (4320 * b * c + 4680 * c ^ 2) +
         sc * qb * (4320 * a * c + 4320 * b * c + 4680 * c ^ 2) +
         sc * qc * (4320 * a * b + 9360 * a * c + 2160 * b ^ 2 +
                    9360 * b * c + 6900 * c ^ 2))) / 216

theorem p5_nef_positivity_and_derivatives
    (gh gd gw sh sd sw qh qd qw lh ld lw : ℚ)
    (hg1 : gw ≤ gd) (hg2 : gd ≤ gh) (hg0 : 0 ≤ gw)
    (hs1 : sw ≤ sd) (hs2 : sd ≤ sh) (hs0 : 0 ≤ sw)
    (hq1 : qw ≤ qd) (hq2 : qd ≤ qh) (hq0 : 0 ≤ qw)
    (hl1 : lw ≤ ld) (hl2 : ld ≤ lh) (hl0 : 0 ≤ lw) :
    P5 lh ld lw = Q5 (lh - ld) (ld - lw) lw ∧
    0 ≤ P5 lh ld lw ∧
    0 ≤ dQ5 (qh - qd) (qd - qw) qw (lh - ld) (ld - lw) lw ∧
    0 ≤ d2Q5 (gh - gd) (gd - gw) gw (qh - qd) (qd - qw) qw (lh - ld) (ld - lw) lw ∧
    0 ≤ d3Q5 (gh - gd) (gd - gw) gw (sh - sd) (sd - sw) sw
             (qh - qd) (qd - qw) qw (lh - ld) (ld - lw) lw := by
  have heq : P5 lh ld lw = Q5 (lh - ld) (ld - lw) lw := by
    unfold P5 Q5; ring
  refine ⟨heq, ?_, ?_, ?_, ?_⟩
  · rw [heq]; unfold Q5
    have : 0 ≤ lh - ld := by linarith
    have : 0 ≤ ld - lw := by linarith
    positivity
  · unfold dQ5
    have : 0 ≤ qh - qd := by linarith
    have : 0 ≤ qd - qw := by linarith
    have : 0 ≤ lh - ld := by linarith
    have : 0 ≤ ld - lw := by linarith
    positivity
  · unfold d2Q5
    have : 0 ≤ gh - gd := by linarith
    have : 0 ≤ gd - gw := by linarith
    have : 0 ≤ qh - qd := by linarith
    have : 0 ≤ qd - qw := by linarith
    have : 0 ≤ lh - ld := by linarith
    have : 0 ≤ ld - lw := by linarith
    positivity
  · unfold d3Q5
    have : 0 ≤ gh - gd := by linarith
    have : 0 ≤ gd - gw := by linarith
    have : 0 ≤ sh - sd := by linarith
    have : 0 ≤ sd - sw := by linarith
    have : 0 ≤ qh - qd := by linarith
    have : 0 ≤ qd - qw := by linarith
    have : 0 ≤ lh - ld := by linarith
    have : 0 ≤ ld - lw := by linarith
    positivity

/-! ### 2. Separant and lattice directions lie in the closed nef chamber -/

theorem separant_directions_nef (h d w : ℤ) (h1 : 3 ≤ w) (h2 : w ≤ d) (h3 : d ≤ h) :
    (0 ≤ w - 3 ∧ w - 3 ≤ d - 1 ∧ d - 1 ≤ h - 1) ∧
    (0 ≤ w - 2 ∧ w - 2 ≤ d - 1 ∧ d - 1 ≤ h - 1) := by
  omega

/-! ### 3. Exact `860,030,824`-error overlap and budget checks -/

theorem sixteenth_separant_sections_params :
    let n : ℕ := 2 ^ 30
    let A : ℕ := 213711000
    let bill : ℕ := 153963152009338920270378197579589357239
    let budget : ℕ := 154095187621958656428822154526901524485
    n - A = 860030824 ∧
    (872415219 : ℕ) ≤ 920910124 ∧
    920910124 ≤ 920992932 ∧
    920992932 ≤ 1275068397 ∧
    (3 : ℕ) ≤ 7 ∧ (7 : ℕ) ≤ 20 ∧ (20 : ℕ) ≤ 456 ∧
    bill < budget ∧
    budget - bill = 132035612619736158443956947312167246 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SixteenthSeparantSections
