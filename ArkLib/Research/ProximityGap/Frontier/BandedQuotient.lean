/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.StoppedQuotient

/-!
# Finite tests on an interval of excess degrees

The grade interval determines a lower local rank and an upper support
for the terminal coefficient widths. The bounds may use opposite ends
of that interval. The excess interval need not start at zero. The
centering constant in the local tests is free, because the total
marking probability is fixed.

The polynomial spaces, ranks, and numerical certificates are inputs.
-/

namespace ProximityGap.BandedQuotient

open Finset TelescopingQuotient

/-- After shifting the contact centre the total correction is deterministic. -/
theorem shift {ι : Type*} (sites : Finset ι) (p : ι → ℝ) (g : ι → ℕ)
    (s H c e : ℝ) (mass : ∑ i ∈ sites, p i = sites.card * s)
    (contact : ∑ i ∈ sites, p i * g i ≤ sites.card * s * H + e) :
    ∑ i ∈ sites, p i * ((g i : ℝ) - c) ≤ e - sites.card * s * (c - H) := by
  simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, mass]
  linarith only [contact]

/-- Two global endpoint tests and finitely many scalar tests suffice
on a whole band. In particular no estimate for the source at an
intermediate excess is needed beyond the bound by truncated widths. -/
theorem band_cut {ι κ : Type*}
    (sites : Finset ι) (hne : sites.Nonempty) (jets : Finset κ)
    (S B R Z : ℕ → ℕ) (gap J : ℕ) (r : ℕ → ℕ) (p : ι → ℝ) (g : ι → ℕ)
    (width slope : κ → ℝ) (a b s V H c lo hi e C F : ℝ)
    (last : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlt : lo < hi) (hl : lo ≤ e) (hr : e ≤ hi)
    (cost : ∀ i < J, B (i + 1) ≤ S (i + 1) + gap * Z (i + 1))
    (localRank : ∑ i ∈ sites, r (g i) ≤ R J)
    (initial : (sites.card : ℝ) * C + R 0 + (↑(gap * total Z J) : ℝ) + F ≤ S 0)
    (terminal : (S J : ℝ) ≤ ∑ j ∈ jets, max (width j - slope j * e) 0)
    (left : (∑ j ∈ jets, max (width j - slope j * lo) 0) + a * lo ≤ F)
    (right : (∑ j ∈ jets, max (width j - slope j * hi) 0) + a * hi ≤ F)
    (prob : ∀ i ∈ sites, 0 ≤ p i ∧ p i ≤ 1)
    (mass : ∑ i ∈ sites, p i = sites.card * s)
    (contact : ∑ i ∈ sites, p i * g i ≤ sites.card * s * H + e)
    (variance : ∑ i ∈ sites, ((p i - s) ^ 2 - V) ≤ 0)
    (zero : ∀ t, last ≤ t → r t = 0)
    (test : ∀ t ≤ last, ∃ x : ℝ,
      ((x = 0 ∧ 0 ≤ a * (t - c) + 2 * b * (x - s)) ∨
       a * (t - c) + 2 * b * (x - s) = 0 ∨
       (x = 1 ∧ a * (t - c) + 2 * b * (x - s) ≤ 0)) ∧
       0 < (r t : ℝ) + (C + a * s * (c - H)) + a * (x * (t - c)) +
         b * ((x - s) ^ 2 - V)) :
    ∃ i < J, R i + B (i + 1) < S i + R (i + 1) := by
  have env := StoppedQuotient.envelope jets width slope lo hi e 0 a F hlt hl hr
    (by simpa only [add_zero] using left) (by simpa only [add_zero] using right)
  have hterm : (S J : ℝ) + a * e ≤ F := by
    rw [add_zero] at env
    exact (add_le_add_left terminal _).trans env
  refine StoppedQuotient.exists_cut sites hne S B R Z gap J (fun i => r (g i)) p
    (fun i => (g i : ℝ)) a b s V c (e - sites.card * s * (c - H))
    (C + a * s * (c - H)) (F - a * (sites.card * s * (c - H))) ha hb cost localRank
    ?_ ?_ (shift sites p g s H c e mass contact) variance ?_
  · linarith only [initial]
  · linarith only [hterm]
  · intro i hi'
    exact StoppedQuotient.finite_tests r last a b s c _ V ha hb zero test (g i) (p i)
      (prob i hi').1 (prob i hi').2

#print axioms shift
#print axioms band_cut

end ProximityGap.BandedQuotient
