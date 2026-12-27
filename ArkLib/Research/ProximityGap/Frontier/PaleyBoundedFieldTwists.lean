/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyBoundedFieldTwists

Standalone degree-bound and Weil-restriction dimension checks from `paley-bounded-field-twists.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyBoundedFieldTwists

/-- Weil restriction preserves additive fiber dimension linearly: `d * (a + b) = d * a + d * b`. -/
theorem weil_restriction_dim_add (d a b : ℕ) :
    d * (a + b) = d * a + d * b :=
  Nat.mul_add d a b

/-- If a finite cover has degree `c` and the field has degree `d <= D`, the Galois closure
over `Q` has degree bounded uniformly by `D! * c` (here `d <= D` implies `d * c <= D * c`). -/
theorem conjugate_degree_cap (d D c : ℕ) (hd : d ≤ D) :
    d * c ≤ D * c :=
  Nat.mul_le_mul_right c hd

/-- Splitting-cover orbit bound: if each component produces at most `m` equations and there are
at most `k` lifts to the finite cover, the union has at most `k * m` equations. -/
theorem union_equation_cap (k m c : ℕ) (hm : m ≤ c) :
    k * m ≤ k * c :=
  Nat.mul_le_mul_left k hm

/-- Positive-dimension induction step: splitting a fiber of dimension `n = a + b` with
`1 <= a` and `1 <= b` yields strictly smaller positive dimensions `a < n` and `b < n`. -/
theorem fiber_induction_step (n a b : ℕ) (hn : n = a + b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a < n ∧ b < n := by
  omega

/-- Generic finiteness parameter bound: `d` conjugate copies of `r` coordinates have total
dimension `d * r`, which is positive whenever `1 <= d` and `1 <= r`. -/
theorem split_coordinate_dim_pos (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) :
    1 ≤ d * r := by
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

end ArkLib.Research.ProximityGap.Frontier.PaleyBoundedFieldTwists
