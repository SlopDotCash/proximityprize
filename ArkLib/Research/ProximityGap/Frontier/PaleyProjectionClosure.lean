/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two passes through the labels in a projection moment

We isolate the combinatorial part of the contraction argument. In the
application V consists of representatives of a fixed cohomology class.
Each test asks for vanishing on one proper closed set. The second
family is only guaranteed to be killed once all first tests hold.
-/

namespace ProximityGap.PaleyProjectionClosure

section Passes

variable {V ι α β : Type*}

/-- A property preserved by every operation holds after any list of operations. -/
theorem stable (f : V → ι → V) (P : V → Prop)
    (pres : ∀ x i, P x → P (f x i)) (s : List ι) (x : V) (h : P x) :
    P (s.foldl f x) := by
  induction s generalizing x with
  | nil => exact h
  | cons i s ih => exact ih _ (pres x i h)

/-- A pass containing a reset establishes a stable test on the invariant domain. -/
theorem establish (f : V → ι → V) (P Q : V → Prop)
    (pres : ∀ x i, P x → P (f x i))
    (keep : ∀ x i, P x → Q x → Q (f x i))
    (s : List ι) (reset : ∃ i ∈ s, ∀ x, P x → Q (f x i)) (x : V) (h : P x) :
    Q (s.foldl f x) := by
  obtain ⟨i, hi, kill⟩ := reset
  induction s generalizing x with
  | nil => simp at hi
  | cons j s ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (stable f (fun z => P z ∧ Q z)
        (fun z k hz => ⟨pres z k hz.1, keep z k hz.1 hz.2⟩)
        s _ ⟨pres x _ h, kill x h⟩).2
    · apply ih <;> first | exact hi | exact pres x j h

/-- After two passes all high-rank and rank-exactly-q tests hold together. -/
theorem two_passes (f : V → ι → V) (s : List ι) (A : α → V → Prop) (B : β → V → Prop)
    (keepA : ∀ a x i, A a x → A a (f x i))
    (killA : ∀ a, ∃ i ∈ s, ∀ x, A a (f x i))
    (keepB : ∀ b x i, (∀ a, A a x) → B b x → B b (f x i))
    (killB : ∀ b, ∃ i ∈ s, ∀ x, (∀ a, A a x) → B b (f x i)) (x : V) :
    let y := s.foldl f (s.foldl f x)
    (∀ a, A a y) ∧ (∀ b, B b y) := by
  have hp : ∀ z i, (∀ a, A a z) → ∀ a, A a (f z i) :=
    fun z i hz a => keepA a z i (hz a)
  have h : ∀ a, A a (s.foldl f x) := by
    intro a
    obtain ⟨i, hi, hk⟩ := killA a
    exact establish f (fun _ => True) (A a) (fun _ _ _ => trivial)
      (fun z j _ => keepA a z j) s ⟨i, hi, fun z _ => hk z⟩ x trivial
  exact ⟨stable f (fun z => ∀ a, A a z) hp s _ h,
    fun b => establish f _ (B b) hp (keepB b) s (killB b) _ h⟩

end Passes

/-- If a closure grows by at most two sites per step, this many steps are necessary. -/
theorem steps (r q a : ℕ) (h : 2*r ≤ q+2*a) : r-q/2 ≤ a := by
  omega

/-- Exponent comparison for degrees at least three. -/
theorem compare (D r q : ℕ) (hr : D-2 ≤ r) (hq : 3 ≤ q) :
    (D-2)*(q/2) ≤ (q-2)*r := by
  rw [Nat.mul_comm (D-2)]
  exact Nat.mul_le_mul (by omega) hr

/-- The strict margin absorbing the logarithm in the direction moment. -/
theorem direction_margin (D r : ℤ) (hd : 4 ≤ D) (hr : D < 2*r) :
    r*(D-2)^2 < D*(D-2)+(r-2)*(D*(D-2)-2) := by
  nlinarith [mul_nonneg (show 0 ≤ 2*r-D-1 by omega) (show 0 ≤ D-3 by omega)]

#print axioms stable
#print axioms establish
#print axioms two_passes
#print axioms steps
#print axioms compare
#print axioms direction_margin

end ProximityGap.PaleyProjectionClosure
