/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic

/-!
# Numerical contraction bound at combined dimension 132

This is the arithmetic of Sections 1, 4 and 5 of secant-rank.md. The
label inequality, the two small-degree alternatives, and the contraction
inequalities on diagonal tensor dimensions are inputs. The kernel checks
the recurrence bound and the numerical comparisons across the splits.
-/

set_option autoImplicit false

namespace ProximityGap.SecantBudget

def bls : Nat :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

def budget : Nat := 154095187621958656428822154526901524485
def ceiling : Nat := 152338837105796110652869396330325928600
def D : Nat := 2^29 - 1
def n : Nat := 2^30
def threshold : Nat := 546127307

/-- Factorial evaluation avoids branching on both Pascal predecessors. -/
private def binom (n k : Nat) : Nat :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

private theorem binom_eq (n k : Nat) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Here a = i - 3 and b = j - 3. The seven terms sum the paths
to the two special cells and the two pencil boundaries. -/
private def terms (m a b : Nat) : Nat :=
  7 * binom m a + 4 * binom m b +
  6 * binom m (a+1) + 3 * binom m (a+2) + binom m (a+3) +
  2 * binom (m+1) (b+1) + binom m (b+2)

def cap (a b : Nat) : Nat :=
  if a + b = 0 then 4 else terms (a+b-1) a b

theorem pascal (a b : Nat) :
    cap (a+1) (b+1) = cap a (b+1) + cap (a+1) b := by
  unfold cap
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show a+1+(b+1)-1 = a+b+1 by omega,
    show a+(b+1)-1 = a+b by omega, show a+1+b-1 = a+b by omega]
  simp only [terms, binom_eq, Nat.choose_succ_succ']
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private def boundary (a : Nat) : Bool :=
  decide (cap (a+1) 0 = cap a 0 + (2 + (a+4-5)) ∧
    cap 0 (a+2) = cap 0 (a+1) + (a+5 + binom (a+2) 2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaries : (List.range 74).all boundary = true := by decide +kernel

/-- The diagonal tensor dimension T(i,j) has been shifted by three in
each variable. Only the two special cells, the contractions next to a
pencil, and the interior Pascal inequalities are required. -/
structure Contractions (T : Nat → Nat → Nat) (x y : Nat) : Prop where
  corner : T 0 0 ≤ 4
  adjacent : T 0 1 ≤ 7
  bottom : ∀ a, a < x → T (a+1) 0 ≤ T a 0 + (2 + (a+4-5))
  left : ∀ b, b+1 < y →
    T 0 (b+2) ≤ T 0 (b+1) + (b+5 + (b+2).choose 2)
  step : ∀ a b, a < x → b < y → T (a+1) (b+1) ≤ T a (b+1) + T (a+1) b

theorem contraction_bound {T : Nat → Nat → Nat} {x y : Nat}
    (h : Contractions T x y) (hx : x ≤ 74) (hy : y ≤ 74) :
    T x y ≤ cap x y := by
  have edge (a : Nat) (ha : a < 74) :=
    of_decide_eq_true (show decide _ = true from
      List.all_eq_true.mp boundaries a (List.mem_range.mpr ha))
  suffices ∀ a, a ≤ x → ∀ b, b ≤ y → T a b ≤ cap a b from this x le_rfl y le_rfl
  intro a
  induction a with
  | zero =>
    intro _ b
    induction b with
    | zero => exact fun _ => h.corner
    | succ b ih =>
      intro hb
      cases b with
      | zero => exact h.adjacent
      | succ b =>
        rw [(edge b (by omega)).2, binom_eq]
        exact (h.left b (by omega)).trans (Nat.add_le_add_right (ih (by omega)) _)
  | succ a ih =>
    intro ha b
    induction b with
    | zero =>
      intro _
      rw [(edge a (by omega)).1]
      exact (h.bottom a (by omega)).trans (Nat.add_le_add_right (ih (by omega) 0 (by omega)) _)
    | succ b jb =>
      intro hb
      rw [pascal]
      exact (h.step a b (by omega) (by omega)).trans
        (Nat.add_le_add (ih (by omega) _ hb) (jb (by omega)))


private def viable (total r : Nat) : Bool :=
  let s := total-r
  decide (binom total r ≤ ceiling ∨
    (59 ≤ r ∧ r ≤ 73 ∧ 59 ≤ s ∧ s ≤ 73 ∧
      binom (total+4) s / (s+1) ≤ ceiling ∧
      binom (total+4) r / (r+1) ≤ ceiling ∧ cap (r-3) (s-2) ≤ ceiling))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem splits :
    (List.range 132).all (viable 131) = true ∧
    (List.range 133).all (viable 132) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem arithmetic :
    budget = bls / 2^128 ∧ ceiling + 1756350516162545775952758196575595885 = budget ∧
    threshold = D + D / 58 + 1 ∧ threshold ≤ 549453955 ∧
    cap 63 64 = ceiling := by decide +kernel

private theorem split_bound (r s : Nat) (h : r+s ≤ 132)
    (hb : ceiling < (r+s).choose r) :
    59 ≤ r ∧ r ≤ 73 ∧ 59 ≤ s ∧ s ≤ 73 ∧
    (r+s+4).choose s / (s+1) ≤ ceiling ∧
    (r+s+4).choose r / (r+1) ≤ ceiling ∧ cap (r-3) (s-2) ≤ ceiling := by
  have hv : viable (r+s) r = true := by
    by_cases hsmall : r+s ≤ 130
    · have h130 : (130).choose 65 ≤ ceiling := by
        rw [← binom_eq]
        decide +kernel
      exact False.elim (Nat.not_le_of_lt hb
        ((Nat.choose_le_choose r hsmall).trans ((Nat.choose_le_middle r 130).trans h130)))
    rcases (show r+s = 131 ∨ r+s = 132 by omega) with h131 | h132
    · rw [h131]
      exact List.all_eq_true.mp splits.1 r (List.mem_range.mpr (by omega))
    · rw [h132]
      exact List.all_eq_true.mp splits.2 r (List.mem_range.mpr (by omega))
  unfold viable at hv
  simp only [Nat.add_sub_cancel_left, binom_eq, decide_eq_true_eq] at hv
  exact hv.resolve_left (Nat.not_le_of_lt hb)

/-- Supplied consequences of the message and locator geometry.
Here u and v are the two series degrees, not their dimensions. -/
structure Inputs (M A r s u v : Nat) : Prop where
  labels : M ≤ (r+s).choose r
  planes : 59 ≤ r → 59 ≤ s → D / (r-1) < A-D → (n-A) / s < A-D →
    M*(s+1) ≤ (s+u+3).choose s ∧ M*(r+1) ≤ (r+v+1).choose r
  tensors : 59 ≤ r → 59 ≤ s → r+2 ≤ u → s+4 ≤ v →
    ∃ T, Contractions T (r-3) (s-2) ∧ M ≤ T (r-3) (s-2)

/-- The supplied geometric inequalities suffice at every split through sum 132. -/
theorem population {M A r s u v : Nat} (h : Inputs M A r s u v)
    (hA : threshold ≤ A) (hsum : r+s ≤ 132) : M ≤ ceiling := by
  by_cases small : (r+s).choose r ≤ ceiling
  · exact h.labels.trans small
  obtain ⟨hr, hr', hs, hs', hu, hv, ht⟩ := split_bound r s hsum (Nat.lt_of_not_ge small)
  have h1 : D / (r-1) < A-D := by
    have hle := Nat.div_le_div_left (a := D) (show 58 ≤ r-1 by omega) (by decide)
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (by decide : D / 58 < threshold - D)
      (Nat.sub_le_sub_right hA D))
  have h2 : (n-A) / s < A-D := by
    have hle : (n-A) / s ≤ (n-threshold) / 59 :=
      (Nat.div_le_div_right (Nat.sub_le_sub_left hA n)).trans
        (Nat.div_le_div_left hs (by decide))
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (by decide : (n-threshold) / 59 < threshold-D)
      (Nat.sub_le_sub_right hA D))
  obtain ⟨pu,pv⟩ := h.planes hr hs h1 h2
  by_cases low : u ≤ r+1
  · exact Nat.le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < s+1)).mpr
      (pu.trans (Nat.choose_le_choose s (by omega : s+u+3 ≤ r+s+4)))) hu
  by_cases low' : v ≤ s+3
  · exact Nat.le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < r+1)).mpr
      (pv.trans (Nat.choose_le_choose r (by omega : r+v+1 ≤ r+s+4)))) hv
  obtain ⟨T, hT, hM⟩ := h.tensors hr hs (by omega) (by omega)
  exact hM.trans ((contraction_bound hT (by omega) (by omega)).trans ht)

theorem dimension {M A r s u v : Nat} (h : Inputs M A r s u v)
    (hA : threshold ≤ A) (hover : bls / 2^128 < M) : 133 ≤ r+s := by
  rw [← arithmetic.1, ← arithmetic.2.1] at hover
  show 132 < r+s
  exact Nat.lt_of_not_ge fun small =>
    Nat.not_le_of_lt hover ((population h hA small).trans (Nat.le_add_right _ _))

#print axioms arithmetic
#print axioms contraction_bound
#print axioms population
#print axioms dimension

end ProximityGap.SecantBudget
