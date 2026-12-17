/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting witnesses in a class with a fixed rotation ratio

The first inequalities record how the pole observations pay for missing
ordinary roots. The charging lemma splits each group between the first
few hits and the remaining hits. The inputs from interpolation, the
tree counts and the classification into groups are external.
-/

set_option autoImplicit false
namespace ProximityGap.McaPrimitive
open Finset

/-- The constant jets suffice at small deficit. At large deficit the
paired hits let us use the first derivatives at the poles too. -/
theorem interpolation {m g s r e c D a K M : ℕ} (hrs : r ≤ s)
    (hc : 2*c ≤ m+2*g)
    (hd : D+s*m ≤ e+c) (ha : a+2*(e+g) ≤ 4*m)
    (hk : K+s*m = 4*m+1) (hm : M+r*m = 2*m) :
    2*D < K ∨ 2*(D+a) < K+M := by
  have := Nat.mul_le_mul_right m hrs
  omega

/-- A large class cannot be close to any other class. The second
lower bound counts the common paired hits on the surviving poles. -/
theorem separation {m g s r u d a : ℕ} (hrs : r ≤ s)
    (fix : (4+s)*m+1+a ≤ u+d) (overlap : 2*u+4*g ≤ (6+r)*m+a) :
    m+2*g < d := by
  rw [add_mul] at fix overlap
  have := Nat.mul_le_mul_right m hrs
  omega

/-- A witness with at most two groups can spend all but two initial
allocations on the more expensive observations. -/
theorem excess {a b g h : ℕ} (size : g+h ≤ a+b) :
    h-g ≤ (a-g)+(b-g) := by omega

variable {I T : Type*}

private theorem charge [DecidableEq T] (G : Finset I) (S : Finset T)
    (cover : I → Finset T) (w : I → ℕ) {g b : ℕ}
    (pay : ∀ t ∈ S, g ≤ ∑ i ∈ G, if t ∈ cover i then w i else 0)
    (cap : ∀ i ∈ G, (cover i).card ≤ b) :
    S.card*g ≤ b*(∑ i ∈ G, w i) := by
  calc
    _ = ∑ _t ∈ S, g := by simp
    _ ≤ ∑ t ∈ S, ∑ i ∈ G, if t ∈ cover i then w i else 0 :=
      sum_le_sum pay
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter]
      have h : S.filter (fun t => t ∈ cover i) ⊆ cover i :=
        fun _ he => (mem_filter.mp he).2
      simpa using Nat.mul_le_mul_right (w i) ((card_le_card h).trans (cap i hi))

/-- At each group of size s reserve min(s,g) credits for small losses.
Spend the remainder on the labels requiring at least h additional hits. -/
theorem split [DecidableEq T] (G : Finset I) (S R : Finset T)
    (low high : I → Finset T) (s : I → ℕ) {g h A B C : ℕ}
    (pos : 0 < h-g) (room : B*g ≤ C*(h-g)) (tiny : A ≤ C)
    (hl : ∀ i ∈ G, (low i).card ≤ A) (hh : ∀ i ∈ G, (high i).card ≤ B)
    (pl : ∀ t ∈ S, g ≤ ∑ i ∈ G, if t ∈ low i then min (s i) g else 0)
    (ph : ∀ t ∈ R, h-g ≤ ∑ i ∈ G, if t ∈ high i then s i-g else 0) :
    (S.card + R.card)*g ≤ C*(∑ i ∈ G, s i) := by
  have a := (charge G S low (fun i => min (s i) g) pl hl).trans
    (Nat.mul_le_mul_right _ tiny)
  have b := charge G R high (fun i => s i-g) ph hh
  have b' : R.card*g ≤ C*(∑ i ∈ G, (s i-g)) := by
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc
      _ = R.card*(h-g)*g := by ac_rfl
      _ ≤ B*(∑ i ∈ G, (s i-g))*g := Nat.mul_le_mul_right g b
      _ = B*g*(∑ i ∈ G, (s i-g)) := by ac_rfl
      _ ≤ C*(h-g)*(∑ i ∈ G, (s i-g)) := Nat.mul_le_mul_right _ room
      _ = _ := by ac_rfl
  rw [add_mul]
  refine (Nat.add_le_add a b').trans ?_
  rw [← mul_add, ← sum_add_distrib]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun i _ => by omega)

private def full : ℕ := 418 * 10^33
private def twoMarks : ℕ := 209 * 10^33
private def eightMarks : ℕ := 27 * 10^33
private def regular : ℕ := 33 * 10^33
private def budget : ℕ := 154095187621958656428822154526901524485

/-- Coarse rounded bounds suffice after the two different charges. -/
theorem room : full*2452 ≤ regular*(34000-2452) ∧ eightMarks ≤ regular := by
  decide

/-- If any irregular label remains, its two groups occupy at least
half of all pole sites. Other regular labels must use the remaining sites. -/
theorem mixed {a b : ℕ} (reg : a*2452 ≤ regular*4194304)
    (irr : 3*b ≤ 5*256*twoMarks) :
    a+b+2*full+4194304^2+8 < budget := by
  unfold regular at reg
  unfold twoMarks at irr
  unfold full budget
  omega

theorem onlyRegular {a : ℕ} (reg : a*2452 ≤ regular*8388608) :
    a+4194304^2+8 < budget := by
  unfold regular at reg
  unfold budget
  omega

#print axioms interpolation
#print axioms separation
#print axioms split
#print axioms room
#print axioms mixed
#print axioms onlyRegular
end ProximityGap.McaPrimitive
