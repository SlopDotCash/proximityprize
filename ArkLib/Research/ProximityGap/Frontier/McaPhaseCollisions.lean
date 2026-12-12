/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Retaining phase information in a projection

Two different projections may choose their representatives independently.
Only collisions within one phase incur a cost. See
docs/research/proximity-gap/mca-phase-collisions.md for the external counts.
-/

set_option autoImplicit false
namespace ProximityGap.McaPhaseCollisions

open Finset

variable {X Y I : Type*} [DecidableEq Y]

/-- Ordered pairs in the same fiber, including the diagonal. -/
def pairs (A : Finset X) (f : X → Y) : ℕ :=
  ∑ y ∈ A.image f, (A.filter fun x => f x = y).card ^ 2

/-- On a fiber of size r, the excess r - 1 is bounded by r choose 2. -/
theorem image_cost (A : Finset X) (f : X → Y) :
    3 * A.card ≤ 2 * (A.image f).card + pairs A f := by
  have total : ∑ y ∈ A.image f, (A.filter fun x => f x = y).card = A.card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    exact fun x hx => mem_image_of_mem _ hx
  have term (r : ℕ) : 3*r ≤ 2 + r^2 := by
    rcases r with _ | (_ | r)
    · decide
    · decide
    · nlinarith
  have h := sum_le_sum (s := A.image f) (fun y _ =>
    term (A.filter fun x => f x = y).card)
  rw [← mul_sum, total, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm _ 2] at h
  exact h

/-- Pigeonhole with two separate projections. The parameter q bounds each
total number of ordered collisions remaining within phases. -/
theorem joint_phase (P : Finset I) (A : I → Finset X) (f g : X → Y)
    {v q s : ℕ} (hv : v ≤ ∑ i ∈ P, (A i).card)
    (hf : ∑ i ∈ P, pairs (A i) f ≤ q)
    (hg : ∑ i ∈ P, pairs (A i) g ≤ q)
    (hb : P.card * s + q < 3 * v) :
    ∃ i ∈ P, s < ((A i).image f).card + ((A i).image g).card := by
  by_contra! h
  have aux (i : I) (hi : i ∈ P) :
      6 * (A i).card ≤ 2*s + pairs (A i) f + pairs (A i) g := by
    have := h i hi
    have h₁ := image_cost (A i) f
    have h₂ := image_cost (A i) g
    omega
  have bound := sum_le_sum aux
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id,
    ← mul_assoc, mul_comm P.card 2, mul_assoc] at bound
  omega

/-- The joint count suffices for 1831 groups of size 2290 on each pole.
The two inputs counting masks and collisions are external hypotheses. -/
theorem bls_phase (P : Finset I) (A : I → Finset X) (f g : X → Y)
    (hp : P.card ≤ 512)
    (hv : 21600716276571514192830512895918748608 ≤ ∑ i ∈ P, (A i).card)
    (hf : ∑ i ∈ P, pairs (A i) f ≤ 21697359080157802575958322038765069872)
    (hg : ∑ i ∈ P, pairs (A i) g ≤ 21697359080157802575958322038765069872) :
    ∃ i ∈ P, 154095187621958656428822154526901524485 <
      1831 * (((A i).image f).card + ((A i).image g).card) := by
  obtain ⟨i,hi,h⟩ := joint_phase P A f g (s := 84189042479603007817447688767560890)
    hv hf hg (by omega)
  exact ⟨i,hi,by omega⟩

/-- Room for the translates after keeping one representative per amplitude,
stopping as soon as the combined image reaches the guaranteed bound. -/
theorem bls_room :
    1831 * 2290 ≤ 2^22 ∧
    2^30 - (132 * 2^22 - 1 + 2290) = 520091407 ∧
    2 * 1831 * 84189042479603007817447688767560892 ^ 2 <
      52435875175126190479447740508185965837690552500527637822603658699938581184513 := by
  decide

/-- Ordered triples with three distinct entries, all with one image. -/
def triples (A : Finset X) (f : X → Y) : ℕ :=
  ∑ y ∈ A.image f, let r := (A.filter fun x => f x = y).card
                  r * (r-1) * (r-2)

/-- The third inclusion-exclusion term converts pair counts into an upper bound. -/
theorem image_upper (A : Finset X) (f : X → Y) :
    6 * (A.image f).card + 3 * pairs A f ≤ 9 * A.card + triples A f := by
  have total : ∑ y ∈ A.image f, (A.filter fun x => f x = y).card = A.card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    exact fun x hx => mem_image_of_mem _ hx
  have term (r : ℕ) (hr : 0 < r) : 6 + 3*r^2 ≤ 9*r + r*(r-1)*(r-2) := by
    rcases r with _ | (_ | (_ | r))
    · omega
    · decide
    · decide
    · rw [show r.succ.succ.succ - 1 = r + 2 by omega,
          show r.succ.succ.succ - 2 = r + 1 by omega]
      nlinarith [Nat.zero_le (r^3)]
  have h := sum_le_sum (s := A.image f) (fun y hy =>
    term (A.filter fun x => f x = y).card (by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, total,
    sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm _ 6] at h
  exact h

/-- External character bounds control the three moments of each projection. -/
def MomentBounds (A : Finset X) (f : X → Y) : Prop :=
  512 * A.card ≤ 21600716276571514192830512895918748608 + 7954549582509324023879 ∧
  21697359080157802575958322038765069872 ≤
    512 * pairs A f + 46482657574660593091028567058 ∧
  512 * triples A f ≤ 11097292621804437833688259166273640 +
    923095386765316496189833456558065

/-- No restriction on the number of masks is needed given the moment estimates. -/
theorem bls_upper (A : Finset X) (f g : X → Y)
    (hf : MomentBounds A f) (hg : MomentBounds A g) :
    (A.image f).card + (A.image g).card ≤ 84196868343832574268787467380597835 := by
  have h₁ := image_upper A f
  have h₂ := image_upper A g
  unfold MomentBounds at hf hg
  omega

/-- Arithmetic for the mixed projection and last-site charges at g = 2291. -/
theorem bls_rigid {M b l u v : ℕ} (hb : b ≤ 1830)
    (hm : M ≤ b * 84196868343832574268787467380597835 + l +
      (2 * 4194304 + 1)^2 * 2^37 + 2 * 4194304 * 2^84 +
      (2 * 4194304 / 2290) * 2^96 + 1)
    (hu : u + b * 2291 ≤ 4194304) (hv : v ≤ 4194304)
    (hl : l * 2290 ≤ u ^ 2 + v ^ 2 + 2 * (u * v) * 2003302677179528193446423423) :
    M ≤ 154095187621958656428822154526901524485 := by
  have hu' : u ≤ 4194304 := by omega
  have h := hl.trans (Nat.add_le_add
    (Nat.add_le_add (Nat.pow_le_pow_left hu' 2) (Nat.pow_le_pow_left hv 2))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left u hv))))
  omega

/-- Repeating the phase argument with the padding at a primitive eighth root. -/
theorem shifted_phase (P : Finset I) (A : I → Finset X) (f g : X → Y)
    (hp : P.card ≤ 512)
    (hv : 23131440265375767057820509590683571008 ≤ ∑ i ∈ P, (A i).card)
    (hf : ∑ i ∈ P, pairs (A i) f ≤ 23232242296915428592444321248512446312)
    (hg : ∑ i ∈ P, pairs (A i) g ≤ 23232242296915428592444321248512446312) :
    ∃ i ∈ P, 154095187621958656428822154526901524485 <
      1710 * (((A i).image f).card + ((A i).image g).card) := by
  obtain ⟨i,hi,h⟩ := joint_phase P A f g (s := 90160309568773188634799233444410677)
    hv hf hg (by omega)
  exact ⟨i,hi,by omega⟩

/-- Numerical feasibility for the eighth-root construction. -/
theorem shifted_room :
    1710 * 2452 ≤ 2^22 ∧
    2^30 - (132 * 2^22 - 1 + 2452) = 520091245 ∧
    2 * 1710 * 90160309568773188634799233444410678 ^ 2 <
      52435875175126190479447740508185965837690552500527637822603658699938581184513 := by
  decide

#print axioms shifted_phase
#print axioms shifted_room
#print axioms image_upper
#print axioms bls_upper
#print axioms bls_rigid
#print axioms image_cost
#print axioms joint_phase
#print axioms bls_phase
#print axioms bls_room
end ProximityGap.McaPhaseCollisions
