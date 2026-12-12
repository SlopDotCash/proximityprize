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

/-- Absolute Fourier bounds, including both sides of the first two moments. -/
def MomentBounds (A : Finset X) (f : X → Y) (v q t e₁ e₂ e₃ : ℕ) : Prop :=
  512 * A.card ≤ v + e₁ ∧ v ≤ 512 * A.card + e₁ ∧
  512 * pairs A f ≤ q + e₂ ∧ q ≤ 512 * pairs A f + e₂ ∧
  512 * triples A f ≤ t + e₃

/-- With fourth-root padding the moment estimates bound each phase separately. -/
theorem bls_bounds (A : Finset X) (f : X → Y)
    (hf : MomentBounds A f
      21600716276571514192830512895918748608 21697359080157802575958322038765069872
      8725257846732378939366201514910984 9034390606027376220946
      12322741069222077212052400153 106763447319193290600420838741458) :
    42094521227767550615370431010556751 ≤ (A.image f).card ∧
    (A.image f).card ≤ 42097396258767114614912533350218219 := by
  have h₁ := image_upper A f
  have h₂ := image_cost A f
  unfold MomentBounds at hf
  omega

/-- With eighth-root padding the moment estimates again apply to every phase. -/
theorem shifted_bounds (A : Finset X) (f : X → Y)
    (hf : MomentBounds A f
      23131440265375767057820509590683571008 23232242296915428592444321248512446312
      9203665927571223636650918358286144 2022158895309363707473
      19444187609300430362663823024 235760291517398379953267011531254) :
    45080154765398123930898526594514963 ≤ (A.image f).card ∧
    (A.image f).card ≤ 45083227533264090948046736858154119 := by
  have h₁ := image_upper A f
  have h₂ := image_cost A f
  unfold MomentBounds at hf
  omega

private theorem residual {r g d m : ℕ} (h : 2 * r + g * d ≤ 2 * m) :
    (2*r + g*d)^2 ≤ 4*r^2 + 4*m*g*d := by
  have h' : 4*r + g*d ≤ 4*m := by omega
  nlinarith [Nat.mul_le_mul_right (g*d) h']

/-- Arithmetic at 2291 extra sites. The variable d counts lost full groups. -/
theorem bls_rigid {M b d l : ℕ} (hb : b + d = 3660)
    (hm : M ≤ 1 + b * 42097396258767114614912533350218219 + d * 2 ^ 111 + l)
    (hl : l * 2289 ≤ (2 * 1774 + 2291 * d) ^ 2 * 2003302677179528193446423423) :
    M ≤ 154076481324205640517125732994252050455 := by
  have hx := residual (m := 4194304) (r := 1774) (g := 2291) (d := d) (by
    clear hm hl
    omega)
  have h := hl.trans (Nat.mul_le_mul_right 2003302677179528193446423423 hx)
  clear hl hx
  omega

/-- Arithmetic at 2453 extra sites for the shifted calculation. -/
theorem shifted_rigid {M b d l : ℕ} (hb : b + d = 3418)
    (hm : M ≤ 1 + b * 45083227533264090948046736858154119 + d * 2 ^ 111 + l)
    (hl : l * 2451 ≤ (2 * 2127 + 2453 * d) ^ 2 * 2003302677179528193446423423) :
    M ≤ 154094486499720306443519146480924600486 := by
  have hx := residual (m := 4194304) (r := 2127) (g := 2453) (d := d) (by
    clear hm hl
    omega)
  have h := hl.trans (Nat.mul_le_mul_right 2003302677179528193446423423 hx)
  clear hl hx
  omega

/-- Room and label counts for the per-phase conclusions with either padding. -/
theorem every_phase_room :
    154095187621958656428822154526901524485 <
      3662 * 42094521227767550615370431010556751 ∧
    154095187621958656428822154526901524485 <
      3420 * 45080154765398123930898526594514963 ∧
    3662 * (2 * 45083227533264090948046736858154119)^2 <
      52435875175126190479447740508185965837690552500527637822603658699938581184513 := by
  decide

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
#print axioms every_phase_room
#print axioms bls_bounds
#print axioms shifted_bounds
#print axioms shifted_rigid
#print axioms bls_rigid
#print axioms image_cost
#print axioms joint_phase
#print axioms bls_phase
#print axioms bls_room
end ProximityGap.McaPhaseCollisions
