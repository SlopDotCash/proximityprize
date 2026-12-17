/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# A cubic obstruction for binary hyperplane hit sets

The symbols a,b,c denote messages at three binary directions.
The symbols u,v,w denote the messages at the pair sums in cyclic
order. An independent triple gives a multiplicative identity on a
cell of the binary partition. Three such identities would impose
the wrong sign on a dependent triple in odd characteristic.
-/

set_option autoImplicit false

namespace ProximityGap.ListBinaryHyperplanes
open Polynomial Finset

variable {K : Type*} [Field K]

/-- An edge has two differences vanishing on the same intersection.
The test cell is disjoint from this intersection. -/
def Edge (s : Finset K) (r : ℕ) (a b u : K[X]) : Prop :=
  ∃ Q : K[X], Q.natDegree = 2*r ∧ (∀ x ∈ s, Q.eval x ≠ 0) ∧
    Q ∣ a-u ∧ Q ∣ b-u

/-- The product identity with all denominators cleared. -/
def Cycle {R : Type*} [CommRing R] (a b c u v w : R) : Prop :=
  (a-u)*(b-v)*(c-w) = (b-u)*(c-v)*(a-w)

/-- Dividing out a known factor sharpens the interpolation test. -/
theorem interpolate (P Q : K[X]) (s : Finset K) (div : Q ∣ P)
    (outside : ∀ x ∈ s, Q.eval x ≠ 0)
    (vanish : ∀ x ∈ s, P.eval x = 0)
    (bound : P.natDegree < Q.natDegree + s.card) :
    P = 0 := by
  obtain ⟨R,rfl⟩ := div
  by_contra h
  obtain ⟨hq,hr⟩ := mul_ne_zero_iff.mp h
  rw [natDegree_mul hq hr] at bound
  apply hr
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s _ (by omega)
  intro x hx
  have hx' := vanish x hx
  rw [eval_mul] at hx'
  exact (mul_eq_zero.mp hx').resolve_left (outside x hx)

/-- Degree of the product of three differences. -/
theorem three (a b c u v w : K[X]) (D : ℕ)
    (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D) (hc : c.natDegree ≤ D)
    (hu : u.natDegree ≤ D) (hv : v.natDegree ≤ D) (hw : w.natDegree ≤ D) :
    ((a-u)*(b-v)*(c-w)).natDegree ≤ 3*D := by
  have h₁ := (natDegree_sub_le a u).trans (max_le ha hu)
  have h₂ := (natDegree_sub_le b v).trans (max_le hb hv)
  have h₃ := (natDegree_sub_le c w).trans (max_le hc hw)
  have h₄ := natDegree_mul_le (p := a-u) (q := b-v)
  have h₅ := natDegree_mul_le (p := (a-u)*(b-v)) (q := c-w)
  omega

/-- The strict inequality permits interpolation beyond the
degree where each individual pair ratio must be constant. -/
theorem independent (a b c u v w : K[X]) (s : Finset K) (r D : ℕ)
    (size : s.card = r) (small : 3 * D < 7 * r)
    (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D) (hc : c.natDegree ≤ D)
    (hu : u.natDegree ≤ D) (hv : v.natDegree ≤ D) (hw : w.natDegree ≤ D)
    (ab : Edge s r a b u) (bc : Edge s r b c v) (ca : Edge s r c a w)
    (hit : ∀ x ∈ s, u.eval x = v.eval x ∧ v.eval x = w.eval x) :
    Cycle a b c u v w := by
  obtain ⟨A,da,xa,au,bu⟩ := ab
  obtain ⟨B,db,xb,bv,cv⟩ := bc
  obtain ⟨C,dc,xc,cw,aw⟩ := ca
  have pos : 0 < r := by omega
  have nz : ∀ P : K[X], P.natDegree = 2*r → P ≠ 0 := by
    intro P hp z
    rw [z, natDegree_zero] at hp
    omega
  unfold Cycle
  apply sub_eq_zero.mp
  apply interpolate _ (A*B*C) s
  · exact dvd_sub (mul_dvd_mul (mul_dvd_mul au bv) cw)
      (mul_dvd_mul (mul_dvd_mul bu cv) aw)
  · intro x hx
    simp only [eval_mul]
    exact mul_ne_zero (mul_ne_zero (xa x hx) (xb x hx)) (xc x hx)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := hit x hx
    simp only [eval_mul, eval_sub, h₁,h₂]
    ring
  · rw [natDegree_mul (mul_ne_zero (nz _ da) (nz _ db)) (nz _ dc),
        natDegree_mul (nz _ da) (nz _ db), da, db, dc, size]
    refine (natDegree_sub_le ..).trans_lt (max_lt ?_ ?_)
    · exact (three a b c u v w D ha hb hc hu hv hw).trans_lt (by omega)
    · exact (three b c a u v w D hb hc ha hu hv hw).trans_lt (by omega)

section Signs
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Triangulating through a fourth independent direction contradicts
the sign on the three directions a,b,a+b. No value at a site is
ever used as a denominator. -/
theorem sign (a b c d x y z : R)
    (odd : (2 : R) ≠ 0)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (ax : a ≠ x) (by' : b ≠ y) (cz : c ≠ z)
    (dx : d ≠ x) (dy : d ≠ y) (dz : d ≠ z)
    (abd : Cycle a b d c y x)
    (bcd : Cycle b c d a z y)
    (cad : Cycle c a d b x z) : False := by
  unfold Cycle at abd bcd cad
  have e := congrArg₂ (· * ·) (congrArg₂ (· * ·) abd bcd) cad
  have t : 2 * (a-b)*(b-c)*(c-a)*(a-x)*(b-y)*(c-z)*(d-x)*(d-y)*(d-z) = 0 := by
    linear_combination -e
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero odd
      (sub_ne_zero.mpr ab)) (sub_ne_zero.mpr bc)) (sub_ne_zero.mpr ca))
      (sub_ne_zero.mpr ax)) (sub_ne_zero.mpr by')) (sub_ne_zero.mpr cz))
      (sub_ne_zero.mpr dx)) (sub_ne_zero.mpr dy)) (sub_ne_zero.mpr dz)) t

end Signs

#print axioms interpolate
#print axioms three
#print axioms independent
#print axioms sign

end ProximityGap.ListBinaryHyperplanes
