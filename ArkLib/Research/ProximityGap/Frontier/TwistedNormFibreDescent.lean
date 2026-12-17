/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# A two-message bound for a cyclic twisted-norm state

The state is the function `(u(x)-f(x)) * (u(z*x)-f(z*x))` on a rotation-stable
finite grid. Three equal states give a degree-`5*D` polynomial identity on
message differences of degree at most `D`. If the grid has more than `5*D`
points and the powers of `z²` through `D` are distinct, the state contains at
most two messages. No bound on the number of different states is asserted.
-/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace ProximityGap.TwistedNormFibreDescent
variable {F : Type*} [Field F]

/-- Rotation of a polynomial by a scalar. -/
def rot (z : F) (P : F[X]) : F[X] := P.comp (C z * X)

@[simp] theorem rot_eval (z x : F) (P : F[X]) :
    (rot z P).eval x = P.eval (z*x) := by simp [rot]

theorem rot_degree (z : F) (P : F[X]) : (rot z P).natDegree ≤ P.natDegree := by
  exact natDegree_comp_le.trans (by
    have h : (C z * X : F[X]).natDegree ≤ 1 :=
      (natDegree_mul_le).trans (by simp)
    simpa using Nat.mul_le_mul_left P.natDegree h)

theorem rot_ne_zero {z : F} (hz : z ≠ 0) {P : F[X]} (hp : P ≠ 0) : rot z P ≠ 0 := by
  intro h
  have hc := congrArg (fun Q : F[X] => Q.coeff P.natDegree) h
  simp only [rot, comp_C_mul_X_coeff, coeff_zero, coeff_natDegree] at hc
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hz) hc

/-- The local compatibility identity uses only the two norm equalities on
an edge and on its successor. -/
theorem local_collision (u v w a b c d e f : F)
    (ha : u * b + v * a = a * b) (hb : u * e + v * d = d * e)
    (hc : v * c + w * b = b * c) (hd : v * f + w * e = e * f) :
    b*e*(b-e)*(c*d-f*a) = 0 := by
  linear_combination -(e*hc-b*hd)*(b*d-e*a) - (e*ha-b*hb)*(c*e-f*b)

/-- A common state is expressed relative to any chosen message. -/
def edgeEquation (S : Finset F) (z : F) (u : F → F) (h : F[X]) : Prop :=
  ∀ x ∈ S, u x * h.eval (z*x) + u (z*x) * h.eval x = h.eval x * h.eval (z*x)

/-- The degree-five compatibility polynomial vanishes identically. -/
theorem collision_polynomial (S : Finset F) (z : F) (u : F → F)
    (h g : F[X]) (D : ℕ) (hS : ∀ x ∈ S, z * x ∈ S)
    (hh : h.natDegree ≤ D) (hg : g.natDegree ≤ D) (hsize : 5 * D < S.card)
    (he : edgeEquation S z u h) (ge : edgeEquation S z u g) :
    rot z h * rot z g * (rot z h-rot z g) *
      (rot z (rot z h)*g-rot z (rot z g)*h) = 0 := by
  let P := rot z h * rot z g * (rot z h-rot z g) *
      (rot z (rot z h)*g-rot z (rot z g)*h)
  have hhd : (rot z h).natDegree ≤ D := (rot_degree z h).trans hh
  have hgd : (rot z g).natDegree ≤ D := (rot_degree z g).trans hg
  have hh2 : (rot z (rot z h)).natDegree ≤ D := (rot_degree z _).trans hhd
  have hg2 : (rot z (rot z g)).natDegree ≤ D := (rot_degree z _).trans hgd
  have hd : P.natDegree ≤ 5*D := by
    dsimp [P]
    calc
      _ ≤ ((rot z h * rot z g).natDegree + (rot z h-rot z g).natDegree) +
          (rot z (rot z h)*g-rot z (rot z g)*h).natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
      _ ≤ (D+D+D)+(D+D) := by
        gcongr
        · exact natDegree_mul_le.trans (Nat.add_le_add hhd hgd)
        · exact (natDegree_sub_le ..).trans (max_le hhd hgd)
        · exact (natDegree_sub_le ..).trans (max_le
            (natDegree_mul_le.trans (Nat.add_le_add hh2 hg))
            (natDegree_mul_le.trans (Nat.add_le_add hg2 hh)))
      _ = _ := by omega
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    ((degree_le_natDegree).trans_lt (by exact_mod_cast hd.trans_lt hsize))
  intro x hx
  simpa only [eval_mul, eval_sub, rot_eval] using
    local_collision (u x) (u (z*x)) (u (z*(z*x)))
      (h.eval x) (h.eval (z*x)) (h.eval (z*(z*x)))
      (g.eval x) (g.eval (z*x)) (g.eval (z*(z*x)))
      (he x hx) (ge x hx) (he (z*x) (hS x hx)) (ge (z*x) (hS x hx))

private theorem degree_eq_of_cross {b : F} (hb : b ≠ 0) {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) {D : ℕ} (hdp : P.natDegree ≤ D)
    (hdq : Q.natDegree ≤ D)
    (hinj : Set.InjOn (fun j : ℕ => b^j) (Set.Iic D))
    (heq : rot b P * Q = rot b Q * P) : P.natDegree = Q.natDegree := by
  have hd : (C b * X : F[X]).natDegree ≠ 0 := by simp [hb]
  have hl := congrArg Polynomial.leadingCoeff heq
  simp only [rot, leadingCoeff_mul, leadingCoeff_comp hd, leadingCoeff_X,
    leadingCoeff_C, mul_one] at hl
  have hpq : P.leadingCoeff * Q.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)
  have powers : b^P.natDegree = b^Q.natDegree := by
    apply mul_left_cancel₀ hpq
    linear_combination hl
  exact hinj hdp hdq powers

/-- A low-degree rational function invariant under a rotation of sufficiently
large order is constant. This is proved with leading coefficients, without
an extension field or a rational-function assumption. -/
theorem proportional_of_cross {b : F} (hb : b ≠ 0) {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) {D : ℕ} (hdp : P.natDegree ≤ D)
    (hdq : Q.natDegree ≤ D)
    (hinj : Set.InjOn (fun j : ℕ => b^j) (Set.Iic D))
    (heq : rot b P * Q = rot b Q * P) : ∃ c : F, P = C c * Q := by
  have hd := degree_eq_of_cross hb hp hq hdp hdq hinj heq
  let c := P.leadingCoeff / Q.leadingCoeff
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp)
    (leadingCoeff_ne_zero.mpr hq)
  have hdeg : P.degree = (C c * Q).degree := by
    rw [degree_C_mul hc]
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq, hd]
  have hlc : P.leadingCoeff = (C c * Q).leadingCoeff := by
    simp [c, leadingCoeff_mul, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq)]
  have hless : (P-C c*Q).degree < Q.degree := by
    simpa [degree_C_mul hc] using degree_sub_lt_right hdeg (mul_ne_zero
      (C_ne_zero.mpr hc) hq) hlc
  have zero : P-C c*Q = 0 := by
    by_contra hn
    have hnat : (P-C c*Q).natDegree < Q.natDegree :=
      natDegree_lt_natDegree hn hless
    have cross : rot b (P-C c*Q)*Q = rot b Q*(P-C c*Q) := by
      simp only [rot, sub_comp, mul_comp, C_comp]
      change (P.comp (C b*X)-C c*Q.comp (C b*X))*Q = _
      dsimp [rot] at heq
      linear_combination heq
    have same := degree_eq_of_cross hb hn hq (hnat.le.trans hdq) hdq hinj cross
    omega
  exact ⟨c, sub_eq_zero.mp zero⟩

/-- At most one nonzero difference can satisfy the common-state equations. -/
theorem edge_differences_eq (S : Finset F) (z : F) (hz : z ≠ 0) (u : F → F)
    (h g : F[X]) (D : ℕ) (hS : ∀ x ∈ S, z * x ∈ S)
    (hh : h.natDegree ≤ D) (hg : g.natDegree ≤ D) (hsize : 5 * D < S.card)
    (hinj : Set.InjOn (fun j : ℕ => (z*z)^j) (Set.Iic D))
    (he : edgeEquation S z u h) (ge : edgeEquation S z u g) :
    h = 0 ∨ g = 0 ∨ h = g := by
  by_cases h0 : h = 0
  · exact Or.inl h0
  by_cases g0 : g = 0
  · exact Or.inr (Or.inl g0)
  by_cases heq : h = g
  · exact Or.inr (Or.inr heq)
  have hzP := collision_polynomial S z u h g D hS hh hg hsize he ge
  have hdiff : rot z h-rot z g ≠ 0 := by
    simpa only [rot, sub_comp] using rot_ne_zero hz (sub_ne_zero.mpr heq)
  have wedge : rot z (rot z h)*g-rot z (rot z g)*h = 0 :=
    (mul_eq_zero.mp hzP).resolve_left (mul_ne_zero
      (mul_ne_zero (rot_ne_zero hz h0) (rot_ne_zero hz g0)) hdiff)
  have twice (P : F[X]) : rot z (rot z P) = rot (z*z) P := by
    simp only [rot, comp_assoc, mul_comp, C_comp, X_comp, map_mul]
    congr 1
    ring
  rw [twice, twice] at wedge
  obtain ⟨c, hc⟩ := proportional_of_cross (mul_ne_zero hz hz) h0 g0 hh hg hinj
    (sub_eq_zero.mp wedge)
  have c0 : c ≠ 0 := by intro h; simp [h] at hc; exact h0 hc
  have c1 : c ≠ 1 := by intro h; simp [h] at hc; exact heq hc
  have vanish : ∀ x ∈ S, (g * rot z g).eval x = 0 := by
    intro x hx
    have eh := he x hx
    have eg := ge x hx
    rw [hc] at eh
    simp only [eval_mul, eval_C] at eh
    have eq0 : c*(c-1)*(g.eval x*g.eval (z*x)) = 0 := by
      linear_combination c*eg-eh
    have := (mul_eq_zero.mp eq0).resolve_left (mul_ne_zero c0 (sub_ne_zero.mpr c1))
    simpa using this
  have gz : g*rot z g = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S _ vanish
    apply degree_le_natDegree.trans_lt
    have bound := natDegree_mul_le (p := g) (q := rot z g)
    have gr := (rot_degree z g).trans hg
    have : (g*rot z g).natDegree < S.card := by omega
    exact_mod_cast this
  exact False.elim (mul_ne_zero g0 (rot_ne_zero hz g0) gz)

/-- The actual reduced twisted-norm state. The received word need not be polynomial. -/
def state (z : F) (u : F → F) (f : F[X]) (x : F) : F :=
  (u x-f.eval x)*(u (z*x)-f.eval (z*x))

/-- A cyclic twist does not generally give a function on the square quotient. -/
theorem linear_state_odd_part (z x : F) :
    state z (fun _ => 0) (1+X) x-state z (fun _ => 0) (1+X) (-x) =
      2*(1+z)*x := by
  simp only [state, eval_add, eval_one, eval_X]
  ring

/-- The failure of square-quotient descent already occurs for a linear message. -/
theorem linear_state_not_even (z x : F) (h2 : (2 : F) ≠ 0)
    (hz : z ≠ -1) (hx : x ≠ 0) :
    state z (fun _ => 0) (1+X) x ≠ state z (fun _ => 0) (1+X) (-x) := by
  intro heq
  have hsum : 1+z ≠ 0 := by
    intro h
    apply hz
    linear_combination h
  have hn := mul_ne_zero (mul_ne_zero h2 hsum) hx
  apply hn
  rw [← linear_state_odd_part, heq, sub_self]

/-- Every finite common-state family has at most two distinct messages. -/
theorem state_card_le_two (S : Finset F) (z : F) (hz : z ≠ 0) (u : F → F)
    (L : Finset F[X]) (N : F → F) (D : ℕ)
    (hS : ∀ x ∈ S, z * x ∈ S) (hdeg : ∀ f ∈ L, f.natDegree ≤ D)
    (hsize : 5 * D < S.card)
    (hinj : Set.InjOn (fun j : ℕ => (z*z)^j) (Set.Iic D))
    (hn : ∀ f ∈ L, ∀ x ∈ S, state z u f x = N x) : L.card ≤ 2 := by
  classical
  by_contra bad
  obtain ⟨f, g, v, hf, hg, hv, hfg, hfv, hgv⟩ :=
    Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge bad)
  have edge (w : F[X]) (hw : w ∈ L) :
      edgeEquation S z (fun x => u x-f.eval x) (w-f) := by
    intro x hx
    have eq := (hn f hf x hx).trans (hn w hw x hx).symm
    simp only [state, eval_sub] at eq ⊢
    linear_combination eq
  have e := edge_differences_eq S z hz (fun x => u x-f.eval x) (g-f) (v-f) D hS
    ((natDegree_sub_le ..).trans (max_le (hdeg g hg) (hdeg f hf)))
    ((natDegree_sub_le ..).trans (max_le (hdeg v hv) (hdeg f hf))) hsize hinj
    (edge g hg) (edge v hv)
  rcases e with e | e | e
  · exact hfg (sub_eq_zero.mp e).symm
  · exact hfv (sub_eq_zero.mp e).symm
  · exact hgv (sub_left_injective e)

/-- The power-separation hypothesis follows from the actual rotation order. -/
theorem square_powers_inj {z : F} {n D : ℕ} (hz : IsPrimitiveRoot z n)
    (hD : 2 * D < n) : Set.InjOn (fun j : ℕ => (z*z)^j) (Set.Iic D) := by
  intro i hi j hj heq
  have hi' : 2*i < n := by simp only [Set.mem_Iic] at hi; omega
  have hj' : 2*j < n := by simp only [Set.mem_Iic] at hj; omega
  have hp : z^(2*i) = z^(2*j) := by simpa [pow_mul, pow_two] using heq
  have := hz.pow_inj hi' hj' hp
  omega

/-- The numerical degree windows for the two lower production rates. -/
theorem production_windows :
    5*(2^27-1 : ℕ) < 2^30 ∧ 5*(2^26-1 : ℕ) < 2^30 ∧
    2*(2^27-1 : ℕ) < 2^30 ∧ 2*(2^26-1 : ℕ) < 2^30 := by norm_num

/-! ## A field-uniform obstruction to extending the cap to half rate

The following eight-site construction uses genuine cubic messages. Every
message hits five sites and every adjacent residual product is zero.
The note gives the power-map lift to every dyadic production length.
-/

/-- The octagon in cyclic order when `z^4 = -1`. -/
def octagon (z : F) : Fin 8 → F :=
  ![1, z, z^2, z^3, -1, -z, -(z^2), -(z^3)]

/-- First nonzero message in the three-message construction. -/
def firstMessage (z : F) : F[X] := (X-C (z^2))*(X^2+1)

/-- Second nonzero message in the three-message construction. -/
def secondMessage (z : F) : F[X] :=
  C (1/2 : F)*(X-C (z^2))*(X-C z)*(X+C (z^3))

/-- The receiver selects the first message at sites 0, 3, 5 and zero elsewhere. -/
def octagonReceiver (z : F) (j : Fin 8) : F :=
  if j = 0 ∨ j = 3 ∨ j = 5 then (firstMessage z).eval (octagon z j) else 0

private theorem difference_factor (z : F) (hz : z ^ 4 = -1) (h2 : (2 : F) ≠ 0) :
    firstMessage z-secondMessage z =
      C (1/2 : F)*(X-C (z^2))*(X+C z)*(X-C (z^3)) := by
  have hz' : (C z : F[X])^4 = -1 := by simpa using congrArg C hz
  have hi : (C (1/2 : F) : F[X])*2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul]
    simp [h2]
  dsimp [firstMessage, secondMessage]
  simp only [map_pow]
  linear_combination -(X-C z^2)*(X^2+1)*hi + 2*C (1/2 : F)*(X-C z^2)*hz'

/-- The two nonzero messages are distinct cubics, in every odd characteristic. -/
theorem octagon_degrees_distinct (z : F) (h2 : (2 : F) ≠ 0) :
    (firstMessage z).natDegree = 3 ∧ (secondMessage z).natDegree = 3 ∧
    firstMessage z ≠ 0 ∧ secondMessage z ≠ 0 ∧ firstMessage z ≠ secondMessage z := by
  have ha : (firstMessage z).leadingCoeff = 1 := by
    simp only [firstMessage, leadingCoeff_mul, leadingCoeff_X_sub_C,
      leadingCoeff_X_pow_add_one (by decide : 0 < 2), mul_one]
  have hb : (secondMessage z).leadingCoeff = (1/2 : F) := by
    simp only [secondMessage, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_X_sub_C, leadingCoeff_X_add_C, mul_one]
  have a0 : firstMessage z ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at ha; exact zero_ne_one ha
  have b0 : secondMessage z ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hb
    exact (one_div_ne_zero h2) hb.symm
  have ab : firstMessage z ≠ secondMessage z := by
    intro h
    have heq : (1 : F) = 1/2 := ha.symm.trans ((congrArg leadingCoeff h).trans hb)
    have hh : (2 : F) = 1 := by
      have hm := congrArg (fun x : F => x*2) heq
      simpa [h2] using hm
    have : (1 : F) = 0 := by linear_combination hh
    exact one_ne_zero this
  refine ⟨?_, ?_, a0, b0, ab⟩
  · have hn : (X^2+1 : F[X]) ≠ 0 := X_pow_add_C_ne_zero (by decide : 0 < 2) 1
    rw [firstMessage, natDegree_mul (X_sub_C_ne_zero _) hn, natDegree_X_sub_C]
    have hd : (X^2+1 : F[X]).natDegree = 2 := natDegree_X_pow_add_C
    rw [hd]
  · rw [secondMessage, mul_assoc, mul_assoc, natDegree_C_mul (one_div_ne_zero h2)]
    rw [natDegree_mul (X_sub_C_ne_zero _) (mul_ne_zero (X_sub_C_ne_zero _)
      (X_add_C_ne_zero _)), natDegree_mul (X_sub_C_ne_zero _) (X_add_C_ne_zero _)]
    simp only [natDegree_X_sub_C, natDegree_X_add_C]

/-- Consecutive entries are multiplication by the same primitive rotation. -/
theorem octagon_next (z : F) (hz : z ^ 4 = -1) (j : Fin 8) :
    octagon z (j+1) = z*octagon z j := by
  fin_cases j <;> simp [octagon] <;> ring_nf <;> simp [hz]

/-- Five specified agreements for the zero message. -/
theorem zero_hits (z : F) (j : Fin 8)
    (hj : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 7) :
    octagonReceiver z j = 0 := by
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [octagonReceiver]

/-- Five specified agreements for the first cubic. -/
theorem first_hits (z : F) (hz : z ^ 4 = -1) (j : Fin 8)
    (hj : j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6) :
    octagonReceiver z j = (firstMessage z).eval (octagon z j) := by
  have hsq : (z^2)^2 + 1 = 0 := by simpa [← pow_mul] using add_eq_zero_iff_eq_neg.mpr hz
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    simp [octagonReceiver, octagon, firstMessage, hsq]

/-- Five specified agreements for the second cubic. -/
theorem second_hits (z : F) (hz : z ^ 4 = -1) (h2 : (2 : F) ≠ 0) (j : Fin 8)
    (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 7) :
    octagonReceiver z j = (secondMessage z).eval (octagon z j) := by
  have hd := difference_factor z hz h2
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · simp [octagonReceiver, octagon, secondMessage]
  · simp [octagonReceiver, octagon, secondMessage]
  · simp only [octagonReceiver, or_true, true_or, ite_true]
    apply sub_eq_zero.mp
    rw [← eval_sub, hd]
    simp [octagon]
  · simp only [octagonReceiver, or_true, true_or, ite_true]
    apply sub_eq_zero.mp
    rw [← eval_sub, hd]
    simp [octagon]
  · simp [octagonReceiver, octagon, secondMessage]

/-- All three genuine polynomial messages have the identical zero edge state. -/
theorem octagon_three_states (z : F) (hz : z ^ 4 = -1) (h2 : (2 : F) ≠ 0)
    (f : F[X]) (hf : f = 0 ∨ f = firstMessage z ∨ f = secondMessage z)
    (j : Fin 8) :
    (octagonReceiver z j-f.eval (octagon z j))*
      (octagonReceiver z (j+1)-f.eval (octagon z (j+1))) = 0 := by
  rcases hf with rfl | rfl | rfl
  · have hit : octagonReceiver z j = 0 ∨ octagonReceiver z (j+1) = 0 := by
      fin_cases j <;> first | exact Or.inl (zero_hits z _ (by decide)) |
        exact Or.inr (zero_hits z _ (by decide))
    simpa using mul_eq_zero.mpr hit
  · have hit : octagonReceiver z j = (firstMessage z).eval (octagon z j) ∨
        octagonReceiver z (j+1) = (firstMessage z).eval (octagon z (j+1)) := by
      fin_cases j <;> first | exact Or.inl (first_hits z hz _ (by decide)) |
        exact Or.inr (first_hits z hz _ (by decide))
    exact mul_eq_zero.mpr (hit.imp sub_eq_zero.mpr sub_eq_zero.mpr)
  · have hit : octagonReceiver z j = (secondMessage z).eval (octagon z j) ∨
        octagonReceiver z (j+1) = (secondMessage z).eval (octagon z (j+1)) := by
      fin_cases j <;> first | exact Or.inl (second_hits z hz h2 _ (by decide)) |
        exact Or.inr (second_hits z hz h2 _ (by decide))
    exact mul_eq_zero.mpr (hit.imp sub_eq_zero.mpr sub_eq_zero.mpr)

#print axioms linear_state_not_even
#print axioms square_powers_inj
#print axioms production_windows
#print axioms octagon_degrees_distinct
#print axioms octagon_next
#print axioms first_hits
#print axioms second_hits
#print axioms octagon_three_states

#print axioms local_collision
#print axioms collision_polynomial
#print axioms proportional_of_cross
#print axioms edge_differences_eq
#print axioms state_card_le_two
end ProximityGap.TwistedNormFibreDescent
