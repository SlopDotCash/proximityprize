/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two reflections and descent under a half turn

A large antisymmetric component forces small symmetric energy.
Subtracting a marked pair still leaves enough room for the square
test, which in turn makes the parity test available. The arithmetic
exclusions over the BLS field are external to this file.
-/

set_option autoImplicit false
namespace ProximityGap.McaHalfTurn
open Finset Polynomial
variable {I : Type} [Fintype I]

/-- Squared Euclidean norm, kept integral. -/
def normSq (z : I → ℤ) : ℤ := ∑ i, z i ^ 2

/-- The fourth coordinate in the Hadamard identity can be dropped. -/
theorem quartet (a b c d : ℤ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    (a+b+c+d-2)^2 + (a-b-(c-d))^2 + (a-b+(c-d))^2 ≤ 4 := by
  have bit (t : ℤ) (h : t = 0 ∨ t = 1) : t ^ 2 = t := by
    rcases h with rfl | rfl <;> decide
  linarith [bit a ha, bit b hb, bit c hc, bit d hd, sq_nonneg (a+b-c-d)]

/-- Marking one inverse pair costs at most 40 in the full difference
vector, including the two orders of each sibling pair. -/
theorem difference (r : Equiv.Perm I) (x e : I → ℤ)
    (hx : ∀ i, -2 ≤ x i ∧ x i ≤ 2)
    (he : ∀ i, e i = 0 ∨ e i = 2 ∨ e i = -2) (hs : normSq e ≤ 8) :
    normSq (fun i => x i - x (r i) - e i) ≤ 4 * normSq x + 40 := by
  have est (i : I) :
      (x i - x (r i) - e i)^2 ≤ 2 * x i^2 + 2 * x (r i)^2 + 5 * e i^2 := by
    have h := sq_nonneg (x i + x (r i))
    obtain ⟨ha,hb⟩ := hx i
    obtain ⟨hc,hd⟩ := hx (r i)
    rcases he i with h'|h'|h' <;> rw [h'] <;> linarith
  have sum := sum_le_sum (s := univ) (fun i _ => est i)
  have eq : ∑ i, x (r i)^2 = ∑ i, x i^2 := Equiv.sum_comp r (fun i => x i^2)
  simp only [sum_add_distrib, ← mul_sum, eq] at sum
  unfold normSq at *
  linarith

/-- The three consequences of testing the joint congruences. For an
even vector, dividing the stronger log congruence by two lets one
use the first test on a vector of one quarter the squared norm. -/
def Exclusions (r : Equiv.Perm I) (z : I → ℤ) : Prop :=
  (normSq z ≤ 127 → z = 0) ∧
  ((∀ i, z i % 2 = 0) → normSq z ≤ 508 → z = 0) ∧
  ((∀ i, z i % 2 = z (r i) % 2) → normSq z ≤ 254 → z = 0)

/-- Apply the short-vector exclusions on the two reflections.
The second vector is stored in reverse order. -/
theorem rigidity (r : Equiv.Perm I) (x u v e : I → ℤ)
    (hx : ∀ i, -2 ≤ x i ∧ x i ≤ 2)
    (he : ∀ i, e i = 0 ∨ e i = 2 ∨ e i = -2) (hs : normSq e ≤ 8)
    (hu : ∀ i, u i % 2 = x i % 2) (hv : ∀ i, v i % 2 = x i % 2)
    (ht : normSq x + normSq u + normSq v ≤ 508)
    (hU : Exclusions r u) (hV : Exclusions r v)
    (hsq : normSq (fun i => x i - x (r i) - e i) ≤ 1048 →
      ∀ i, x i - x (r i) - e i = 0) :
    u = 0 ∧ v = 0 := by
  have pos (z : I → ℤ) : 0 ≤ normSq z := sum_nonneg fun _ _ => sq_nonneg _
  have px := pos x
  have pu := pos u
  have pv := pos v
  by_cases zu : u = 0
  · exact ⟨zu, hV.2.1 (fun i => by rw [hv, ← hu, zu]; rfl) (by omega)⟩
  by_cases zv : v = 0
  · exact ⟨hU.2.1 (fun i => by rw [hu, ← hv, zv]; rfl) (by omega), zv⟩
  have nu : ¬ normSq u ≤ 127 := fun h => zu (hU.1 h)
  have nv : ¬ normSq v ≤ 127 := fun h => zv (hV.1 h)
  have eq := hsq (by have := difference r x e hx he hs; omega)
  have par (i : I) : x i % 2 = x (r i) % 2 := by
    have := eq i
    rcases he i with h|h|h <;> omega
  rcases le_total (normSq u) (normSq v) with h|h
  · exact (zu (hU.2.2 (fun i => by rw [hu, hu, par i]) (by omega))).elim
  · exact (zv (hV.2.2 (fun i => by rw [hv, hv, par i]) (by omega))).elim

/-- On a 127-element index set the four indicator bits in each orbit
must be equal on opposite sites, given the explicit arithmetic tests. -/
theorem antipodal (r : Equiv.Perm I) (hn : Fintype.card I = 127)
    (a b c d e : I → ℤ)
    (bits : ∀ i, (a i = 0 ∨ a i = 1) ∧ (b i = 0 ∨ b i = 1) ∧
      (c i = 0 ∨ c i = 1) ∧ (d i = 0 ∨ d i = 1))
    (he : ∀ i, e i = 0 ∨ e i = 2 ∨ e i = -2) (hs : normSq e ≤ 8)
    (hU : Exclusions r (fun i => a i - b i - (c i - d i)))
    (hV : Exclusions r (fun i => a i - b i + (c i - d i)))
    (hsq : ∀ x : I → ℤ, (∀ i, x i = a i + b i + c i + d i - 2) →
      normSq (fun i => x i - x (r i) - e i) ≤ 1048 →
      ∀ i, x i - x (r i) - e i = 0) :
    a = b ∧ c = d := by
  let x := fun i => a i + b i + c i + d i - 2
  let u := fun i => a i - b i - (c i - d i)
  let v := fun i => a i - b i + (c i - d i)
  have ht : normSq x + normSq u + normSq v ≤ 508 := by
    unfold normSq
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ ≤ ∑ _i : I, (4 : ℤ) := by
        apply sum_le_sum
        intro i _
        obtain ⟨ha,hb,hc,hd⟩ := bits i
        exact quartet _ _ _ _ ha hb hc hd
      _ = 508 := by simp [hn]
  obtain ⟨h₁,h₂⟩ := rigidity r x u v e
    (fun i => by have := bits i; dsimp [x]; omega) he hs
    (fun i => by dsimp [u,x]; omega) (fun i => by dsimp [v,x]; omega)
    ht hU hV (hsq x fun _ => rfl)
  have eq (i : I) : a i = b i ∧ c i = d i := by
    have p : a i - b i - (c i - d i) = 0 := congrFun h₁ i
    have q : a i - b i + (c i - d i) = 0 := congrFun h₂ i
    omega
  exact ⟨funext fun i => (eq i).1, funext fun i => (eq i).2⟩

variable {F : Type} [Field F]

/-- Cancellation of the even denominator transfers the symmetry
of the split locator to the original message. -/
theorem descend (T : Finset F) (hT : ∀ z ∈ T, -z ∈ T) (hc : Even T.card)
    (A D q : F[X]) (hd : D ≠ 0)
    (h : expand F 2 A - expand F 2 D * q = ∏ z ∈ T, (X - C z)) :
    q.comp (-X) = q := by
  have loc : (∏ z ∈ T, (X - C z)).comp (-X) = ∏ z ∈ T, (X - C z) := by
    rw [Polynomial.prod_comp]
    calc
      _ = ∏ z ∈ T, ((-1 : F[X]) * (X - C (-z))) := by
        apply prod_congr rfl
        intro z _
        simp [sub_comp]
        ring
      _ = _ := by
        rw [prod_mul_distrib, prod_const, hc.neg_one_pow, one_mul]
        exact prod_bij' (fun z _ => -z) (fun z _ => -z)
          (fun z hz => hT z hz) (fun z hz => hT z hz)
          (fun z _ => neg_neg z) (fun z _ => neg_neg z) (fun _ _ => rfl)
  have inv (p : F[X]) : (expand F 2 p).comp (-X) = expand F 2 p := by
    rw [expand_eq_comp_X_pow, comp_assoc, pow_comp, X_comp, neg_sq]
  rw [← h, sub_comp, mul_comp, inv, inv] at loc
  exact mul_left_cancel₀ ((expand_ne_zero (by decide : 0 < 2)).mpr hd)
    (sub_right_injective loc)

end ProximityGap.McaHalfTurn

#print axioms ProximityGap.McaHalfTurn.quartet
#print axioms ProximityGap.McaHalfTurn.difference
#print axioms ProximityGap.McaHalfTurn.rigidity
#print axioms ProximityGap.McaHalfTurn.antipodal
#print axioms ProximityGap.McaHalfTurn.descend
