/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Algebra.Basic

/-! # Product interpolation and the price of repeated quotient masks

The unused evaluations span after any fewer than h factors have
been chosen. This lets us replace every product of h linear forms
by a combination of products using h distinct evaluation sites.
-/
set_option autoImplicit false
namespace ProximityGap.McaQuotientProducts
open Finset

variable {F R I J : Type} [Field F] [CommRing R] [Algebra F R]

/-- Expand the next factor in the span of the remaining evaluations.
The ambient ring may be the ring of formal polynomials on a section. -/
theorem squarefree (h : ℕ) (v : I → R) (L : Submodule F R)
    (unused : ∀ S : Finset I, S.card < h →
      L ≤ Submodule.span F (v '' {i | i ∉ S}))
    (W : Submodule F R)
    (contains : ∀ S : Finset I, S.card = h → (∏ i ∈ S, v i) ∈ W)
    (l : List R) (hl : ∀ f ∈ l, f ∈ L) (S : Finset I)
    (size : S.card + l.length = h) :
    (∏ i ∈ S, v i) * l.prod ∈ W := by
  classical
  induction l generalizing S with
  | nil =>
    simpa using contains S (by simpa using size)
  | cons f l ih =>
    rw [List.length_cons] at size
    have hf := unused S (by omega) (hl f (List.mem_cons_self ..))
    rw [List.prod_cons]
    refine Submodule.span_induction (p := fun z _ => (∏ i ∈ S, v i) * (z * l.prod) ∈ W)
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, hi, rfl⟩
      have out : i ∉ S := hi
      have step := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (insert i S)
        (by rw [card_insert_of_notMem out]; omega)
      rwa [prod_insert out, mul_comm (v i), mul_assoc] at step
    · simp
    · intro x y _ _ hx hy
      rw [add_mul, mul_add]
      exact W.add_mem hx hy
    · intro c x _ hx
      rw [smul_mul_assoc, mul_smul_comm]
      exact W.smul_mem c hx

/-- Charge each basis product only on labels where it survives. -/
theorem charge [Fintype I] [Fintype J] (weight : I → ℕ) (visible : I → J → ℕ)
    (ρ : ℕ) (lower : ∀ i, weight i ≤ ∑ j, visible i j)
    (upper : ∀ j, ∑ i, visible i j ≤ ρ) :
    ∑ i, weight i ≤ ρ * Fintype.card J := by
  calc
    _ ≤ ∑ i, ∑ j, visible i j := sum_le_sum fun i _ => lower i
    _ = ∑ j, ∑ i, visible i j := sum_comm
    _ ≤ ∑ _j : J, ρ := sum_le_sum fun j _ => upper j
    _ = _ := by simp [Nat.mul_comm]

/-- Every nonjoint site in a repeated nominal mask costs all but
one of the labels a missing agreement. -/
theorem repeatPrice (l t e : ℕ) (many : 64 ≤ l)
    (cost : (l - 1) * t ≤ l * e) : 63 * t ≤ 64 * e := by
  have left : 63 * l ≤ 64 * (l - 1) := by omega
  have bound : l * (63 * t) ≤ l * (64 * e) := by
    calc
      _ = 63 * l * t := by ring
      _ ≤ 64 * (l - 1) * t := Nat.mul_le_mul_right t left
      _ = 64 * ((l - 1) * t) := by ring
      _ ≤ 64 * (l * e) := Nat.mul_le_mul_left 64 cost
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left bound (by omega)

/-- The two hit fibers of an affine class cannot both have an
exceptional nonbeneficiary. -/
theorem oneException (e b : ℕ) (small : e ≤ 22177) (cap : b ≤ 4194304 - 2)
    (two : 2 * (4194304 - 2 * e) ≤ b) : False := by omega

/-- Successive increases at thresholds five through two. -/
theorem saving (a b c d p q r s : ℕ)
    (first : 5 * p ≤ a) (second : a + 4 * q ≤ b)
    (third : b + 3 * r ≤ c) (fourth : c + 2 * s ≤ d) :
    60 * (p + q + r + s) + 3 * a + 5 * b + 10 * c + 30 * d ≤ 60 * d := by
  omega

/-- The four resulting bounds on the union of physical holes,
including the additional test label. -/
theorem budget (a b c d p : ℕ)
    (save : 60 * p + 3 * a + 5 * b + 10 * c + 30 * d ≤ 60 * d) :
    (70 ≤ b → 77 ≤ c → 83 ≤ d → (257 + p - d) * 21383 ≤ 4194304) ∧
    (70 ≤ a → 77 ≤ b → 82 ≤ c → 88 ≤ d → (257 + p - d) * 22177 ≤ 4194304) ∧
    (d ≤ 128 → 30 ≤ b → 33 ≤ c → 35 ≤ d →
      (64 * p + 63 * (257 - 2 * d)) * 21383 ≤ 63 * 4194304) ∧
    (d ≤ 128 → 30 ≤ a → 33 ≤ b → 35 ≤ c → 38 ≤ d →
      (64 * p + 63 * (257 - 2 * d)) * 22177 ≤ 63 * 4194304) := by
  omega

/-- Evaluate binomial coefficients by the shorter product. -/
def bin (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem binEq (n k : ℕ) : bin n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial _ _).symm

/-- Upper bound for a section of positive dimension q. -/
def products (w q : ℕ) : ℕ :=
  bin (q + 128) (q - 1) + (w - 2 * q) * bin (q + 128) q

theorem productsEq (w q : ℕ) (pos : 0 < q) :
    products w q = (q + 128).choose 129 + (w - 2 * q) * (q + 128).choose 128 := by
  unfold products
  rw [binEq, binEq, Nat.choose_symm_of_eq_add (show q + 128 = q - 1 + 129 by omega),
    Nat.choose_symm_add (a := q) (b := 128)]

/-- Test every positive dimension up to a specified maximum. -/
def checkThrough (w left right : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 => decide (products w (q + 1) * left < right) && checkThrough w left right q

theorem checked (w left right h : ℕ) (test : checkThrough w left right h = true)
    (q : ℕ) (pos : 0 < q) (le : q ≤ h) : products w q * left < right := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [checkThrough, Bool.and_eq_true, decide_eq_true_eq] at test
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact test.1
    · exact ih test.2 (by omega)

/-- Twice the weight after excluding up to 256 labels. -/
def ordinary : ℕ :=
  154095187621958656428822154526901524486 * 16779667 - 512 * 536870912

/-- For each marginal rank, exclude the rank just below the floor
both for moving sections and for repeated scalar blocks. -/
def comparison (s j w r : ℕ) : Bool :=
  let right := bin (s - j) (s - j - 129) * ordinary
  let coeff := 2 * (s - 127) * 4194304
  checkThrough w (253 * coeff) right (w / 2) &&
    decide (bin (r + 128) (r - 1) * (4240000 * coeff) < right)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
-- Evaluate all candidate section dimensions in the seven rank comparisons.
theorem rankTable :
    comparison 132 3 69 29 = true ∧ comparison 132 2 76 32 = true ∧
    comparison 132 1 82 34 = true ∧ comparison 133 4 69 29 = true ∧
    comparison 133 3 76 32 = true ∧ comparison 133 2 81 34 = true ∧
    comparison 133 1 87 37 = true := by
  decide

/-- The product count with no condition on extra sites. Here the
lower bound uses the number of labels and only the moving sections. -/
def allExtras (w j : ℕ) : Bool :=
  checkThrough w 536870912 (bin (129 + j) j *
    (11626764440437983931573923101766351606 - 256)) (w / 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- Compute four further maxima over the section dimensions.
theorem allExtrasTable :
    allExtras 50 0 = true ∧ allExtras 56 1 = true ∧
    allExtras 60 2 = true ∧ allExtras 65 3 = true := by
  decide

/-- For smaller quotient masks the first few stages may be absent. -/
theorem unrestrictedBudget (a b c d p : ℕ)
    (save : 60 * p + 3 * a + 5 * b + 10 * c + 30 * d ≤ 60 * d) :
    (257 + p - d) * 16320 ≤ 4194304 ∧
    (51 ≤ d → (257 + p - d) * 18157 ≤ 4194304) ∧
    (51 ≤ c → 57 ≤ d → (257 + p - d) * 19065 ≤ 4194304) ∧
    (51 ≤ b → 57 ≤ c → 61 ≤ d → (257 + p - d) * 19784 ≤ 4194304) ∧
    (51 ≤ a → 57 ≤ b → 61 ≤ c → 66 ≤ d → (257 + p - d) * 20360 ≤ 4194304) := by
  omega

end ProximityGap.McaQuotientProducts

#print axioms ProximityGap.McaQuotientProducts.squarefree
#print axioms ProximityGap.McaQuotientProducts.charge
#print axioms ProximityGap.McaQuotientProducts.repeatPrice
#print axioms ProximityGap.McaQuotientProducts.oneException
#print axioms ProximityGap.McaQuotientProducts.saving
#print axioms ProximityGap.McaQuotientProducts.budget
#print axioms ProximityGap.McaQuotientProducts.productsEq
#print axioms ProximityGap.McaQuotientProducts.checked
#print axioms ProximityGap.McaQuotientProducts.rankTable
#print axioms ProximityGap.McaQuotientProducts.allExtrasTable
#print axioms ProximityGap.McaQuotientProducts.unrestrictedBudget
