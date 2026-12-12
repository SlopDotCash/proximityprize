/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lower bound for the return mass of an incidence walk

For a test matrix A = V Vᵀ and a real step matrix B, Cauchy gives
⟨A,B⟩² ≤ tr(A) ⟨A,Bᵀ B⟩. Iteration needs no commutativity or positivity
of the step matrix. For symmetric B the iterates are its dyadic powers.
-/

namespace ProximityGap.PaleyIncidenceWalk

open Finset

variable {ι κ : Type*}

noncomputable def gram (t : Finset κ) (v : ι → κ → ℝ) (i j : ι) :=
  ∑ a ∈ t, v i a * v j a

noncomputable def pair (s : Finset ι) (A B : ι → ι → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, A i j * B i j

noncomputable def step (s : Finset ι) (B : ι → ι → ℝ) (i j : ι) :=
  ∑ l ∈ s, B l i * B l j

noncomputable def walk (s : Finset ι) (B : ι → ι → ℝ) : ℕ → ι → ι → ℝ
  | 0 => B
  | h + 1 => step s (walk s B h)

private theorem expanded (s : Finset ι) (t : Finset κ) (v : ι → κ → ℝ) (B : ι → ι → ℝ) :
    (∑ i ∈ s, ∑ a ∈ t, (∑ j ∈ s, B i j * v j a) ^ 2) = pair s (gram t v) (step s B) := by
    have he (i : ι) : (∑ a ∈ t, (∑ j ∈ s, B i j * v j a) ^ 2) =
        ∑ j ∈ s, ∑ l ∈ s, gram t v j l * (B i j * B i l) := by
      simp_rw [sq, sum_mul_sum, sum_comm (s := t) (t := s)]
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
      rw [gram, sum_mul]
      exact sum_congr rfl fun a _ => by ring
    simp_rw [he]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by rw [step, mul_sum]

theorem double_step (s : Finset ι) (t : Finset κ) (v : ι → κ → ℝ) (B : ι → ι → ℝ) :
    pair s (gram t v) B ^ 2 ≤
      (∑ i ∈ s, ∑ a ∈ t, v i a ^ 2) * pair s (gram t v) (step s B) := by
  let w (i : ι) (a : κ) := ∑ j ∈ s, B i j * v j a
  have hp : (∑ i ∈ s, ∑ a ∈ t, v i a * w i a) = pair s (gram t v) B := by
    unfold pair gram w
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
  have hs : (∑ i ∈ s, ∑ a ∈ t, w i a ^ 2) = pair s (gram t v) (step s B) :=
    expanded s t v B
  have h := sum_mul_sq_le_sq_mul_sq (s ×ˢ t)
    (fun e => v e.1 e.2) (fun e => w e.1 e.2)
  simp only [sum_product] at h
  rwa [hp, hs] at h

/-- A large pairing forces a large sum of squares after arbitrarily many doublings. -/
theorem return_mass (s : Finset ι) (t : Finset κ) (v : ι → κ → ℝ) (B : ι → ι → ℝ)
    (N d : ℝ) (hn : 0 < N) (hd : 0 ≤ d)
    (hm : (∑ i ∈ s, ∑ a ∈ t, v i a ^ 2) ≤ N)
    (hb : N * d ≤ pair s (gram t v) B) (h : ℕ) :
    (N * d ^ (2 ^ h)) ^ 2 ≤
      pair s (gram t v) (gram t v) * pair s (walk s B h) (walk s B h) := by
  have low (j : ℕ) : N * d ^ (2 ^ j) ≤ pair s (gram t v) (walk s B j) := by
    induction j with
    | zero => simpa [walk] using hb
    | succ j ih =>
      have hi := (pow_le_pow_left₀ (by positivity) ih 2).trans
        (double_step s t v (walk s B j))
      have hp : 0 ≤ pair s (gram t v) (step s (walk s B j)) := by
        rw [← expanded]
        positivity
      apply le_of_mul_le_mul_left _ hn
      rw [walk, pow_succ, pow_mul]
      rw [mul_pow] at hi
      exact le_trans (by convert hi using 1; ring) (mul_le_mul_of_nonneg_right hm hp)
  have hcs := sum_mul_sq_le_sq_mul_sq (s ×ˢ s)
    (fun e => gram t v e.1 e.2) (fun e => walk s B h e.1 e.2)
  simp only [sum_product, sq] at hcs
  exact (pow_le_pow_left₀ (by positivity) (low h) 2).trans (by rw [sq]; exact hcs)

#print axioms double_step
#print axioms return_mass

end ProximityGap.PaleyIncidenceWalk
