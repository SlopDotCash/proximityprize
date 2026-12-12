/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyQuadraticFrame

/-!
# Pair coefficients in the squarefree quadratic family

Use one orientation of each distinct pair. The four-site input is exactly the
one used for the weighted fourth moment. Summing over the complementary quadratic
classes gives a bound even for arbitrary real weights on pairs.
-/

namespace ProximityGap.PaleyPairEnergy

open Finset PaleyQuadraticFrame

variable {α ι E : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype E]

/-- Each chosen pair contributes at both of its endpoints. -/
def inc (a b : E → α) (x : α) (i : E) : ℝ := d x (a i) + d x (b i)

omit [Fintype E] in
private theorem meet (a b : E → α) (i j : E) :
    ∑ x, inc a b x i * inc a b x j =
      d (a i) (a j) + d (a i) (b j) + d (b i) (a j) + d (b i) (b j) := by
  simp only [inc, mul_add, add_mul, sum_add_distrib, d, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true]
  ring

omit [Fintype E] in
/-- Restriction of the four-site tensor to a family of distinct unordered pairs. -/
theorem restrict [DecidableEq E] (p : ℝ) (a b : E → α) (hd : ∀ i, a i ≠ b i)
    (hu : ∀ i j, a i = a j → b i = b j → i = j)
    (hr : ∀ i j, a i = b j → b i ≠ a j) (i j : E) :
    kernel p (a i) (b i) (a j) (b j) =
      3 - (p + 1) * (∑ x, inc a b x i * inc a b x j) + p ^ 2 * d i j := by
  have hi : d (a i) (a j) * d (b i) (b j) = d i j := by
    by_cases he : i = j
    · subst j
      simp [d]
    by_cases h : a i = a j
    · have hn : b i ≠ b j := fun h' => he (hu i j h h')
      simp [d, he, hn]
    · simp [d, he, h]
  have hj : d (a i) (b j) * d (b i) (a j) = 0 := by
    by_cases h : a i = b j
    · simp [d, hr i j h]
    · simp [d, h]
  have hz (k : E) : d (a k) (b k) = 0 := by simp [d, hd k]
  rw [kernel, meet, hz i, hz j, hi, hj]
  ring

private theorem expand (M : ι → E → ℝ) (f : E → ℝ) :
    ∑ Q, (∑ i, M Q i * f i) ^ 2 =
      ∑ i, ∑ j, (f i * f j) * (∑ Q, M Q i * M Q j) := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Complementary Gram identity. The sum over all Q includes the split classes. -/
theorem energy (p : ℝ) (c : ι → α → ℝ) (a b : E → α) (hd : ∀ i, a i ≠ b i)
    (hu : ∀ i j, a i = a j → b i = b j → i = j)
    (hr : ∀ i j, a i = b j → b i ≠ a j)
    (hc : ∀ i j k l, ∑ Q, c Q i * c Q j * c Q k * c Q l = kernel p i j k l)
    (f : E → ℝ) :
    ∑ Q, (∑ i, c Q (a i) * c Q (b i) * f i) ^ 2 =
      p ^ 2 * (∑ i, f i ^ 2) + 3 * (∑ i, f i) ^ 2 -
        (p + 1) * ∑ x, (∑ i, inc a b x i * f i) ^ 2 := by
  classical
  let M := fun Q i => c Q (a i) * c Q (b i)
  have he (i j : E) : ∑ Q, M Q i * M Q j =
      3 - (p + 1) * (∑ x, inc a b x i * inc a b x j) + p ^ 2 * d i j := by
    simp only [M, ← mul_assoc, hc, restrict p a b hd hu hr]
  change ∑ Q, (∑ i, M Q i * f i) ^ 2 = _
  rw [expand M, expand (inc a b)]
  simp_rw [he]
  have h₁ : ∑ i, ∑ j, f i * f j * d i j = ∑ i, f i ^ 2 := by
    simp [d, mul_ite, sq]
  simp only [mul_add, mul_sub, mul_left_comm (f _ * f _) (p + 1),
    mul_left_comm (f _ * f _) (p ^ 2), sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← sum_mul]
  rw [h₁]
  ring

/-- Bound any subfamily of rows, in particular the rows indexed by split forms. -/
theorem bound (p : ℝ) (hp : (Fintype.card α : ℝ) = p + 1)
    (c : ι → α → ℝ) (a b : E → α) (hd : ∀ i, a i ≠ b i)
    (hu : ∀ i j, a i = a j → b i = b j → i = j)
    (hr : ∀ i j, a i = b j → b i ≠ a j)
    (hc : ∀ i j k l, ∑ Q, c Q i * c Q j * c Q k * c Q l = kernel p i j k l)
    (f : E → ℝ) (s : Finset ι) :
    (∑ Q ∈ s, (∑ i, c Q (a i) * c Q (b i) * f i) ^ 2) + (∑ i, f i) ^ 2 ≤
      p ^ 2 * ∑ i, f i ^ 2 := by
  let g := fun x => ∑ i, inc a b x i * f i
  have hs : ∑ x, g x = 2 * ∑ i, f i := by
    unfold g
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]
    simp [inc, d, sum_add_distrib, show (1 : ℝ) + 1 = 2 by ring]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : α => (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ, hp, hs] at h
  unfold g at h
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun Q =>
    (∑ i, c Q (a i) * c Q (b i) * f i) ^ 2) (subset_univ s) (fun _ _ _ => sq_nonneg _)
  rw [energy p c a b hd hu hr hc f] at hl
  linarith only [h, hl]

#print axioms restrict
#print axioms energy
#print axioms bound

end ProximityGap.PaleyPairEnergy
