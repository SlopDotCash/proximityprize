import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.Ring

/-! # Simultaneous cancellation at the two fractional slopes of an index-five packet

Use T for the base parameter, U for the centered ordinate, h for the coefficients
of H₃, and w for those of U G. All weights are multiplied by three.
-/

namespace McaSimpleCancellation

variable {K : Type*} [Field K]

/-- Pointwise chart restrictions after the identity H₂ + 2 H₃ = 0. -/
structure Chart (g a s : ℕ) (h w : K) : Prop where
  support : (h = 0 ∧ w = 0) ∨
    ((a = 0 → g ≤ s) ∧ (a = 1 → g ≤ s + 3) ∧
     (a = 2 → g ≤ s + 4) ∧ (3 ≤ a → g ≤ s + a + 3))
  first : a = 0 → s = g → w = 0
  second : a = 1 → s + 3 = g → w = h
  third : a = 3 → s + 6 = g → w = 2 * h

/-- Three times the edge height at slope b/3, for b = 1 or 2. -/
def edge (g b : ℕ) : ℕ := if b = 1 then g else 2 * g - 3

/-- Every low coefficient of 3 U G + U H₃' − g H₃ vanishes. -/
theorem cancel {g a s b : ℕ} {h w : K} (C : Chart g a s h w)
    (hb : b = 1 ∨ b = 2) (low : 3 * a + b * s ≤ edge g b) :
    3 * w + (s : K) * h - (g : K) * h = 0 := by
  rcases C.support with ⟨rfl, rfl⟩ | ⟨h0, h1, h2, h3⟩
  · ring
  have hv : a = 0 ∧ s = g ∨ a = 1 ∧ s + 3 = g ∨ a = 3 ∧ s + 6 = g := by
    rcases hb with rfl | rfl <;> simp [edge] at low <;> omega
  rcases hv with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩
  · rw [C.first ha hs, hs]
    ring
  · rw [C.second ha hs, ← hs]
    push_cast
    ring
  · rw [C.third ha hs, ← hs]
    push_cast
    ring

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

private theorem nat_le (v : Valuation K Γ) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero, v.map_zero]; exact zero_le
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_add_le ih (le_of_eq v.map_one)

/-- Local resultant gain. The finite expansion may use any common set of exponent
pairs. At a root of H₃ the value V = G + H₃'/3 gains one third of a base order.
The hypotheses supply the root equation and the expansion of 3 U V. -/
theorem root_bound (v : Valuation K Γ) {ρ : Γ} (hp : 0 < ρ) (hle : ρ ≤ 1)
    {T U V : K} {g b : ℕ} (hg : 6 ≤ g) (hb : b = 1 ∨ b = 2)
    (ht : v T = ρ ^ 3) (hu : v U = ρ ^ b) (hthree : v (3 : K) = 1)
    (S : Finset (ℕ × ℕ)) (h w : ℕ × ℕ → K)
    (hc : ∀ i ∈ S, Chart g i.1 i.2 (h i) (w i))
    (hi : ∀ i ∈ S, v (h i) ≤ 1 ∧ v (w i) ≤ 1)
    (root : ∑ i ∈ S, h i * (T ^ i.1 * U ^ i.2) = 0)
    (eval : 3 * U * V = ∑ i ∈ S, (3 * w i + (i.2 : K) * h i) * (T ^ i.1 * U ^ i.2)) :
    v V ≤ ρ ^ (edge g b + 1 - b) := by
  have exp : b + (edge g b + 1 - b) = edge g b + 1 := by
    rcases hb with rfl | rfl <;> simp [edge] <;> omega
  apply (mul_le_mul_iff_right₀ (pow_pos hp b)).mp
  rw [← pow_add, exp, ← hu, ← v.map_mul, ← one_mul (U * V), ← mul_assoc]
  have eq : 3 * U * V = ∑ i ∈ S,
      (3 * w i + (i.2 : K) * h i - (g : K) * h i) * (T ^ i.1 * U ^ i.2) := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc (g : K), ← Finset.mul_sum,
      root, mul_zero, sub_zero]
    exact eval
  have eqv : v (1 * U * V) = v (3 * U * V) := by
    simp only [v.map_mul, v.map_one, hthree]
  rw [eqv, eq]
  apply v.map_sum_le
  intro i hmem
  by_cases low : 3 * i.1 + b * i.2 ≤ edge g b
  · rw [cancel (hc i hmem) hb low, zero_mul, v.map_zero]
    exact zero_le
  obtain ⟨hh, hw⟩ := hi i hmem
  have mul {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
    rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le hx).trans hy
  have unit := v.map_sub_le (v.map_add_le (mul hthree.le hw) (mul (nat_le v i.2) hh))
    (mul (nat_le v g) hh)
  rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow, ht, hu, ← pow_mul, ← pow_mul, ← pow_add]
  exact (mul_le_of_le_one_left zero_le unit).trans
    (pow_le_pow_of_le_one hp.le hle (by omega))

open Polynomial

/-- Specialize the base parameter and leave the ordinate free. -/
noncomputable def expandAt (T : K) (S : Finset (ℕ × ℕ)) (h : ℕ × ℕ → K) : K[X] :=
  ∑ i ∈ S, C (h i * T ^ i.1) * X ^ i.2

/-- The gain for the ordinary polynomial derivative, with no information
required on the higher terms of the root. -/
theorem polynomial_bound (v : Valuation K Γ) {ρ : Γ} (hp : 0 < ρ) (hle : ρ ≤ 1)
    {T U : K} {g b : ℕ} (hg : 6 ≤ g) (hb : b = 1 ∨ b = 2)
    (ht : v T = ρ ^ 3) (hu : v U = ρ ^ b) (hthree : v (3 : K) = 1)
    (S : Finset (ℕ × ℕ)) (h w : ℕ × ℕ → K)
    (hc : ∀ i ∈ S, Chart g i.1 i.2 (h i) (w i))
    (hi : ∀ i ∈ S, v (h i) ≤ 1 ∧ v (w i) ≤ 1)
    (G : K[X]) (hG : X * G = expandAt T S w) (root : (expandAt T S h).eval U = 0) :
    v (G.eval U + (derivative (expandAt T S h)).eval U / 3) ≤ ρ ^ (edge g b + 1 - b) := by
  apply root_bound v hp hle hg hb ht hu hthree S h w hc hi
  · simpa only [expandAt, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_assoc] using root
  have h3 : (3 : K) ≠ 0 := by
    intro hz
    rw [hz, v.map_zero] at hthree
    exact zero_ne_one hthree
  have wg := congrArg (Polynomial.eval U) hG
  simp only [expandAt, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at wg
  have rearrange (x y : K) : 3 * U * (x + y / 3) = 3 * (U * x) + U * y := by
    rw [mul_add, mul_assoc, mul_comm (3 : K) U, mul_assoc, mul_div_cancel₀ _ h3]
  rw [rearrange, wg]
  simp only [expandAt, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum,
    eval_mul, eval_pow, eval_C, eval_X, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a, s⟩ _
  cases s <;> simp [pow_succ] <;> ring

end McaSimpleCancellation
