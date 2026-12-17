/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Counting projective sections by a finite set of local conditions

These are the scalar determinant identity, balanced truncation of
incidence weights, counting by subsets and the production comparison.
The valuation argument constructing the weights is in the companion note.
-/

set_option autoImplicit false
namespace ProximityGap.ListProjectiveDescent
open Finset

/-- The lower-left entry squared divided by the determinant is unchanged
by the scalar used for a projective matrix. -/
theorem rescale_ratio {K : Type*} [Field K] (u v δ : K) (h : u ≠ 0) :
    (u*v)^2/(u^2*δ) = v^2/δ := by
  rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 h)]

/-- Balancing controls the number of incidences lost when replacing
the normalized pole weights by a fractional subset. -/
theorem truncate_weights {ι : Type*} (s : Finset ι)
    (a b count : ι → ℝ) (M u c : ℝ)
    (hM : 0 ≤ M) (le : ∀ i ∈ s, b i ≤ a i)
    (balanced : ∀ i ∈ s, 2 * count i ≤ M)
    (budget : ∑ i ∈ s, (a i - b i) ≤ 2 * (c - u)) :
    M*(u-c) + ∑ i ∈ s, a i*count i ≤ ∑ i ∈ s, b i*count i := by
  have bound : ∑ i ∈ s, (a i-b i)*count i ≤ ∑ i ∈ s, (a i-b i)*(M/2) := by
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (by linarith [balanced i hi]) (sub_nonneg.mpr (le i hi))
  rw [← sum_mul] at bound
  simp only [sub_mul, sum_sub_distrib] at bound
  have h := mul_le_mul_of_nonneg_right budget (show 0 ≤ M/2 by positivity)
  rw [sum_sub_distrib] at h
  linarith

/-- Knowing the total excess over unit capacity is enough to justify
both reductions of the weights. -/
theorem budget_after_truncation (u c mass excess loss : ℝ)
    (high : u ≤ c) (mass_le : mass ≤ 2 * c)
    (excess_le : excess ≤ c - u)
    (h : loss = max excess (mass - 2 * u)) : loss ≤ 2*(c-u) := by
  rw [h, max_le_iff]
  constructor <;> linarith

/-- A balanced family has at most one negative section number. If one
is negative, the bound on the total also controls its size. -/
theorem negative_size (M u x : ℝ) (large : 4 ≤ M) (hu : 0 ≤ u)
    (lower : (M - 2) * x ≤ M * u) : x ≤ 2*u := by
  by_contra! bad
  nlinarith [mul_pos (show 0 < M-2 by linarith) (sub_pos.mpr bad)]

/-- At level zero every site contributes either one incidence or at
least M - 1, so counting pairs bounds the population. -/
theorem level_zero (M t d n : ℝ) (large : 1 < M)
    (pairs : (M - 1) * (M * t - n) ≤ d * M * (M - 1)) : M*(t-d) ≤ n := by
  have h : M*t-n ≤ d*M := by
    apply le_of_mul_le_mul_left _ (show 0 < M-1 by linarith)
    linarith
  linarith

/-- A section of positive level q covering k local conditions can pay
its signed charge with all q-subsets of those conditions. -/
theorem pay_with_subsets (k q : ℕ) (hq : 0 < q) :
    (1:ℤ)+k-q ≤ (k.choose q : ℤ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases q with
    | zero => omega
    | succ q =>
      by_cases h : q ≤ k
      · have pos := Nat.choose_pos h
        rw [Nat.choose_succ_succ]
        have heq : k.choose (q+1) = k.choose q.succ := rfl
        omega
      · omega

/-- The parity count for at most 120 chosen conditions, allowing for
zero and negative section numbers. -/
theorem eighth_cap (M : ℕ)
    (count : M ≤ 127 * 2 ^ 119 + 127 * 121 + 241) : M < 2^126 := by
  omega

/-- Integer form of the degree cutoff at the eighth rate. -/
theorem eighth_degree (d : ℕ) (hd : 2236963 ≤ d) :
    2*(32*2^22-1) ≤ 120*d := by
  omega

/-- For four or more pole conjugates, counting ordered pairs in a
single residue class pays the excess above one third of a fibre. -/
theorem branch_excess (x b : ℝ) (hb : b ≤ 1 / 4) :
    (1-b)*(x-1/3) ≤ x*(x-b) := by
  nlinarith [sq_nonneg (x-1/2)]

/-- A centered binary coordinate in a sample of size N has mean
product on distinct pairs at least -2a/N. -/
theorem off_diagonal (N a : ℝ) (k : ℕ) (hN : 2 ≤ N) (ha : 0 ≤ a) :
    -2*(N-1)*a ≤ (k:ℝ)*(k-1)-2*(N-1)*k*a+N*(N-1)*a^2 := by
  cases k with
  | zero =>
    push_cast
    have hn : 0 ≤ N-1 := by linarith
    have hp := mul_nonneg (mul_nonneg (show 0 ≤ N by linarith) hn) (sq_nonneg a)
    nlinarith [mul_nonneg hn ha]
  | succ k =>
    push_cast
    have h := mul_nonneg (show 0 ≤ N-1 by linarith) (sq_nonneg (N*a-k))
    apply le_of_mul_le_mul_left _ (show 0 < N by linarith)
    nlinarith [mul_nonneg (show 0 ≤ N by linarith) (Nat.cast_nonneg (α := ℝ) k),
      sq_nonneg (k:ℝ)]

/-- Completing the square around the common contact frequencies
cancels the individual levels. -/
theorem centered_contact (q s p x y w u c m : ℝ)
    (overlap : 2 * p ≤ q + s)
    (first : 2 * x = q + c - u) (second : 2 * y = s + c - u)
    (norm : w ≤ c - u + m) : p-x-y+w ≤ m := by
  linarith

/-- All positive charges have a common parity, so erasing the last
available bit loses no information. -/
theorem parity_cap (s : Finset (Finset (Fin 120))) (ε : ℤ)
    (parity : ∀ a ∈ s, (a.card : ℤ) % 2 = ε) : s.card ≤ 2^119 := by
  have bound : s.card ≤ ((univ.erase (0 : Fin 120)).powerset).card := by
    refine card_le_card_of_injOn (fun a => a.erase 0) ?_ ?_
    · intro a _
      exact mem_powerset.mpr (erase_subset_erase _ (subset_univ a))
    · intro a ha b hb eq
      change a.erase 0 = b.erase 0 at eq
      have pa := parity a ha
      have pb := parity b hb
      have hc := congrArg Finset.card eq
      by_cases xa : 0 ∈ a
      · by_cases xb : 0 ∈ b
        · rw [← insert_erase xa, ← insert_erase xb, eq]
        · rw [card_erase_of_mem xa, erase_eq_of_notMem xb] at hc
          have := card_pos.mpr (show a.Nonempty from ⟨0, xa⟩)
          omega
      · by_cases xb : 0 ∈ b
        · rw [erase_eq_of_notMem xa, card_erase_of_mem xb] at hc
          have := card_pos.mpr (show b.Nonempty from ⟨0, xb⟩)
          omega
        · rwa [erase_eq_of_notMem xa, erase_eq_of_notMem xb] at eq
  simpa [card_powerset, card_erase_of_mem] using bound

/-- The subsets of the chosen tests assigned to a section of positive level. -/
def charges (s : Finset (Fin 120)) (q : ℤ) : Finset (Finset (Fin 120)) :=
  if 0 < q then powersetCard q.toNat s else ∅

/-- The finite counting step of projective descent. The hypotheses
express the geometry as a signed degree sum, contact multiplicities,
parity, and bounds on the nonpositive levels. -/
theorem signed_subset_bound {ι : Type*} [Fintype ι] (tests : ι → Finset (Fin 120))
    (q : ι → ℤ) (ε : ℤ)
    (parity : ∀ i, q i % 2 = ε)
    (degree : ∑ i, q i ≤ ∑ i, ((tests i).card : ℤ))
    (mult : ∀ a, (univ.filter fun i => a ∈ charges (tests i) (q i)).card ≤ 127)
    (zero : (univ.filter fun i => q i = 0).card ≤ 127)
    (negative : (univ.filter fun i => q i < 0).card ≤ 1)
    (lower : ∀ i, -120 ≤ q i) : Fintype.card ι < 2^126 := by
  classical
  let family := fun i => charges (tests i) (q i)
  have count : ∑ i, (family i).card ≤ 2^119*127 := by
    have co : (univ.biUnion family).card ≤ 2^119 := by
      apply parity_cap _ ε
      intro a ha
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
      by_cases hp : 0 < q i
      · have hs : a ∈ powersetCard (q i).toNat (tests i) := by
          simpa [family, charges, hp] using hi
        rw [(mem_powersetCard.mp hs).2]
        have := parity i
        omega
      · simp [family, charges, hp] at hi
    have swap : ∑ i, (family i).card =
        ∑ a ∈ univ.biUnion family, (univ.filter fun i => a ∈ family i).card := by
      calc
        _ = ∑ i, ∑ a ∈ univ.biUnion family, (if a ∈ family i then 1 else 0 : ℕ) := by
          apply sum_congr rfl
          intro i _
          have eq : (univ.biUnion family).filter (fun a => a ∈ family i) = family i := by
            ext a
            exact mem_filter.trans ⟨fun h => h.2, fun h =>
              ⟨mem_biUnion.mpr ⟨i, mem_univ i, h⟩, h⟩⟩
          rw [← sum_filter, eq]
          simp
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro a _
          rw [← sum_filter]
          simp
    rw [swap]
    calc
      _ ≤ ∑ _a ∈ univ.biUnion family, 127 := by
        apply sum_le_sum
        intro a _
        exact mult a
      _ ≤ _ := by simpa using Nat.mul_le_mul_right 127 co
  have localBound (i : ι) : (1:ℤ)+(tests i).card-q i ≤
      ((family i).card : ℤ) + (if q i = 0 then 121 else 0) +
        (if q i < 0 then 241 else 0) := by
    have card : (tests i).card ≤ 120 := by simpa using card_le_univ (tests i)
    by_cases hp : 0 < q i
    · have h := pay_with_subsets (tests i).card (q i).toNat (by omega)
      simp only [family, charges, hp, ↓reduceIte, card_powersetCard]
      split_ifs <;> omega
    · have := lower i
      split_ifs <;> omega
  have total := sum_le_sum (s := univ) (fun i _ => localBound i)
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← sum_filter, ← sum_filter] at total
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, ← Nat.cast_sum] at total
  rw [← Nat.cast_sum] at degree
  apply eighth_cap
  omega

#print axioms parity_cap
#print axioms signed_subset_bound

#print axioms branch_excess
#print axioms off_diagonal
#print axioms centered_contact
#print axioms rescale_ratio
#print axioms truncate_weights
#print axioms budget_after_truncation
#print axioms negative_size
#print axioms level_zero
#print axioms pay_with_subsets
#print axioms eighth_cap
#print axioms eighth_degree
end ProximityGap.ListProjectiveDescent
