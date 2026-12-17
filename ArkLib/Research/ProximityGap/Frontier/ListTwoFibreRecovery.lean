/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Two fibres suffice to compare three candidate exchanges

The first interpolation forces a relation after clearing every error.
A common factor can then be cancelled. At sites erased in only one
coordinate the relation repairs that coordinate. The second interpolation
forces a contradiction if all three locator ratios are distinct.
The reduction of the physical data to the polynomial hypotheses and the
finite ratio counts are in the accompanying research note.
-/

set_option autoImplicit false
namespace ProximityGap.ListTwoFibreRecovery
open Polynomial Finset

section Interpolation
variable {K : Type*} [Field K]

/-- A plane through the two known directions (1,1,1) and (a,b,c). -/
def plane (a b c r s t : K) : K := (b-c)*r + (c-a)*s + (a-b)*t

/-- Both lines are in the same plane. -/
theorem two_lines (a b c r : K) :
    plane a b c r r r = 0 ∧ plane a b c (a*r) (b*r) (c*r) = 0 := by
  unfold plane
  constructor <;> ring

/-- Vanishing on two fibres of the relation for the fully cleared
triple implies vanishing identically for the smaller triple. -/
theorem first_pass (a b c : K) (R S T D : K[X]) (sites : Finset K)
    (hD : D ≠ 0)
    (hr : (D * R).natDegree < sites.card)
    (hs : (D * S).natDegree < sites.card)
    (ht : (D * T).natDegree < sites.card)
    (agree : ∀ x ∈ sites,
      plane a b c ((D * R).eval x) ((D * S).eval x) ((D * T).eval x) = 0) :
    ∀ x : K, plane a b c (R.eval x) (S.eval x) (T.eval x) = 0 := by
  let P := C (b-c)*(D*R) + C (c-a)*(D*S) + C (a-b)*(D*T)
  have deg : P.natDegree < sites.card := by
    dsimp only [P]
    apply (natDegree_add_le ..).trans_lt
    refine max_lt ((natDegree_add_le ..).trans_lt (max_lt ?_ ?_)) ?_
    · exact (natDegree_C_mul_le _ _).trans_lt hr
    · exact (natDegree_C_mul_le _ _).trans_lt hs
    · exact (natDegree_C_mul_le _ _).trans_lt ht
  have vanish : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P sites (by
    intro x hx
    simpa [P, plane] using agree x hx) deg
  have cancel : D * (C (b-c)*R + C (c-a)*S + C (a-b)*T) = 0 := by
    rw [← vanish]
    dsimp only [P]
    ring
  have poly := (mul_eq_zero.mp cancel).resolve_left hD
  intro x
  simpa [plane] using congrArg (Polynomial.eval x) poly

/-- If any two coordinates agree with the proposed value in the plane,
the remaining coordinate is forced. -/
theorem recover (a b c r s t u v w : K) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (given : plane a b c r s t = 0) (target : plane a b c u v w = 0)
    (two : (r = u ∧ s = v) ∨ (s = v ∧ t = w) ∨ (t = w ∧ r = u)) :
    r = u ∧ s = v ∧ t = w := by
  unfold plane at given target
  rcases two with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h : (a-b)*(t-w) = 0 := by linear_combination given - target
    exact ⟨rfl,rfl,sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab))⟩
  · have h : (b-c)*(r-u) = 0 := by linear_combination given - target
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hbc)),rfl,rfl⟩
  · have h : (c-a)*(s-v) = 0 := by linear_combination given - target
    exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hca)),rfl⟩

/-- Once the common factor is removed, interpolation on each fibre
separately rules out a nonzero triple. -/
theorem second_pass (a b : K) (R S : K[X]) (left right : Finset K) (hab : a ≠ b)
    (rl : R.natDegree < left.card) (sl : S.natDegree < left.card)
    (rr : R.natDegree < right.card)
    (l : ∀ x ∈ left, R.eval x = S.eval x)
    (r : ∀ x ∈ right, b * R.eval x = a * S.eval x) : R = 0 := by
  have eq : R-S = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ left (by
    intro x hx
    simp [l x hx]) ((natDegree_sub_le ..).trans_lt (max_lt rl sl))
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R right _ rr
  intro x hx
  have hh := r x hx
  rw [← sub_eq_zero.mp eq] at hh
  have prod : (a-b) * R.eval x = 0 := by rw [sub_mul, hh, sub_self]
  exact (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hab)

end Interpolation

/-- Each retained error outside the original set costs two of the
three competing error allowances. -/
theorem twice {ι : Type*} [DecidableEq ι] (x y z : Finset ι) :
    2 * ((x ∩ y) ∪ (y ∩ z) ∪ (z ∩ x)).card ≤ x.card + y.card + z.card := by
  let s := x ∪ y ∪ z
  let u := x ∩ y ∪ y ∩ z ∪ z ∩ x
  have subx : x ⊆ s := by dsimp only [s]; grind
  have suby : y ⊆ s := by dsimp only [s]; grind
  have subz : z ⊆ s := by dsimp only [s]; grind
  have subu : u ⊆ s := by dsimp only [s, u]; grind
  have count (t : Finset ι) (h : t ⊆ s) : t.card = ∑ i ∈ s, if i ∈ t then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter,
      inter_eq_right.mpr h]
  change 2 * u.card ≤ _
  rw [count u subu, count x subx, count y suby, count z subz, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> by_cases hz : i ∈ z <;>
    simp [u,hx,hy,hz]

/-- The two degree budgets for three helpers and one starting message. -/
theorem degrees (h d first last : ℕ) (pos : 0 < h) (limit : 5 * d ≤ 2 * h)
    (hf : first ≤ 4 * d) (hl : 2 * last ≤ 5 * d) : first < 2*h ∧ last ≤ h := by omega

/-- Population bound after the cubic-ratio pair charge.
The first hypothesis is the core second moment and the second counts
the three gained pairs per directed neighbour. -/
theorem population (m pairs : ℚ) (hm : 0 ≤ m)
    (inc : (6545 * m) ^ 2 ≤ 58244594029230756747090036884923424763000 * (6545 * m + pairs))
    (charge : 3 * pairs ≤ 315372 * m) :
    1000*m < 986*154095187621958656428822154526901524485 := by
  rcases eq_or_lt_of_le hm with h|h
  · rw [← h]; norm_num
  apply lt_of_mul_lt_mul_right _ h.le
  nlinarith

/-- Points missed by all but at most one helper. Multiplicity is
essential here, since the exceptional sets may overlap arbitrarily. -/
theorem popular {ι α : Type*} [DecidableEq α] (s : Finset ι) (bad : ι → Finset α)
    (u : Finset α) (k d : ℕ) (cost : ∀ i ∈ s, (bad i).card ≤ d)
    (many : ∀ x ∈ u, k ≤ ∑ i ∈ s, if x ∈ bad i then (1 : ℕ) else 0) :
    k*u.card ≤ s.card*d := by
  calc
    _ = ∑ _x ∈ u, k := by simp [mul_comm]
    _ ≤ ∑ x ∈ u, ∑ i ∈ s, if x ∈ bad i then (1 : ℕ) else 0 := sum_le_sum many
    _ = ∑ i ∈ s, ∑ x ∈ u, if x ∈ bad i then (1 : ℕ) else 0 := sum_comm
    _ ≤ ∑ _i ∈ s, d := by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter]
      exact (card_le_card inter_subset_right).trans (cost i hi)
    _ = _ := by simp

/-- The second degree bound for an arbitrary number k+1 of helpers. -/
theorem many_degrees (k h d count : ℕ) (hk : 0 < k)
    (limit : (2 * k + 1) * d ≤ k * h) (inc : k * count ≤ (k + 1) * d) :
    d+count ≤ h := by
  apply Nat.le_of_mul_le_mul_left _ hk
  nlinarith

/-- The five-bucket charge includes a global correction for the 33-subsets.
Here m and pairs are actual counts and the inequality is strict. -/
theorem five_buckets (m pairs : ℚ)
    (inc : (6545 * m) ^ 2 ≤ 58244594029230756747090036884923424763000 * (6545 * m + pairs))
    (charge : 3 * pairs ≤ 260700 * m + 43738 * 154095187621958656428822154526901524485) :
    1000*m < 959*154095187621958656428822154526901524485 := by
  by_contra! h
  nlinarith [sq_nonneg (1000*m-959*154095187621958656428822154526901524485)]

#print axioms popular
#print axioms many_degrees
#print axioms five_buckets
#print axioms two_lines
#print axioms first_pass
#print axioms recover
#print axioms second_pass
#print axioms twice
#print axioms degrees
#print axioms population

end ProximityGap.ListTwoFibreRecovery
