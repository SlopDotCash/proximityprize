/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-! # Unique nonzero differences in a high-agreement list

The alphabet may itself be a space of interleaved symbols. Only the
agreement bound between distinct words and injectivity of doubling are
needed. The threshold for a list with pairwise agreement at most k
on n sites is 3a > n + 2k.
-/
set_option autoImplicit false

namespace ProximityGap.ListSidon
open Finset

variable {X G : Type*} [Fintype X] [AddCommGroup G] [DecidableEq G]

private def hit (a b : G) : ℕ := if a = b then 1 else 0

/-- Number of sites with equal symbols, including all interleavings. -/
def agreements (a b : X → G) : ℕ := ∑ i, hit (a i) (b i)

private theorem localFour (a b c d u : G) (h : a + d = b + c) :
    3 * (hit a u + hit b u + hit c u + hit d u) ≤
      4 + 2 * (hit a b + hit a c + hit a d + hit b c) := by
  have ab : a = b ↔ c = d := by
    constructor
    · intro e
      rw [e] at h
      exact (add_left_cancel h).symm
    · intro e
      rw [e] at h
      exact add_right_cancel h
  have ac : a = c ↔ b = d := by
    rw [add_comm b c] at h
    constructor
    · intro e
      rw [e] at h
      exact (add_left_cancel h).symm
    · intro e
      rw [e] at h
      exact add_right_cancel h
  unfold hit
  grind

private theorem localThree (a b c u : G) (h : a + a = b + c)
    (inj : Function.Injective (fun x : G => x + x)) :
    hit a u + hit b u + hit c u ≤ 1 + 2 * hit a b := by
  have ac (e : a = c) : a = b := by rw [← e] at h; exact add_right_cancel h
  have bc (e : b = c) : a = b := by rw [← e] at h; exact inj h
  unfold hit
  grind

private theorem midpoint {a b c u : X → G} (h : a + a = b + c)
    (inj : Function.Injective (fun x : G => x + x)) :
    agreements a u + agreements b u + agreements c u ≤
      Fintype.card X + 2 * agreements a b := by
  have h' := sum_le_sum (s := (univ : Finset X)) fun i _ =>
    localThree (a i) (b i) (c i) (u i) (congrFun h i) inj
  simpa only [agreements, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, Nat.cast_id, mul_one] using h'

private theorem four {a b c d u : X → G} (h : a + d = b + c) :
    3 * (agreements a u + agreements b u + agreements c u + agreements d u) ≤
      4 * Fintype.card X +
        2 * (agreements a b + agreements a c + agreements a d + agreements b c) := by
  have h' := sum_le_sum (s := (univ : Finset X)) fun i _ =>
    localFour (a i) (b i) (c i) (d i) (u i) (congrFun h i)
  simpa only [agreements, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, Nat.cast_id, mul_comm (Fintype.card X) 4] using h'

/-- Equal pair sums in the list differ by at most a swap. -/
theorem sidon (L : Set (X → G)) (u : X → G) {k t : ℕ}
    (inj : Function.Injective (fun x : G => x + x))
    (dist : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → agreements a b ≤ k)
    (score : ∀ a ∈ L, t ≤ agreements a u)
    (gap : Fintype.card X + 2*k < 3*t)
    {a b c d : X → G} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (eq : a + d = b + c) : a = b ∨ a = c := by
  by_contra! ne
  have sa := score a ha
  have sb := score b hb
  have sc := score c hc
  have sd := score d hd
  have ab := dist a ha b hb ne.1
  have ac := dist a ha c hc ne.2
  by_cases ad : a = d
  · rw [← ad] at eq
    have mid := midpoint (u := u) eq inj
    omega
  by_cases bc : b = c
  · rw [← bc] at eq
    have mid := midpoint (u := u) eq.symm inj
    have ba := dist b hb a ha ne.1.symm
    omega
  have total := four (u := u) eq
  have adist := dist a ha d hd ad
  have bdist := dist b hb c hc bc
  omega

omit [AddCommGroup G] in
/-- Agreement is the cardinality of the set of matching sites. -/
theorem agreements_eq (a b : X → G) :
    agreements a b = (univ.filter fun i => a i = b i).card := by
  simp only [agreements, hit, card_filter]

open Polynomial
variable {K W : Type*} [Field K] [DecidableEq K] [Fintype W]

/-- Words on an injective grid from a degree-bounded polynomial in
each coordinate, agreeing with all coordinates at t or more sites. -/
def evalList (D : X ↪ K) (k : ℕ) (u : X → W → K) (t : ℕ) : Set (X → W → K) :=
  {f | t ≤ agreements f u ∧ ∃ P : W → K[X],
    (∀ w, (P w).natDegree < k) ∧ ∀ i w, f i w = (P w).eval (D i)}

/-- A single distinct coordinate suffices to bound joint agreements. -/
theorem evalList_dist {D : X ↪ K} {k t : ℕ} {u : X → W → K}
    {a b : X → W → K} (ha : a ∈ evalList D k u t) (hb : b ∈ evalList D k u t)
    (hne : a ≠ b) : agreements a b < k := by
  obtain ⟨_, P, dp, ep⟩ := ha
  obtain ⟨_, Q, dq, eq⟩ := hb
  have diff : P ≠ Q := by
    rintro rfl
    exact hne (by funext i w; rw [ep, eq])
  obtain ⟨w, hw⟩ := Function.ne_iff.mp diff
  have nz := sub_ne_zero.mpr hw
  have deg : (P w - Q w).natDegree < k :=
    natDegree_sub_le _ _ |>.trans_lt (max_lt (dp w) (dq w))
  rw [agreements_eq, ← card_map (f := D)]
  refine lt_of_le_of_lt (card_le_degree_of_subset_roots (p := P w - Q w) ?_) deg
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
  have e := congrFun (mem_filter.mp hi).2 w
  rw [ep, eq] at e
  exact (mem_roots nz).mpr (by rw [IsRoot, eval_sub, sub_eq_zero, e])

/-- A nonzero difference determines the ordered pair of interleaved
Reed–Solomon words whenever 3t > n + 2(k-1), in odd characteristic. -/
theorem evalList_unique {D : X ↪ K} {k t : ℕ} {u : X → W → K}
    (odd : (2 : K) ≠ 0) (gap : Fintype.card X + 2 * (k-1) < 3*t)
    {a b c d : X → W → K} (ha : a ∈ evalList D k u t) (hb : b ∈ evalList D k u t)
    (hc : c ∈ evalList D k u t) (hd : d ∈ evalList D k u t)
    (nonzero : a ≠ b) (eq : a - b = c - d) : a = c ∧ b = d := by
  have inj : Function.Injective (fun x : W → K => x + x) := by
    intro x y e
    funext w
    apply mul_left_cancel₀ odd
    rw [two_mul, two_mul]
    exact congrFun e w
  have sep : ∀ f ∈ evalList D k u t, ∀ g ∈ evalList D k u t, f ≠ g →
      agreements f g ≤ k-1 := by
    intro f hf g hg ne
    have := evalList_dist hf hg ne
    omega
  have sum : a + d = b + c := by
    rw [add_comm b c]
    exact sub_eq_sub_iff_add_eq_add.mp eq
  have ac := (sidon (evalList D k u t) u inj sep (fun _ h => h.1) gap
    ha hb hc hd sum).resolve_left nonzero
  subst c
  exact ⟨rfl, sub_right_injective eq⟩

/-- The half-rate list at the coupled boundary threshold satisfies the
unique-difference condition with room to spare. -/
theorem half_rate_unique {D : X ↪ K} {t : ℕ} {u : X → W → K}
    (odd : (2 : K) ≠ 0) (size : Fintype.card X = 2^30) (hits : 722283000 ≤ t)
    {a b c d : X → W → K}
    (ha : a ∈ evalList D (2^29) u t) (hb : b ∈ evalList D (2^29) u t)
    (hc : c ∈ evalList D (2^29) u t) (hd : d ∈ evalList D (2^29) u t)
    (nonzero : a ≠ b) (eq : a - b = c - d) : a = c ∧ b = d := by
  exact evalList_unique odd (by rw [size]; omega) ha hb hc hd nonzero eq

/-- If different translates of a common palette contribute members of
the list, no two translates can contribute the same ordered pair of
distinct palette elements. This charges even two-member classes. -/
theorem evalList_palette {C : Type*} [Fintype C]
    {D : X ↪ K} {k t : ℕ} {u : X → W → K}
    (odd : (2 : K) ≠ 0) (gap : Fintype.card X + 2 * (k-1) < 3*t)
    (base : C ↪ (X → W → K)) (P : Finset (X → W → K))
    (S : C → Finset (X → W → K)) (sub : ∀ i, S i ⊆ P)
    (inside : ∀ i, ∀ a ∈ S i, base i + a ∈ evalList D k u t) :
    ∑ i, (S i).card * ((S i).card - 1) ≤ P.card * (P.card - 1) := by
  have dis : (↑(univ : Finset C) : Set C).PairwiseDisjoint (fun i => (S i).offDiag) := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨hi, hi', ne⟩ := mem_offDiag.mp hz
    obtain ⟨hj, hj', _⟩ := mem_offDiag.mp hw
    have eq : base i + z.1 - (base i + z.2) = base j + z.1 - (base j + z.2) := by
      rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    have pair := evalList_unique odd gap (inside i _ hi) (inside i _ hi')
      (inside j _ hj) (inside j _ hj') (fun e => ne (add_left_cancel e)) eq
    exact hne (base.injective (add_right_cancel pair.1))
  have cover : (univ.biUnion fun i => (S i).offDiag) ⊆ P.offDiag := by
    intro z hz
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz
    obtain ⟨ha, hb, ne⟩ := mem_offDiag.mp hi
    exact mem_offDiag.mpr ⟨sub i ha, sub i hb, ne⟩
  have bound := card_le_card cover
  rw [card_biUnion dis] at bound
  simpa only [offDiag_card, Nat.mul_sub, Nat.mul_one] using bound

#print axioms evalList_palette

#print axioms half_rate_unique
#print axioms evalList_unique

#print axioms sidon
end ProximityGap.ListSidon
