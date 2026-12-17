/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Tactic.IntervalCases

/-!
# Incidence rigidity for the half-rate predecessor

The input consists of finite sets satisfying the incidence, line and
three-support inequalities in the written predecessor argument. No
algebraic geometry or subgroup collision estimate is assumed by the
packing step. See `docs/research/proximity-gap/predecessor-line-packing.md`.
-/

set_option autoImplicit false

namespace ProximityGap.PredecessorLinePacking

open Finset

/-- Number of errors, one below a quarter of the domain length. -/
abbrev e : ℕ := 268435455

/-- One third of the number of errors. -/
abbrev ell : ℕ := 89478485

/-- A line of size at least four must have the smallest possible slack. -/
theorem four_rigid {m r d : ℕ} (hm : m ≤ e + 3) (hr : 3 ≤ r) (hd : 4 ≤ d)
    (hc : d * r ≤ e + r)
    (hload : (e + r) * (ell - 1) ≤ d * e + (m - d) * (r - 3)) :
    r = 3 ∧ ell ≤ d ∧ d ≤ ell + 1 := by
  have h1 := Nat.mul_le_mul_right r hd
  have h2 := Nat.mul_le_mul_right (r - 3) (show m - d ≤ e + 3 by omega)
  simp only [e, ell, Nat.reduceAdd, Nat.reduceSub] at *
  by_cases h13 : 13 ≤ r
  · have := Nat.mul_le_mul_left d h13
    omega
  by_cases h4 : 4 ≤ r
  · have := Nat.mul_le_mul_left d h4
    omega
  have := Nat.mul_le_mul_left d hr
  omega

/-- In the remainder, a pair overlapping in a third forces a large line. -/
theorem remainder_large {m r d : ℕ} (hm : m ≤ 2 * ell + 3) (hr : r ≤ 2 * ell)
    (hload : (e + r) * (ell - 1) ≤ d * e + (m - d) * (r - 3)) : 4 ≤ d := by
  have := Nat.mul_le_mul_right (r - 3) (show m - d ≤ 2 * ell + 3 by omega)
  simp only [e, ell, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul] at *
  omega

variable {ι X : Type*} [DecidableEq ι] [DecidableEq X]

/-- Labels whose entire support belongs to the union of an anchor pair. -/
def block (I : Finset ι) (D : ι → Finset X) (U : Finset X) : Finset ι :=
  I.filter fun i => D i ⊆ U

/-- The uniform error sizes, site lower bounds and line inequalities. -/
structure Family (I : Finset ι) (D : ι → Finset X) (h : ℕ) : Prop where
  size : ∀ i ∈ I, (D i).card = e
  freq : ∀ i ∈ I, ∀ x ∈ D i, h ≤ (I.filter fun j => x ∈ D j).card
  line : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    let U := D i ∪ D j
    ∃ r : ℕ, 3 ≤ r ∧ U.card = e + r ∧ (block I D U).card * r ≤ e + r ∧
      ∀ k ∈ I, k ∉ block I D U → (D k ∩ U).card ≤ r - 3

variable {I J : Finset ι} {D : ι → Finset X} {h : ℕ}

omit [DecidableEq ι] in
/-- Count incidences with a test set of active sites in two orders. -/
theorem Family.load (H : Family I D h) (U : Finset X)
    (hu : ∀ x ∈ U, ∃ i ∈ I, x ∈ D i) :
    U.card * h ≤ ∑ i ∈ I, (D i ∩ U).card := by
  calc
    U.card * h = ∑ _x ∈ U, h := by simp
    _ ≤ ∑ x ∈ U, (I.filter fun i => x ∈ D i).card := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨i, hi, hxi⟩ := hu x hx
      exact H.freq i hi x hxi
    _ = ∑ i ∈ I, (D i ∩ U).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← card_filter, filter_mem_eq_inter, inter_comm]

/-- Upper and lower loads on the union of an anchor pair. -/
theorem Family.pair (H : Family I D h) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hne : i ≠ j) :
    let U := D i ∪ D j
    let d := (block I D U).card
    ∃ r : ℕ, 3 ≤ r ∧ U.card = e + r ∧ d * r ≤ e + r ∧
      (e + r) * h ≤ d * e + (I.card - d) * (r - 3) ∧
      ∀ k ∈ I, k ∉ block I D U → (D k ∩ U).card ≤ r - 3 := by
  let U := D i ∪ D j
  let B := block I D U
  obtain ⟨r, hr, hu, hc, hout⟩ := H.line i hi j hj hne
  refine ⟨r, hr, hu, hc, ?_, hout⟩
  have hsub : B ⊆ I := filter_subset _ _
  have hactive : ∀ x ∈ U, ∃ a ∈ I, x ∈ D a := by
    intro x hx
    rcases mem_union.mp hx with hxi | hxj
    · exact ⟨i, hi, hxi⟩
    · exact ⟨j, hj, hxj⟩
  rw [← hu]
  apply (H.load U hactive).trans
  have hB : (∑ k ∈ B, (D k ∩ U).card) ≤ B.card * e := by
    change _ ≤ B.card • e
    rw [← sum_const]
    exact sum_le_sum fun k hk => (card_le_card inter_subset_left).trans (H.size k (hsub hk)).le
  have hJ : (∑ k ∈ I \ B, (D k ∩ U).card) ≤ (I.card - B.card) * (r - 3) := by
    rw [← card_sdiff_of_subset hsub]
    change _ ≤ (I \ B).card • (r-3)
    rw [← sum_const]
    exact sum_le_sum fun k hk => hout k (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2
  rw [← sum_sdiff hsub, add_comm]
  exact Nat.add_le_add hB hJ

/-- A line with smallest slack uses every incidence on its sites. -/
structure Tight (I : Finset ι) (D : ι → Finset X) (U : Finset X) : Prop where
  card : U.card = e + 3
  lower : ell ≤ (block I D U).card
  upper : (block I D U).card ≤ ell + 1
  separated : ∀ k ∈ I, k ∉ block I D U → Disjoint (D k) U

/-- A line of four or more labels is isolated from all remaining supports. -/
theorem Family.tight (H : Family I D h) (hm : I.card ≤ e + 3) (hf : ell - 1 ≤ h)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hd : 4 ≤ (block I D (D i ∪ D j)).card) : Tight I D (D i ∪ D j) := by
  obtain ⟨r, hr, hu, hc, hrow, hout⟩ := H.pair hi hj hne
  obtain ⟨rfl, hlo, hhi⟩ := four_rigid hm hr hd hc ((Nat.mul_le_mul_left _ hf).trans hrow)
  refine ⟨hu, hlo, hhi, ?_⟩
  intro k hk hk'
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  exact Nat.eq_zero_of_le_zero (hout k hk hk')

omit [DecidableEq ι] in
/-- The outside supports retain the frequency floor and all line inequalities. -/
theorem Family.restrict (H : Family I D h) (hsub : J ⊆ I)
    (sep : ∀ i ∈ J, ∀ k ∈ I, k ∉ J → Disjoint (D i) (D k)) : Family J D h := by
  refine ⟨fun i hi => H.size i (hsub hi), ?_, ?_⟩
  · intro i hi x hx
    apply (H.freq i (hsub hi) x hx).trans
    apply card_le_card
    intro k hk
    obtain ⟨hk, hxk⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨?_, hxk⟩
    exact by_contra fun hn => disjoint_left.mp (sep i hi k hk hn) hx hxk
  · intro i hi j hj hij
    obtain ⟨r, hr, hu, hc, hout⟩ := H.line i (hsub hi) j (hsub hj) hij
    refine ⟨r, hr, hu, ?_, ?_⟩
    · exact (Nat.mul_le_mul_right r (card_le_card (filter_subset_filter _ hsub))).trans hc
    · intro k hk hn
      apply hout k (hsub hk)
      exact fun hmem => hn (mem_filter.mpr ⟨hk, (mem_filter.mp hmem).2⟩)

/-- In a small remainder some two supports overlap in at least one third. -/
theorem Family.dense_pair (H : Family I D h) (hf : ell - 1 ≤ h)
    (hn : I.Nonempty) (hm : I.card ≤ 2 * ell + 3) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ (D i ∪ D j).card ≤ e + 2 * ell := by
  obtain ⟨i, hi⟩ := hn
  refine ⟨i, hi, ?_⟩
  by_contra! hbad
  have lower := H.load (D i) (fun x hx => ⟨i, hi, hx⟩)
  rw [H.size i hi] at lower
  have upper : (∑ j ∈ I, (D j ∩ D i).card) ≤ I.card * ell + e := by
    calc
      _ ≤ ∑ j ∈ I, (ell + if i = j then e else 0) := by
        refine sum_le_sum fun j hj => ?_
        by_cases heq : i = j
        · subst j
          simp [H.size i hi]
        simp only [heq, ↓reduceIte, add_zero]
        have he := card_union_add_card_inter (D i) (D j)
        rw [H.size i hi, H.size j hj, inter_comm] at he
        have := hbad j hj heq
        have : e = 3 * ell := by decide
        omega
      _ = _ := by simp [sum_add_distrib, hi]
  have := lower.trans upper
  simp only [ell, e, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at *
  omega

/-- Four labels on one line force a second disjoint line of the same slack. -/
theorem Family.two_tight (H : Family I D h) (hm : I.card ≤ e + 3)
    (hmin : e + 2 ≤ I.card) (hf : ell - 1 ≤ h)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hd : 4 ≤ (block I D (D i ∪ D j)).card) :
    let U := D i ∪ D j
    Tight I D U ∧ ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧
      Disjoint (D a ∪ D b) U ∧ Tight I D (D a ∪ D b) := by
  let U := D i ∪ D j
  have T : Tight I D U := H.tight hm hf hi hj hne hd
  refine ⟨T, ?_⟩
  let J := I \ block I D U
  have sub : J ⊆ I := sdiff_subset
  have hcard : J.card = I.card - (block I D U).card := card_sdiff_of_subset (filter_subset _ _)
  have hlo := T.lower
  have hhi := T.upper
  have hJ : J.card ≤ 2 * ell + 3 := by
    have : e = 3 * ell := by decide
    omega
  have hn : J.Nonempty := by
    rw [← card_pos]
    have : e = 3 * ell := by decide
    omega
  have hjU : ∀ k ∈ J, Disjoint (D k) U := fun k hk =>
    T.separated k (sub hk) (mem_sdiff.mp hk).2
  have HJ : Family J D h := by
    apply H.restrict sub
    intro k hk a ha hna
    have hab : a ∈ block I D U := by
      by_contra hn'
      exact hna (mem_sdiff.mpr ⟨ha, hn'⟩)
    exact (hjU k hk).mono_right (mem_filter.mp hab).2
  obtain ⟨a, ha, b, hb, hab, hcap⟩ := HJ.dense_pair hf hn hJ
  obtain ⟨r, hr, hu, _, hload, _⟩ := HJ.pair ha hb hab
  have hsmall : r ≤ 2 * ell := by omega
  have hlarge := remainder_large hJ hsmall ((Nat.mul_le_mul_left _ hf).trans hload)
  have hglob : 4 ≤ (block I D (D a ∪ D b)).card :=
    hlarge.trans (card_le_card (filter_subset_filter _ sub))
  exact ⟨a, sub ha, b, sub hb, hab, disjoint_union_left.mpr ⟨hjU a ha, hjU b hb⟩,
    H.tight hm hf (sub ha) (sub hb) hab hglob⟩

/-- In the saturated case every line of fewer than four has exactly two labels
at most, and its pair has an additional unit of slack over a half. -/
theorem saturated_pair {d r : ℕ} (hsmall : d ≤ 3) (hr : 3 ≤ r) (hc : d * r ≤ e + r)
    (hload : (e + r) * ell ≤ d * e + (e + 3 - d) * (r - 3)) :
    d ≤ 2 ∧ 134217729 ≤ r := by
  simp only [e, ell, Nat.reduceAdd] at *
  interval_cases d <;> simp only [Nat.reduceSub, Nat.reduceMul, zero_mul, one_mul] at * <;> omega

/-- At the lower population a line of size three has just one or three
sites common to its three members. -/
theorem triple_slack {r : ℕ} (hr : 3 ≤ r) (hc : 3 * r ≤ e + r)
    (hload : (e + r) * (ell - 1) ≤ 3 * e + (e + 2 - 3) * (r - 3)) :
    r = 134217726 ∨ r = 134217727 := by
  simp only [e, ell, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] at *
  omega

/-- The two-label case at the lower population. -/
theorem ordinary_pair {r : ℕ} (hr : 3 ≤ r)
    (hload : (e + r) * (ell - 1) ≤ 2 * e + (e + 2 - 2) * (r - 3)) :
    134217727 ≤ r := by
  simp only [e, ell, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] at *
  omega

/-- The total unused incidence budget of a three-label line is tiny.
Here `deficit` can include both load above the site floor and misses
relative to the upper bound on each outside intersection. -/
theorem triple_deficit {r deficit : ℕ} (hr : 3 ≤ r) (hc : 3 * r ≤ e + r)
    (hload : (e + r) * (ell - 1) + deficit = 3 * e + (e + 2 - 3) * (r - 3)) :
    (r = 134217726 ∧ deficit = 3) ∨
    (r = 134217727 ∧ deficit = 178956973) := by
  have := triple_slack hr hc (by omega)
  simp only [e, ell, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] at *
  omega

#print axioms four_rigid
#print axioms remainder_large
#print axioms Family.load
#print axioms Family.pair
#print axioms Family.tight
#print axioms Family.restrict
#print axioms Family.dense_pair
#print axioms Family.two_tight
#print axioms saturated_pair
#print axioms triple_slack
#print axioms ordinary_pair
#print axioms triple_deficit

end ProximityGap.PredecessorLinePacking
