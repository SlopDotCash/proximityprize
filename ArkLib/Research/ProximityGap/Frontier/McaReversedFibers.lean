/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.Polynomial.FiniteDomainQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reversing sites and labels in a saturated predecessor family

The input is a polynomial moment description in the reverse direction. Its construction
from a unit on the locator divisor is in the accompanying mathematical note.
-/

namespace ProximityGap.McaReversedFibers

open Finset Polynomial

variable {F : Type*} [Field F] [DecidableEq F] {l : ℕ}

/-- Test polynomials of degree below twice the neighborhood size yield cubics
whose values are weighted sums over the neighboring labels. -/
structure Moments (l : ℕ) (S : Finset F) (H : F → Finset F) where
  weight : F → F → F
  nonzero : ∀ x ∈ S, ∀ t ∈ H x, weight x t ≠ 0
  cubic : F[X] → F[X]
  deg : ∀ p : F[X], p.natDegree < 2 * l → (cubic p).natDegree ≤ 3
  value : ∀ p : F[X], p.natDegree < 2 * l → ∀ x ∈ S,
    (cubic p).eval x = ∑ t ∈ H x, weight x t * p.eval t

variable {S U : Finset F} {H : F → Finset F}

omit [DecidableEq F] in
private theorem at_most_three {Z : Finset F} {p : F[X]} {x : F} (hp : p.eval x ≠ 0)
    (hd : p.natDegree ≤ 3) (hz : ∀ x ∈ Z, p.eval x = 0) : Z.card ≤ 3 := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  apply le_trans _ hd
  refine card_le_degree_of_subset_roots ?_
  exact fun x hx => (mem_roots hp0).mpr (hz x hx)

omit [DecidableEq F] in
private theorem node_zero {t : F} (ht : t ∈ U) :
    (Lagrange.nodal U id).eval t = 0 :=
  Lagrange.eval_nodal_at_node (v := id) ht

omit [DecidableEq F] in
/-- A test vanishing on every neighbor has zero response. -/
theorem vanishes (M : Moments l S H) (hu : U.card < 2 * l)
    {x : F} (hx : x ∈ S) (hs : H x ⊆ U) :
    (M.cubic (Lagrange.nodal U id)).eval x = 0 := by
  rw [M.value _ (by simpa using hu) x hx]
  exact sum_eq_zero (fun t ht => by rw [node_zero (hs ht), mul_zero])

/-- Isolate the original weight at a single neighbor by erasing one factor. -/
theorem isolate (M : Moments l S H) (hu : U.card ≤ 2 * l)
    {x t : F} (hx : x ∈ S) (hs : H x ⊆ U) (ht : t ∈ H x) :
    (M.cubic (Lagrange.nodal (U.erase t) id)).eval x =
      M.weight x t * (Lagrange.nodal (U.erase t) id).eval t ∧
    (M.cubic (Lagrange.nodal (U.erase t) id)).eval x ≠ 0 := by
  have ed : (Lagrange.nodal (U.erase t) id).natDegree < 2 * l := by
    rw [Lagrange.natDegree_nodal]
    exact lt_of_lt_of_le (card_erase_lt_of_mem (hs ht)) hu
  have hn : (Lagrange.nodal (U.erase t) id).eval t ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (fun _ h => (mem_erase.mp h).1.symm)
  rw [M.value _ ed x hx, sum_eq_single_of_mem t ht]
  · exact ⟨rfl, mul_ne_zero (M.nonzero x hx t ht) hn⟩
  · intro y hy hne
    rw [node_zero (mem_erase.mpr ⟨hne, hs hy⟩), mul_zero]

/-- After four sites have all their labels in U, a site using a new
label must bring the union past the moment dimension. -/
theorem outsider (M : Moments l S H) {T : Finset F} (ht : T ⊆ S)
    (hfour : 4 ≤ T.card) (hin : ∀ y ∈ T, H y ⊆ U)
    {x : F} (hx : x ∈ S) (hout : ¬ H x ⊆ U) :
    2 * l < (U ∪ H x).card := by
  by_contra! hu
  obtain ⟨t, htx, htu⟩ := not_subset.mp hout
  have ht' : t ∈ U ∪ H x := mem_union_right _ htx
  have hd := lt_of_lt_of_le (card_erase_lt_of_mem ht') hu
  have hn := (isolate M hu hx subset_union_right htx).2
  have h3 := at_most_three (Z := T) hn (M.deg _ (by simpa using hd))
    (fun y hy => vanishes M hd (ht hy) (fun z hz =>
      mem_erase.mpr ⟨fun h => htu (h ▸ hin y hy hz), mem_union_left _ (hin y hy hz)⟩))
  omega

/-- If the contained sites use all of U, a label of U can be absent
at most three times there. This also excludes four identical neighborhoods
when coupled with an outsider having at most l labels. -/
theorem omissions (M : Moments l S H) {T : Finset F} (ht : T ⊆ S)
    (hu : U.card ≤ 2 * l) (hin : ∀ y ∈ T, H y ⊆ U)
    (cover : ∀ t ∈ U, ∃ y ∈ T, t ∈ H y) (t : F) (htu : t ∈ U) :
    (T.filter fun x => t ∉ H x).card ≤ 3 := by
  obtain ⟨x, hx, htx⟩ := cover t htu
  have hd := lt_of_lt_of_le (card_erase_lt_of_mem htu) hu
  have hn := (isolate M hu (ht hx) (hin x hx) htx).2
  apply at_most_three hn (M.deg _ (by simpa using hd))
  intro y hy
  obtain ⟨hyt, hny⟩ := mem_filter.mp hy
  apply vanishes M hd (ht hyt)
  exact fun z hz => mem_erase.mpr ⟨fun h => hny (h ▸ hz), hin y hyt hz⟩

/-- At full load the cubic count factors, leaving the two possibilities
a single extra label or at least half a neighborhood of extra labels. -/
theorem reverse_gap {a c : ℕ} (ha : 1 ≤ a) (hal : a ≤ l) (hc : c ≤ 9 * (l + 1))
    (miss : c * a ≤ 3 * (l + a))
    (load : 3 * l * (l + a) ≤ c * l + (9 * (l + 1) - c) * (a - 1)) :
    a = 1 ∨ l ≤ 2 * a := by
  by_contra! hn
  have h₁ := Nat.mul_le_mul_right a load
  have h₂ := Nat.mul_le_mul_right (l + 1 - a) miss
  have hd := Nat.sub_add_cancel (show a ≤ l + 1 by omega)
  have he := Nat.sub_add_cancel hc
  have hf := Nat.sub_add_cancel ha
  have h₃ : (a - 1) * ((l + 1) * l) ≤ (a - 1) * ((l + 1) * (2 * a)) := by
    nlinarith only [h₁, h₂, congrArg (fun t => c * a * t) hd,
      congrArg (fun t => 3 * (l + a) * t) hd, congrArg (fun t => t * (a - 1) * a) he,
      congrArg (fun t => c * t * a) hf, congrArg (fun t => (l + 1) * (l + a) * t) hf]
  exact (not_lt_of_ge h₃) (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left hn.2 (by omega)) (by omega))

omit [Field F] in
/-- Strict pairwise overlap gives a label seen by the first class alone. -/
theorem private_label (A B C : Finset F)
    (hb : 2 * (A ∩ B).card < A.card) (hc : 2 * (A ∩ C).card < A.card) :
    ∃ t ∈ A, t ∉ B ∧ t ∉ C := by
  by_contra! h
  have hs : A ⊆ (A ∩ B) ∪ (A ∩ C) := by
    intro t ht
    by_cases htb : t ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨ht, htb⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨ht, h t ht htb⟩)
  have hle := (card_le_card hs).trans (card_union_le _ _)
  omega

/-- The two cubics vanish on their respective classes and have a constant
nonzero ratio on the third class. In the three-site case these are scalar
multiples of the monic cubic vanishers. -/
theorem shared_pencil (M : Moments l S H) (A B D : Finset F)
    (I J K : Finset F) (ia : A ⊆ S) (ib : B ⊆ S) (id' : D ⊆ S)
    (ha : ∀ x ∈ A, H x = I) (hb : ∀ x ∈ B, H x = J) (hd : ∀ x ∈ D, H x = K)
    (si : I.card = l) (sj : J.card = l) (sk : K.card = l)
    (ij : 2 * (I ∩ J).card < I.card) (ik : 2 * (I ∩ K).card < I.card) :
    ∃ P Q : F[X], ∃ c : F, P.natDegree ≤ 3 ∧ Q.natDegree ≤ 3 ∧ c ≠ 0 ∧
      ZeroOn B P ∧ ZeroOn D Q ∧
      ∀ x ∈ A, Q.eval x ≠ 0 ∧ P.eval x / Q.eval x = c := by
  obtain ⟨t, hi, hj, hk⟩ := private_label I J K ij ik
  have test (V Y : Finset F) (hy : Y ⊆ S) (hv : ∀ x ∈ Y, H x = V)
      (sz : V.card = l) (miss : t ∉ V) :
      ∃ P : F[X], ∃ v : F, P.natDegree ≤ 3 ∧ v ≠ 0 ∧ ZeroOn Y P ∧
        ∀ x ∈ A, P.eval x = M.weight x t * v := by
    let U := I ∪ V
    have ht : t ∈ U := mem_union_left _ hi
    have hu : U.card ≤ 2 * l := (card_union_le I V).trans (by omega)
    have hlt := lt_of_lt_of_le (card_erase_lt_of_mem ht) hu
    let p := Lagrange.nodal (U.erase t) id
    have hn : p.eval t ≠ 0 :=
      Lagrange.eval_nodal_not_at_node (fun _ h => (mem_erase.mp h).1.symm)
    refine ⟨M.cubic p, p.eval t, M.deg _ (by simpa [p] using hlt), hn, ?_, ?_⟩
    · intro y hY
      apply vanishes M hlt (hy hY)
      rw [hv y hY]
      intro z hz
      exact mem_erase.mpr ⟨fun h => miss (h ▸ hz), mem_union_right _ hz⟩
    · intro x hx
      exact (isolate M hu (ia hx) (by rw [ha x hx]; exact subset_union_left)
        (by rw [ha x hx]; exact hi)).1
  obtain ⟨P, p, hp, hpn, hpb, hpv⟩ := test J B ib hb sj hj
  obtain ⟨Q, q, hq, hqn, hqd, hqv⟩ := test K D id' hd sk hk
  refine ⟨P, Q, p / q, hp, hq, div_ne_zero hpn hqn, hpb, hqd, ?_⟩
  intro x hx
  have hw := M.nonzero x (ia hx) t (by rw [ha x hx]; exact hi)
  rw [hpv x hx, hqv x hx]
  exact ⟨mul_ne_zero hw hqn, mul_div_mul_left p q hw⟩

omit [DecidableEq F] in
/-- If a quotient has constant square at three sites, two sites give
the same quotient. No choice of square root is required. -/
private theorem sign_pair (A : Finset F) (P Q : F[X]) (size : A.card = 3)
    (nz : ∀ x ∈ A, Q.eval x ≠ 0)
    (squares : ∀ x ∈ A, ∀ y ∈ A, (P.eval x / Q.eval x) ^ 2 = (P.eval y / Q.eval y) ^ 2) :
    ∃ c : F, ∃ B ⊆ A, 2 ≤ B.card ∧ ∀ x ∈ B, P.eval x = c * Q.eval x := by
  classical
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < A.card by omega)
  let c := P.eval y / Q.eval y
  let T (a : F) := A.filter fun x => P.eval x = a * Q.eval x
  have hs : A ⊆ T c ∪ T (-c) := by
    intro x hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (squares x hx y hy) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, (div_eq_iff (nz x hx)).mp h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, (div_eq_iff (nz x hx)).mp h⟩)
  have hle := (card_le_card hs).trans (card_union_le _ _)
  have hh : 2 ≤ (T c).card ∨ 2 ≤ (T (-c)).card := by omega
  obtain ⟨a, ha⟩ : ∃ a : F, 2 ≤ (T a).card :=
    hh.elim (fun h => ⟨c, h⟩) (fun h => ⟨-c, h⟩)
  exact ⟨a, T a, filter_subset _ _, ha, fun _ h => (mem_filter.mp h).2⟩

omit [DecidableEq F] in
/-- Two disjoint triples with the square-ratio identity force a cubic
into the pencil of their vanishers. This also covers cubics vanishing
on one of the triples. -/
theorem two_triples_span (A B : Finset F) (P : F[X]) (hP : P.natDegree ≤ 3)
    (sa : A.card = 3) (sb : B.card = 3) (hd : Disjoint A B)
    (ha : ∀ x ∈ A, ∀ y ∈ A,
      (P.eval x / (Lagrange.nodal B id).eval x) ^ 2 =
      (P.eval y / (Lagrange.nodal B id).eval y) ^ 2)
    (hb : ∀ x ∈ B, ∀ y ∈ B,
      (P.eval x / (Lagrange.nodal A id).eval x) ^ 2 =
      (P.eval y / (Lagrange.nodal A id).eval y) ^ 2) :
    ∃ u v : F, P = C u * Lagrange.nodal B id + C v * Lagrange.nodal A id := by
  classical
  have nz {U V : Finset F} (d : Disjoint U V) (x : F) (hx : x ∈ U) :
      (Lagrange.nodal V id).eval x ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    exact fun y hy h => disjoint_left.mp d hx (h.symm ▸ hy)
  obtain ⟨u, D, da, ds, du⟩ := sign_pair A P _ sa (nz hd) ha
  obtain ⟨v, E, eb, es, ev⟩ := sign_pair B P _ sb (nz hd.symm) hb
  let R := C u * Lagrange.nodal B id + C v * Lagrange.nodal A id
  have hr : R.natDegree ≤ 3 := natDegree_add_le_of_degree_le
    ((natDegree_C_mul_le _ _).trans (by simp [sb]))
    ((natDegree_C_mul_le _ _).trans (by simp [sa]))
  have hs : 4 ≤ (D ∪ E).card := by
    rw [card_union_of_disjoint (Disjoint.mono da eb hd)]
    omega
  have hz : ZeroOn (D ∪ E) (P - R) := by
    intro x hx
    simp only [R, eval_sub, eval_add, eval_mul, eval_C]
    rcases mem_union.mp hx with h | h
    · rw [du x h, node_zero (da h), mul_zero, add_zero, sub_self]
    · rw [ev x h, node_zero (eb h), mul_zero, zero_add, sub_self]
  refine ⟨u, v, sub_eq_zero.mp ?_⟩
  change P - R = 0
  by_contra hn
  have hle : (D ∪ E).card ≤ (P - R).natDegree :=
    card_le_degree_of_subset_roots (fun x hx => (mem_roots hn).mpr (hz x hx))
  have hdeg := natDegree_sub_le_of_le hP hr
  omega

#print axioms two_triples_span

#print axioms shared_pencil

#print axioms isolate
#print axioms outsider
#print axioms omissions
#print axioms reverse_gap

end ProximityGap.McaReversedFibers
