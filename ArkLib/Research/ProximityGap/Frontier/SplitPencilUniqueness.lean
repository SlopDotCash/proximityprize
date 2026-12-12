/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! # Interpolating the partition of three simple fibres

A large common factor in the two Wronskians determines the three
unlabelled parts. See the [proof and production application](../../../../docs/research/proximity-gap/quarter-partition-interpolation.md).
All evaluations take place over a field, which may be algebraically closed.
-/

set_option autoImplicit false
namespace ProximityGap.SplitPencilUniqueness
open Polynomial Finset

variable {K : Type*} [Field K] [DecidableEq K]

/-- A part is represented by two distinct responses on the marked sites. -/
def Encoded (D : Finset K) (m g : ℕ) (L T : K[X]) (A : Finset K) : Prop :=
  A ⊆ D ∧ A.card ≤ m ∧ ∃ H : K[X], H.natDegree ≤ m + g ∧ ∀ x ∈ D,
    T.eval x * H.eval x = if x ∈ A then 2 * L.derivative.eval x else -L.derivative.eval x

omit [Field K] in
private theorem best {D A B F G : Finset K} (ha : A ⊆ D)
    (cover : D ⊆ B ∪ F ∪ G) :
    A.card ≤ 3*(A ∩ B).card ∨ A.card ≤ 3*(A ∩ F).card ∨ A.card ≤ 3*(A ∩ G).card := by
  have hh : A ⊆ A ∩ (B ∪ F ∪ G) := fun _ hx => mem_inter.mpr ⟨hx, cover (ha hx)⟩
  rw [inter_union_distrib_left, inter_union_distrib_left] at hh
  have h₀ := card_le_card hh
  have h₁ := card_union_le (A ∩ B ∪ A ∩ F) (A ∩ G)
  have h₂ := card_union_le (A ∩ B) (A ∩ F)
  omega

omit [Field K] in
private theorem heavy {D A B : Finset K} {m g : ℕ} (hs : D.card = 3*m)
    (hg : 3*g < 2*m) (ha : A ⊆ D) (hb : B ⊆ D)
    (ca : A.card ≤ m) (cb : B.card ≤ m) (hi : A.card ≤ 3*(A ∩ B).card) :
    m + g < ((D \ (A ∪ B)) ∪ (A ∩ B)).card := by
  have hd : Disjoint (D \ (A ∪ B)) (A ∩ B) := by
    exact disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_union.mpr (.inl (mem_inter.mp hy).1))
  rw [card_union_of_disjoint hd, card_sdiff_of_subset (union_subset ha hb)]
  have hc := card_union_add_card_inter A B
  omega

/-- Once the two parts overlap in a third of the first part, they coincide. -/
theorem rigid [NeZero (3 : K)] {D A B : Finset K} {m g : ℕ} {L T : K[X]}
    (hs : D.card = 3*m) (hg : 3*g < 2*m)
    (hL : ∀ x ∈ D, L.derivative.eval x ≠ 0) (hT : ∀ x ∈ D, T.eval x ≠ 0)
    (ha : Encoded D m g L T A) (hb : Encoded D m g L T B)
    (hi : A.card ≤ 3*(A ∩ B).card) : A = B := by
  obtain ⟨ha, ca, U, du, hu⟩ := ha
  obtain ⟨hb, cb, V, dv, hv⟩ := hb
  have eq : U = V := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ ((D \ (A ∪ B)) ∪ (A ∩ B))
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨hx, hout⟩ := mem_sdiff.mp hx
        have na : x ∉ A := fun he => hout (mem_union_left _ he)
        have nb : x ∉ B := fun he => hout (mem_union_right _ he)
        apply mul_left_cancel₀ (hT x hx)
        rw [hu x hx, hv x hx, ite_eq_right na, ite_eq_right nb]
      · obtain ⟨xa, xb⟩ := mem_inter.mp hx
        apply mul_left_cancel₀ (hT x (ha xa))
        rw [hu x (ha xa), hv x (ha xa), ite_eq_left xa, ite_eq_left xb]
    · exact (max_le du dv).trans_lt (heavy hs hg ha hb ca cb hi)
  subst V
  have sep (x : K) (hx : x ∈ D) : 2 * L.derivative.eval x ≠ -L.derivative.eval x := by
    intro hz
    apply mul_ne_zero (NeZero.ne (3 : K)) (hL x hx)
    calc
      _ = 2 * L.derivative.eval x + L.derivative.eval x := by ring
      _ = 0 := by rw [hz, neg_add_cancel]
  ext x
  constructor
  · intro hx
    by_contra hn
    apply sep x (ha hx)
    have he := (hu x (ha hx)).symm.trans (hv x (ha hx))
    rwa [ite_eq_left hx, ite_eq_right hn] at he
  · intro hx
    by_contra hn
    apply sep x (hb hx)
    have he := (hv x (hb hx)).symm.trans (hu x (hb hx))
    rwa [ite_eq_left hx, ite_eq_right hn] at he

/-- Actual zero set on the marked union. -/
def part (D : Finset K) (P : K[X]) : Finset K := D.filter (fun x => P.eval x = 0)

/-- The three parts, with no order chosen. -/
noncomputable def pieces (D : Finset K) (P Q : K[X]) : Set (Finset K) :=
  {part D P, part D Q, part D (P-Q)}

/-- A factorization of the union locator and a common factor T
of the correspondingly scaled Wronskian. -/
structure Data (m g : ℕ) (L T P Q : K[X]) where
  c : K
  J : K[X]
  fac : L = C c * P * Q * (P-Q)
  wr : C c * (P.derivative * Q - P * Q.derivative) = T * J
  dp : P.natDegree ≤ m
  dq : Q.natDegree ≤ m
  dj : J.natDegree ≤ g

variable {m g : ℕ} {D : Finset K} {L T P Q : K[X]}

private theorem scalar (a b u v c t j l : K) (h : c*a*b*(a-b) = 0)
    (hd : l = (c*u*b + c*a*v)*(a-b) + c*a*b*(u-v))
    (hw : c*(u*b-a*v) = t*j) (hl : l ≠ 0) :
    t ≠ 0 ∧ (a = 0 ∨ b = 0 ∨ a-b = 0) ∧
    t*(j*(a-(b+b))) = (if a = 0 then 2*l else -l) ∧
    t*(j*(b-(a+a))) = (if b = 0 then 2*l else -l) ∧
    t*(j*(a+b)) = (if a-b = 0 then 2*l else -l) := by
  have hc : c ≠ 0 := fun h0 => hl (by rw [hd, h0]; ring)
  have dis : a = 0 ∨ b = 0 ∨ a-b = 0 := by
    simpa only [mul_eq_zero, hc, false_or, or_assoc] using h
  refine ⟨?_, dis, ?_⟩
  · intro ht
    rw [ht, zero_mul] at hw
    apply hl
    rcases dis with ha | hb | he
    · rw [hd, ha]
      rw [ha] at hw
      calc
        _ = -b * (c * (u*b-0*v)) := by ring
        _ = 0 := by rw [hw, mul_zero]
    · rw [hd, hb]
      rw [hb] at hw
      calc
        _ = -a * (c * (u*0-a*v)) := by ring
        _ = 0 := by rw [hw, mul_zero]
    · rw [sub_eq_zero] at he
      subst b
      rw [hd]
      calc
        _ = a * (c * (u*a-a*v)) := by ring
        _ = 0 := by rw [hw, mul_zero]
  · rw [← mul_assoc t j, ← mul_assoc t j, ← mul_assoc t j, ← hw, hd]
    rcases dis with ha | hb | he
    · have hn : b ≠ 0 := fun h0 => hl (by rw [hd, ha, h0]; ring)
      have he : a - b ≠ 0 := by rw [ha, zero_sub]; exact neg_ne_zero.mpr hn
      rw [ite_eq_left ha, ite_eq_right hn, ite_eq_right he, ha]
      exact ⟨by ring, by ring, by ring⟩
    · have hn : a ≠ 0 := fun h0 => hl (by rw [hd, hb, h0]; ring)
      have he : a - b ≠ 0 := by rw [hb, sub_zero]; exact hn
      rw [ite_eq_right hn, ite_eq_left hb, ite_eq_right he, hb]
      exact ⟨by ring, by ring, by ring⟩
    · have hn : a ≠ 0 := fun h0 => hl (by rw [hd, he, h0]; ring)
      rw [ite_eq_left he]
      have hab := sub_eq_zero.mp he
      subst b
      rw [ite_eq_right hn]
      exact ⟨by ring, by ring, by ring⟩

theorem Data.at_site (w : Data m g L T P Q) (x : K)
    (h : L.eval x = 0) (hl : L.derivative.eval x ≠ 0) :
    T.eval x ≠ 0 ∧ (P.eval x = 0 ∨ Q.eval x = 0 ∨ (P-Q).eval x = 0) ∧
    T.eval x * (w.J * (P-(Q+Q))).eval x =
      (if P.eval x = 0 then 2*L.derivative.eval x else -L.derivative.eval x) ∧
    T.eval x * (w.J * (Q-(P+P))).eval x =
      (if Q.eval x = 0 then 2*L.derivative.eval x else -L.derivative.eval x) ∧
    T.eval x * (w.J * (P+Q)).eval x =
      (if (P-Q).eval x = 0 then 2*L.derivative.eval x else -L.derivative.eval x) := by
  simp only [eval_mul, eval_add, eval_sub]
  apply scalar _ _ (P.derivative.eval x) (Q.derivative.eval x) w.c _ _ _ _ _ _ hl
  · simpa only [w.fac, eval_mul, eval_sub, eval_C] using h
  · simp only [w.fac, derivative_mul, derivative_C, map_sub, eval_mul, eval_add, eval_sub,
      eval_C, zero_mul, zero_add]
  · simpa only [eval_mul, eval_sub, eval_C] using congrArg (eval x) w.wr

private theorem size_part (D : Finset K) (f : K[X]) (hn : f ≠ 0)
    (hd : f.natDegree ≤ m) : (part D f).card ≤ m := by
  by_contra! he
  exact hn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f (part D f)
    (fun _ hi => (mem_filter.mp hi).2) (hd.trans_lt he))

/-- The three parts cover D and each has a polynomial response. -/
theorem Data.encode (w : Data m g L T P Q) (hn : L ≠ 0)
    (hr : ∀ x ∈ D, L.eval x = 0) (hd : ∀ x ∈ D, L.derivative.eval x ≠ 0) :
    (∀ x ∈ D, T.eval x ≠ 0) ∧ D ⊆ part D P ∪ part D Q ∪ part D (P-Q) ∧
    ∀ A ∈ pieces D P Q, Encoded D m g L T A := by
  have ap (x : K) (hx : x ∈ D) := w.at_site x (hr x hx) (hd x hx)
  have np : P ≠ 0 := fun he => hn (by rw [w.fac]; simp [he])
  have nq : Q ≠ 0 := fun he => hn (by rw [w.fac]; simp [he])
  have nr : P - Q ≠ 0 := fun he => hn (by rw [w.fac, he, mul_zero])
  have dpq := (natDegree_add_le _ _).trans (max_le w.dp w.dq)
  refine ⟨fun x hx => (ap x hx).1, ?_, ?_⟩
  · intro x hx
    simpa only [part, mem_union, mem_filter, hx, true_and, or_assoc] using (ap x hx).2.1
  · intro A ha
    simp only [pieces, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with h | h | h
    · subst A
      refine ⟨filter_subset _ _, size_part D P np w.dp, w.J * (P-(Q+Q)), ?_, ?_⟩
      · rw [Nat.add_comm m g]
        exact natDegree_mul_le_of_le w.dj ((natDegree_sub_le _ _).trans
          (max_le w.dp (natDegree_add_le_of_degree_le w.dq w.dq)))
      · intro x hx
        simpa only [part, mem_filter, hx, true_and] using (ap x hx).2.2.1
    · subst A
      refine ⟨filter_subset _ _, size_part D Q nq w.dq, w.J * (Q-(P+P)), ?_, ?_⟩
      · rw [Nat.add_comm m g]
        exact natDegree_mul_le_of_le w.dj ((natDegree_sub_le _ _).trans
          (max_le w.dq (natDegree_add_le_of_degree_le w.dp w.dp)))
      · intro x hx
        simpa only [part, mem_filter, hx, true_and] using (ap x hx).2.2.2.1
    · subst A
      refine ⟨filter_subset _ _, size_part D (P-Q) nr
        ((natDegree_sub_le _ _).trans (max_le w.dp w.dq)), w.J * (P+Q), ?_, ?_⟩
      · rw [Nat.add_comm m g]
        exact natDegree_mul_le_of_le w.dj dpq
      · intro x hx
        simpa only [part, mem_filter, hx, true_and] using (ap x hx).2.2.2.2

/-- A single pencil supplies a list containing every possible encoded part. -/
theorem Data.contains [NeZero (3 : K)] (w : Data m g L T P Q)
    (hs : D.card = 3*m) (hg : 3*g < 2*m) (hn : L ≠ 0)
    (hr : ∀ x ∈ D, L.eval x = 0) (hd : ∀ x ∈ D, L.derivative.eval x ≠ 0)
    (A : Finset K) (ha : Encoded D m g L T A) : A ∈ pieces D P Q := by
  obtain ⟨ht, cover, enc⟩ := w.encode hn hr hd
  rcases best ha.1 cover with hi | hi | hi
  · have h : A = part D P := rigid hs hg hd ht ha (enc _ (by simp [pieces])) hi
    simp [h, pieces]
  · have h : A = part D Q := rigid hs hg hd ht ha (enc _ (by simp [pieces])) hi
    simp [h, pieces]
  · have h : A = part D (P-Q) := rigid hs hg hd ht ha (enc _ (by simp [pieces])) hi
    simp [h, pieces]

/-- Uniqueness for the unlabelled partition at any field and degree
satisfying the displayed conditions, without a monodromy assumption. -/
theorem unique [NeZero (3 : K)] {U V : K[X]} (w : Data m g L T P Q)
    (z : Data m g L T U V) (hs : D.card = 3*m) (hg : 3*g < 2*m)
    (hr : ∀ x ∈ D, L.eval x = 0) (hd : ∀ x ∈ D, L.derivative.eval x ≠ 0) :
    pieces D P Q = pieces D U V := by
  have hn : L ≠ 0 := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < D.card by omega)
    intro he
    exact hd x hx (by simp [he])
  exact Set.Subset.antisymm
    (fun A h => z.contains hs hg hn hr hd A ((w.encode hn hr hd).2.2 A h))
    (fun A h => w.contains hs hg hn hr hd A ((z.encode hn hr hd).2.2 A h))

/-- Residual degree 178956969 still gives uniqueness at the first
undecided quarter-rate count on the designated length. -/
theorem quarter [NeZero (3 : K)] {U V : K[X]}
    (w : Data 268435454 178956969 L T P Q)
    (z : Data 268435454 178956969 L T U V) (hs : D.card = 805306362)
    (hr : ∀ x ∈ D, L.eval x = 0) (hd : ∀ x ∈ D, L.derivative.eval x ≠ 0) :
    pieces D P Q = pieces D U V :=
  unique w z hs (by decide) hr hd

#print axioms rigid
#print axioms Data.at_site
#print axioms Data.encode
#print axioms unique
#print axioms quarter

end ProximityGap.SplitPencilUniqueness
