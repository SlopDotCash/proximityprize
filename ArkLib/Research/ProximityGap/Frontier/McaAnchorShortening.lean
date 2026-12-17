/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PairDeletion
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Shortening selected MCA decoders through an arbitrary anchor

The anchors are hits of the selected decoders. Use the same interpolants for all labels
and retain the full support on the complement. Successive restrictions agree there exactly.
The incidence recurrence counts the original labels even when several supports coincide.
-/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.McaAnchorShortening
open Polynomial Finset
variable {F I W : Type*} [Field F] [DecidableEq I] (D : I ↪ F)

/-- The values on A are placeholders. Subsequent tests only use its complement. -/
def shorten (A : Finset I) (u : I → F) (i : I) : F :=
  (u i - (Lagrange.interpolate A D u).eval (D i)) / (Lagrange.nodal A D).eval (D i)

/-- Quotient of a selected decoder. Its remainder will be the anchor interpolant. -/
def reduce (A : Finset I) (f : F[X]) : F[X] := f /ₘ Lagrange.nodal A D

/-- Lift a decoder from the shortened word. -/
def restore (A : Finset I) (u : I → F) (q : F[X]) : F[X] :=
  Lagrange.interpolate A D u + Lagrange.nodal A D * q

variable {A T S : Finset I} {k : ℕ} {u : I → F} {f : F[X]}

theorem restore_at (A : Finset I) (u : I → F) (q : F[X]) {i : I} (hi : i ∈ A) :
    (restore D A u q).eval (D i) = u i := by
  rw [restore, eval_add, eval_mul, Lagrange.eval_nodal_at_node hi, zero_mul, add_zero]
  exact Lagrange.eval_interpolate_at_node u D.injective.injOn hi

theorem restore_reduce (hit : ∀ i ∈ A, f.eval (D i) = u i) :
    restore D A u (reduce D A f) = f := by
  have h := modByMonic_add_div f (Lagrange.nodal A D)
  have rem : f %ₘ Lagrange.nodal A D = Lagrange.interpolate A D u := by
    apply Lagrange.eq_interpolate_of_eval_eq u D.injective.injOn
    · rw [← Lagrange.degree_nodal (v := D)]
      exact degree_modByMonic_lt _ Lagrange.nodal_monic
    intro i hi
    have hi' := congrArg (eval (D i)) h
    rw [eval_add, eval_mul, Lagrange.eval_nodal_at_node hi, zero_mul, add_zero, hit i hi] at hi'
    exact hi'
  rw [restore, reduce, ← rem]
  exact h

theorem restore_injective (A : Finset I) (u : I → F) : Function.Injective (restore D A u) := by
  intro f g eq
  exact mul_left_cancel₀ Lagrange.nodal_ne_zero (add_left_cancel eq)

omit [DecidableEq I] in
theorem reduce_degree (hA : A.card < k) (hf : f.natDegree < k) :
    (reduce D A f).natDegree < k - A.card := by
  rw [reduce, natDegree_divByMonic _ Lagrange.nodal_monic, Lagrange.natDegree_nodal]
  omega

theorem restore_degree (hA : A.card < k) (u : I → F) {q : F[X]}
    (hq : q.natDegree < k - A.card) : (restore D A u q).natDegree < k := by
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
  · have h : (Lagrange.interpolate A D u).natDegree ≤ A.card - 1 :=
      natDegree_le_of_degree_le (Lagrange.degree_interpolate_le u D.injective.injOn)
    omega
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [Lagrange.natDegree_nodal]
    omega

theorem restore_hit (q : F[X]) {i : I} (hi : i ∉ A) :
    (restore D A u q).eval (D i) = u i ↔ q.eval (D i) = shorten D A u i := by
  have hn : (Lagrange.nodal A D).eval (D i) ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun j hj h => hi (D.injective h ▸ hj)
  rw [restore, eval_add, eval_mul, shorten, eq_div_iff hn, mul_comm (q.eval _),
    eq_sub_iff_add_eq, add_comm]

/-- The same decoder hits exactly the same sites off the anchor, including sites
beyond the required threshold. -/
theorem reduce_hit (hit : ∀ i ∈ A, f.eval (D i) = u i) {i : I} (hi : i ∉ A) :
    (reduce D A f).eval (D i) = shorten D A u i ↔ f.eval (D i) = u i := by
  rw [← restore_hit D (reduce D A f) hi, restore_reduce D hit]


/-- The canonical remainder at a union can be built one anchor at a time. -/
theorem interpolate_union (dis : Disjoint A T) (u : I → F) :
    restore D A u (Lagrange.interpolate T D (shorten D A u)) =
      Lagrange.interpolate (A ∪ T) D u := by
  by_cases ht : T = ∅
  · simp [ht, restore]
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
  have hA : A.card < (A ∪ T).card := by rw [card_union_of_disjoint dis]; omega
  apply Lagrange.eq_interpolate_of_eval_eq u D.injective.injOn
  · apply lt_of_le_of_lt degree_le_natDegree
    apply WithBot.coe_lt_coe.mpr
    apply restore_degree D hA
    have h : (Lagrange.interpolate T D (shorten D A u)).natDegree ≤ T.card - 1 :=
      natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ D.injective.injOn)
    rw [card_union_of_disjoint dis]
    omega
  intro i hi
  rcases mem_union.mp hi with ha | ht'
  · exact restore_at D A u _ ha
  · apply (restore_hit D _ (show i ∉ A from fun ha => disjoint_left.mp dis ha ht')).mpr
    exact Lagrange.eval_interpolate_at_node _ D.injective.injOn ht'

theorem restore_union (dis : Disjoint A T) (u : I → F) (q : F[X]) :
    restore D A u (restore D T (shorten D A u) q) = restore D (A ∪ T) u q := by
  have h := interpolate_union D dis u
  simp only [restore] at h ⊢
  rw [← h, Lagrange.nodal_eq (A ∪ T), prod_union dis,
    ← Lagrange.nodal_eq, ← Lagrange.nodal_eq]
  ring

theorem reduce_union (dis : Disjoint A T) (hit : ∀ i ∈ A ∪ T, f.eval (D i) = u i) :
    reduce D T (reduce D A f) = reduce D (A ∪ T) f := by
  have ha := fun i hi => hit i (mem_union_left T hi)
  have ht : ∀ i ∈ T, (reduce D A f).eval (D i) = shorten D A u i :=
    fun i hi => (reduce_hit D ha (fun h => disjoint_left.mp dis h hi)).mpr
      (hit i (mem_union_right A hi))
  apply restore_injective D (A ∪ T) u
  rw [← restore_union D dis, restore_reduce D ht, restore_reduce D ha, restore_reduce D hit]

theorem shorten_union (dis : Disjoint A T) (u : I → F) {i : I} (hi : i ∉ A ∪ T) :
    shorten D T (shorten D A u) i = shorten D (A ∪ T) u i := by
  have ha : i ∉ A := fun h => hi (mem_union_left T h)
  have ht : i ∉ T := fun h => hi (mem_union_right A h)
  let q := C (shorten D T (shorten D A u) i)
  have e : q.eval (D i) = shorten D T (shorten D A u) i := eval_C
  calc
    _ = q.eval (D i) := e.symm
    _ = _ := by
      rw [← restore_hit D q hi, ← restore_union D dis, restore_hit D _ ha, restore_hit D _ ht]
      exact e

/-! ## Homogeneous labels and arbitrary width -/

/-- The two rows can be shortened once for all homogeneous labels (a,b).
In particular the point at infinity has coefficients (0,1). -/
theorem shorten_mix (A : Finset I) (a b : F) (u v : I → F) :
    shorten D A (a • u + b • v) = a • shorten D A u + b • shorten D A v := by
  funext i
  simp only [shorten, map_add, map_smul, eval_add, eval_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

theorem restore_mix (A : Finset I) (a b : F) (u v : I → F) (p q : F[X]) :
    restore D A (a • u + b • v) (a • p + b • q) =
      a • restore D A u p + b • restore D A v q := by
  simp only [restore, map_add, map_smul, smul_add, mul_add, mul_smul_comm]
  exact add_add_add_comm _ _ _ _

/-- A joint explanation of exactly the selected decoder, column by column. -/
def Joint (k : ℕ) (S : Finset I) (a b : F) (U V : W → I → F) (P : W → F[X]) : Prop :=
  ∀ w, ∃ p q : F[X], p.natDegree < k ∧ q.natDegree < k ∧
    (∀ i ∈ S, p.eval (D i) = U w i) ∧ (∀ i ∈ S, q.eval (D i) = V w i) ∧
    a • p + b • q = P w

/-- All sites in the domain where the chosen decoder agrees in every column. -/
def hits (sites : Finset I) (a b : F) (U V : W → I → F) (P : W → F[X]) : Finset I := by
  classical
  exact sites.filter fun i => ∀ w, (P w).eval (D i) = (a • U w + b • V w) i

variable {sites : Finset I} {a b : F} {U V : W → I → F} {P : W → F[X]}

omit [DecidableEq I] in
theorem mem_hits {i : I} :
    i ∈ hits D sites a b U V P ↔
      i ∈ sites ∧ ∀ w, (P w).eval (D i) = (a • U w + b • V w) i := by
  classical
  exact mem_filter

theorem hits_sdiff (ha : A ⊆ hits D sites a b U V P) :
    hits D (sites \ A) a b (shorten D A ∘ U) (shorten D A ∘ V) (reduce D A ∘ P) =
      hits D sites a b U V P \ A := by
  ext i
  simp only [mem_hits, mem_sdiff, Function.comp_apply]
  by_cases hi : i ∈ A
  · simp [hi]
  have hp (w : W) := reduce_hit D (u := a • U w + b • V w) (f := P w)
    (fun x hx => (mem_hits D |>.mp (ha hx)).2 w) hi
  simp only [shorten_mix] at hp
  simp only [hi, not_false_eq_true, and_true, hp]

/-- The joint witness can be lowered or raised without changing the specified
linear combination. Neither direction needs uniqueness of a nearest decoder. -/
theorem joint_iff (hA : A.card < k) (ha : A ⊆ S)
    (hit : ∀ i ∈ A, ∀ w, (P w).eval (D i) = (a • U w + b • V w) i) :
    Joint D k S a b U V P ↔ Joint D (k - A.card) (S \ A) a b
      (shorten D A ∘ U) (shorten D A ∘ V) (reduce D A ∘ P) := by
  have back (w : W) := restore_reduce D (u := a • U w + b • V w) (f := P w)
    (fun i hi => hit i hi w)
  constructor
  · intro h w
    obtain ⟨p, q, dp, dq, hp, hq, eq⟩ := h w
    have pa : ∀ i ∈ A, p.eval (D i) = U w i := fun i hi => hp i (ha hi)
    have qa : ∀ i ∈ A, q.eval (D i) = V w i := fun i hi => hq i (ha hi)
    refine ⟨reduce D A p, reduce D A q, reduce_degree D hA dp, reduce_degree D hA dq,
      fun i hi => (reduce_hit D pa (mem_sdiff.mp hi).2).mpr (hp i (mem_sdiff.mp hi).1),
      fun i hi => (reduce_hit D qa (mem_sdiff.mp hi).2).mpr (hq i (mem_sdiff.mp hi).1), ?_⟩
    apply restore_injective D A (a • U w + b • V w)
    rw [Function.comp_apply, restore_mix, restore_reduce D pa, restore_reduce D qa, back, eq]
  · intro h w
    obtain ⟨p, q, dp, dq, hp, hq, eq⟩ := h w
    refine ⟨restore D A (U w) p, restore D A (V w) q, restore_degree D hA _ dp,
      restore_degree D hA _ dq, ?_, ?_, ?_⟩
    · intro i hi
      by_cases ha' : i ∈ A
      · exact restore_at D _ _ _ ha'
      exact (restore_hit D _ ha').mpr (hp i (mem_sdiff.mpr ⟨hi, ha'⟩))
    · intro i hi
      by_cases ha' : i ∈ A
      · exact restore_at D _ _ _ ha'
      exact (restore_hit D _ ha').mpr (hq i (mem_sdiff.mpr ⟨hi, ha'⟩))
    · rw [← restore_mix, eq]
      exact back w

/-- The original label remains nonjoint on its entire support precisely when
the shortened one does, at the reduced dimension and on its own entire support. -/
theorem nonjoint_iff (hA : A.card < k) (ha : A ⊆ hits D sites a b U V P) :
    (¬ Joint D k (hits D sites a b U V P) a b U V P) ↔
      ¬ Joint D (k - A.card)
        (hits D (sites \ A) a b (shorten D A ∘ U) (shorten D A ∘ V) (reduce D A ∘ P))
        a b (shorten D A ∘ U) (shorten D A ∘ V) (reduce D A ∘ P) := by
  rw [hits_sdiff D ha]
  exact not_congr (joint_iff D hA ha fun _ hi => (mem_hits D |>.mp (ha hi)).2)

/-- Full support sizes lose the exact anchor size. -/
theorem hits_card (ha : A ⊆ hits D sites a b U V P) :
    (hits D (sites \ A) a b (shorten D A ∘ U) (shorten D A ∘ V) (reduce D A ∘ P)).card =
      (hits D sites a b U V P).card - A.card := by
  rw [hits_sdiff D ha, card_sdiff_of_subset ha]

/-! ## Incidence recurrence for one family of supports -/

variable {Z : Type*}

/-- A label is counted once through an anchor, even when two labels have equal support. -/
def through (labels : Finset Z) (support : Z → Finset I) (A : Finset I) : Finset Z :=
  labels.filter fun z => A ⊆ support z

theorem children (labels : Finset Z) (support : Z → Finset I) (A : Finset I)
    (sub : ∀ z ∈ labels, support z ⊆ sites) :
    ∑ i ∈ sites \ A, (through labels support (insert i A)).card =
      ∑ z ∈ through labels support A, ((support z).card - A.card) := by
  classical
  have child (i : I) : through labels support (insert i A) =
      (through labels support A).filter fun z => i ∈ support z := by
    ext
    simp only [through, mem_filter, insert_subset_iff]
    tauto
  calc
    _ = ∑ i ∈ sites \ A, ∑ z ∈ through labels support A,
          if i ∈ support z then 1 else 0 := by
      simp only [child, sum_boole, Nat.cast_id]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z hz
      obtain ⟨hz', ha⟩ := mem_filter.mp hz
      have eq : ((sites \ A).filter fun i => i ∈ support z) = support z \ A := by
        ext i
        simp only [mem_filter, mem_sdiff]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub z hz' h.1, h.2⟩, h.1⟩⟩
      rw [sum_boole, eq, card_sdiff_of_subset ha, Nat.cast_id]

/-- A common lower hit threshold gives a lower bound on the child count.
The exact identity above retains additional hits. -/
theorem children_lower (labels : Finset Z) (support : Z → Finset I) (A : Finset I)
    (sub : ∀ z ∈ labels, support z ⊆ sites) {t : ℕ}
    (large : ∀ z ∈ labels, t ≤ (support z).card) :
    (through labels support A).card * (t - A.card) ≤
      ∑ i ∈ sites \ A, (through labels support (insert i A)).card := by
  rw [children labels support A sub, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun z hz => Nat.sub_le_sub_right (large z (mem_filter.mp hz).1) _

#print axioms reduce_degree
#print axioms reduce_union
#print axioms shorten_union
#print axioms hits_sdiff
#print axioms nonjoint_iff
#print axioms hits_card
#print axioms children
#print axioms children_lower


/-! ## Two levels of the recurrence and a weak fourteen-site family -/

section Incidence

variable {I Z : Type} [DecidableEq I] {sites : Finset I}
  {L : Finset Z} {S : Z → Finset I}

/-- A bound on every child gives a bound at the parent anchor. -/
theorem parent_bound (A : Finset I) (sub : ∀ z ∈ L, S z ⊆ sites) {t b : ℕ}
    (large : ∀ z ∈ L, t ≤ (S z).card)
    (cap : ∀ i ∈ sites \ A, (through L S (insert i A)).card ≤ b) :
    (through L S A).card * (t - A.card) ≤ (sites \ A).card * b := by
  refine (children_lower L S A sub large).trans ?_
  simpa only [sum_const, smul_eq_mul] using sum_le_sum cap

/-- Bound the one-site stars first, retaining the integer rounding at both steps. -/
theorem two_levels (sub : ∀ z ∈ L, S z ⊆ sites) {t b star : ℕ}
    (large : ∀ z ∈ L, t ≤ (S z).card)
    (pairs : ∀ P ∈ sites.powersetCard 2, (through L S P).card ≤ b)
    (rounding : (sites.card - 1) * b < (star + 1) * (t - 1)) :
    L.card * t ≤ sites.card * star := by
  have one (i : I) (hi : i ∈ sites) : (through L S {i}).card ≤ star := by
    have step : (through L S {i}).card * (t - 1) ≤ (sites.card - 1) * b := by
      have bound : ∀ j ∈ sites \ {i}, (through L S (insert j {i})).card ≤ b := by
        intro j hj
        obtain ⟨hj, out⟩ := mem_sdiff.mp hj
        apply pairs
        exact mem_powersetCard.mpr ⟨insert_subset hj (singleton_subset_iff.mpr hi),
          by rw [card_insert_of_notMem out, card_singleton]⟩
      simpa only [card_sdiff_of_subset (singleton_subset_iff.mpr hi), card_singleton] using
        parent_bound {i} sub large bound
    exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (step.trans_lt rounding) (by omega))
  have zero : ∀ i ∈ sites \ ∅, (through L S (insert i ∅)).card ≤ star := by
    simpa using one
  simpa [through] using parent_bound ∅ sub large zero

/-- Four or more labels through a pair must have a four-site common core.
All five-label bounds concern the original family before any sites are removed. -/
private theorem common_four (rect : PairDeletion.Rectangles S)
    (n : sites.card = 14) (sub : ∀ z ∈ L, S z ⊆ sites) (large : ∀ z ∈ L, 6 ≤ (S z).card)
    (weak : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (S a ∩ S b).card ≤ 4)
    (P : Finset I) (hp : P.card = 2) (many : 4 ≤ (through L S P).card) :
    (through L S P).card ≤ 5 ∧
    ∃ C ⊆ sites, C.card = 4 ∧ ∀ z ∈ L, z ∉ through L S P → (C ∩ S z).card ≤ 1 := by
  classical
  let W := through L S P
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp (show 1 < W.card from by unfold W; omega)
  have ha' : a ∈ L ∧ P ⊆ S a := mem_filter.mp ha
  have hb' : b ∈ L ∧ P ⊆ S b := mem_filter.mp hb
  let C := S a ∩ S b
  have cs : C ⊆ sites := inter_subset_left.trans (sub a ha'.1)
  have small : C.card ≤ 4 := weak a ha'.1 b hb'.1 ne
  have fresh (i : I) (hi : i ∈ sites \ C) : (W.filter fun z => i ∈ S z).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hix⟩ := mem_filter.mp hx
    obtain ⟨hy, hiy⟩ := mem_filter.mp hy
    by_contra neq
    have same := rect P hp x y
    have common (z : Z) (hz : z ∈ W) : i ∈ S z :=
      same z neq (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
        (mem_inter.mpr ⟨hix, hiy⟩)
    exact (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨common a ha, common b hb⟩)
  have price : W.card * (6 - C.card) ≤ 14 - C.card := by
    calc
      _ = ∑ _z ∈ W, (6 - C.card) := by simp
      _ ≤ ∑ z ∈ W, ∑ i ∈ sites \ C, if i ∈ S z then 1 else 0 := by
        apply sum_le_sum
        intro z hz
        have hz' := (mem_filter.mp hz).1
        have eq : ((sites \ C).filter fun i => i ∈ S z) = S z \ C := by
          ext i
          simp only [mem_filter, mem_sdiff]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub z hz' h.1, h.2⟩, h.1⟩⟩
        have contained : C ⊆ S z := rect P hp a b z ne ha'.2 hb'.2 (mem_filter.mp hz).2
        rw [sum_boole, eq, card_sdiff_of_subset contained, Nat.cast_id]
        exact Nat.sub_le_sub_right (large z hz') _
      _ ≤ ∑ _i ∈ sites \ C, 1 := by
        rw [sum_comm]
        apply sum_le_sum
        intro i hi
        rw [sum_boole, Nat.cast_id]
        exact fresh i hi
      _ = _ := by simp [card_sdiff_of_subset cs, n]
  have low := (Nat.mul_le_mul_right (6 - C.card) many).trans price
  have size : C.card = 4 := by omega
  rw [size] at price
  change W.card ≤ 5 ∧ _
  refine ⟨by omega, C, cs, size, ?_⟩
  intro z hz out
  by_contra! bad
  obtain ⟨Q, hQ, two⟩ := exists_subset_card_eq (show 2 ≤ (C ∩ S z).card by omega)
  have qc : Q ⊆ C := hQ.trans inter_subset_left
  have cz : C ⊆ S z := rect Q two a b z ne (qc.trans inter_subset_left)
    (qc.trans inter_subset_right) (hQ.trans inter_subset_right)
  exact out (mem_filter.mpr ⟨hz, (subset_inter ha'.2 hb'.2).trans cz⟩)

/-- The residual test with the inherited original pair limit. -/
theorem ten_site_test : PairDeletion.possible 5 10 5 12 = false := by decide +kernel

/-- In the weak fourteen-site problem there are at most sixteen labels. -/
theorem weak_fourteen (rect : PairDeletion.Rectangles S)
    (n : sites.card = 14) (sub : ∀ z ∈ L, S z ⊆ sites) (large : ∀ z ∈ L, 6 ≤ (S z).card)
    (weak : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (S a ∩ S b).card ≤ 4) : L.card ≤ 16 := by
  classical
  have cap (P : Finset I) (hp : P.card = 2) : (through L S P).card ≤ 5 := by
    by_cases h : 4 ≤ (through L S P).card
    · exact (common_four rect n sub large weak P hp h).1
    omega
  by_cases h : ∀ P ∈ sites.powersetCard 2, (through L S P).card ≤ 3
  · have bound := two_levels (star := 7) sub large h (by omega)
    omega
  push Not at h
  obtain ⟨P,hP,hsize⟩ := h
  obtain ⟨maxPop,C,cs,four,outside⟩ :=
    common_four rect n sub large weak P (mem_powersetCard.mp hP).2 (by omega)
  by_contra! many
  have left : 12 ≤ (L \ through L S P).card := by
    rw [card_sdiff_of_subset (show through L S P ⊆ L from filter_subset _ _)]
    omega
  obtain ⟨B, hb, size⟩ := exists_subset_card_eq left
  have sites' : (sites \ C).card ≤ 10 := by rw [card_sdiff_of_subset cs, n, four]
  have poss : PairDeletion.possible 5 10 5 B.card = true := by
    apply PairDeletion.necessary S rect _ _ _ (sites \ C) B sites'
    · intro j hj
      obtain ⟨hl, ho⟩ := mem_sdiff.mp (hb hj)
      have eq : (sites \ C) ∩ S j = S j \ (C ∩ S j) := by
        ext i
        simp only [mem_inter, mem_sdiff]
        have := @sub j hl i
        tauto
      rw [eq, card_sdiff_of_subset inter_subset_right]
      have := large j hl
      have := outside j hl ho
      omega
    · intro Q hQ
      apply le_trans _ (cap Q (mem_powersetCard.mp hQ).2)
      apply card_le_card
      exact filter_subset_filter _ (hb.trans sdiff_subset)
  rw [size, ten_site_test] at poss
  contradiction

/-- Any weak cubic family with the four-site rectangle property has at most
sixteen labels through a given pair. The restricted supports retain all extra hits. -/
theorem weak_pair
    (rect : ∀ Q : Finset I, Q.card = 4 → ∀ a b c, a ≠ b →
      Q ⊆ S a → Q ⊆ S b → Q ⊆ S c → S a ∩ S b ⊆ S c)
    (n : sites.card = 16) (sub : ∀ z ∈ L, S z ⊆ sites) (large : ∀ z ∈ L, 8 ≤ (S z).card)
    (weak : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (S a ∩ S b).card ≤ 6)
    (A : Finset I) (ha : A ∈ sites.powersetCard 2) : (through L S A).card ≤ 16 := by
  classical
  obtain ⟨child, two⟩ := mem_powersetCard.mp ha
  let E := through L S A
  let R : E → Finset I := fun z => S z.val \ A
  have mem (z : E) : z.val ∈ L ∧ A ⊆ S z.val := mem_filter.mp z.property
  have rr : PairDeletion.Rectangles R := by
    intro P hp a b c ne pa pb pc
    have dis : Disjoint P A :=
      disjoint_left.mpr fun _ hx => (mem_sdiff.mp (pa hx)).2
    have four : (P ∪ A).card = 4 := by rw [card_union_of_disjoint dis, hp, two]
    have join (z : E) (hz : P ⊆ R z) : P ∪ A ⊆ S z.val :=
      union_subset (hz.trans sdiff_subset) (mem z).2
    have key := rect (P ∪ A) four a.val b.val c.val (fun h => ne (Subtype.ext h))
      (join a pa) (join b pb) (join c pc)
    intro i hi
    obtain ⟨hx,hy⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨key (mem_inter.mpr ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩),
      (mem_sdiff.mp hx).2⟩
  have bound : E.attach.card ≤ 16 := by
    apply weak_fourteen (sites := sites \ A) rr
    · rw [card_sdiff_of_subset child, n, two]
    · exact fun z _ => sdiff_subset_sdiff (sub z.val (mem z).1) (Subset.refl _)
    · intro z _
      have := large z.val (mem z).1
      rw [show R z = S z.val \ A from rfl, card_sdiff_of_subset (mem z).2, two]
      omega
    · intro x _ y _ ne
      have h := weak x.val (mem x).1 y.val (mem y).1 (fun eq => ne (Subtype.ext eq))
      have eq : R x ∩ R y = (S x.val ∩ S y.val) \ A := by
        ext i
        simp only [R, mem_inter, mem_sdiff]
        tauto
      rw [eq, card_sdiff_of_subset (subset_inter (mem x).2 (mem y).2), two]
      omega
  simpa [E] using bound

/-- Two applications of the child count give the weak cubic cap. -/
theorem weak_sixteen
    (rect : ∀ Q : Finset I, Q.card = 4 → ∀ a b c, a ≠ b →
      Q ⊆ S a → Q ⊆ S b → Q ⊆ S c → S a ∩ S b ⊆ S c)
    (n : sites.card = 16) (sub : ∀ z ∈ L, S z ⊆ sites) (large : ∀ z ∈ L, 8 ≤ (S z).card)
    (weak : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (S a ∩ S b).card ≤ 6) : L.card ≤ 68 := by
  have h := two_levels (star := 34) sub large (weak_pair rect n sub large weak) (by omega)
  omega

/-- On nine outside sites, the same pair bound allows at most 57 outsiders.
The hypothesis is on the restricted supports. -/
theorem outside_nine (n : sites.card = 9) (sub : ∀ z ∈ L, S z ⊆ sites)
    (large : ∀ z ∈ L, 5 ≤ (S z).card)
    (pairs : ∀ Q ∈ sites.powersetCard 2, (through L S Q).card ≤ 16) : L.card ≤ 57 := by
  have h := two_levels (star := 32) sub large pairs (by omega)
  omega

end Incidence

#print axioms two_levels
#print axioms weak_fourteen
#print axioms weak_sixteen
#print axioms outside_nine

/-! ## The rectangle property for the actual homogeneous decoder family -/

variable {Z : Type} (a b : Z → F) (U V : W → I → F) (f : Z → W → F[X])

/-- Every decoder through k sites is the corresponding section of the two
interpolated rows. Two distinct projective labels determine both rows on
their intersection, hence every other section through the same sites hits it. -/
theorem hit_rectangle {k : ℕ}
    (sep : ∀ x y, x ≠ y → a x * b y - a y * b x ≠ 0)
    (low : ∀ z w, (f z w).natDegree < k)
    (Q : Finset I) (hq : Q.card = k) (x y z : Z) (ne : x ≠ y)
    (hx : Q ⊆ hits D sites (a x) (b x) U V (f x))
    (hy : Q ⊆ hits D sites (a y) (b y) U V (f y))
    (hz : Q ⊆ hits D sites (a z) (b z) U V (f z)) :
    hits D sites (a x) (b x) U V (f x) ∩ hits D sites (a y) (b y) U V (f y) ⊆
      hits D sites (a z) (b z) U V (f z) := by
  intro i hi
  obtain ⟨sx, sy⟩ := mem_inter.mp hi
  obtain ⟨inside, ex⟩ := (mem_hits D).mp sx
  have ey := ((mem_hits D).mp sy).2
  apply (mem_hits D).mpr
  refine ⟨inside, fun w => ?_⟩
  let d := (Lagrange.interpolate Q D (U w)).eval (D i) - U w i
  let e := (Lagrange.interpolate Q D (V w)).eval (D i) - V w i
  have line (j : Z) (hj : Q ⊆ hits D sites (a j) (b j) U V (f j)) :
      (f j w).eval (D i) = (a j • U w + b j • V w) i ↔ a j * d + b j * e = 0 := by
    have eq : f j w = Lagrange.interpolate Q D (a j • U w + b j • V w) := by
      apply Lagrange.eq_interpolate_of_eval_eq _ D.injective.injOn
      · rw [hq]
        apply lt_of_le_of_lt degree_le_natDegree
        exact WithBot.coe_lt_coe.mpr (low j w)
      exact fun l hl => ((mem_hits D).mp (hj hl)).2 w
    rw [eq, map_add, map_smul, map_smul, eval_add, eval_smul, eval_smul]
    simp only [d, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [show ∀ (r s t u : F), r - s + (t - u) = (r + t) - (s + u) from
      fun r s t u => by ring, sub_eq_zero]
  have dx := (line x hx).mp (ex w)
  have dy := (line y hy).mp (ey w)
  have hd : (a x * b y - a y * b x) * d = 0 := by
    linear_combination b y * dx - b x * dy
  have he : (a x * b y - a y * b x) * e = 0 := by
    linear_combination a x * dy - a y * dx
  apply (line z hz).mpr
  rw [(mul_eq_zero.mp hd).resolve_left (sep x y ne),
    (mul_eq_zero.mp he).resolve_left (sep x y ne), mul_zero, mul_zero, add_zero]

/-- Any chosen weak family at width W on sixteen distinct field sites.
The hit threshold and weak intersections are imposed only on the selected labels. -/
theorem weak_cubic {I : Type} [DecidableEq I] (D : I ↪ F) {sites : Finset I}
    (U V : W → I → F) (L : Finset Z)
    (sep : ∀ x y, x ≠ y → a x * b y - a y * b x ≠ 0)
    (low : ∀ z w, (f z w).natDegree < 4) (n : sites.card = 16)
    (large : ∀ z ∈ L, 8 ≤ (hits D sites (a z) (b z) U V (f z)).card)
    (weak : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      (hits D sites (a x) (b x) U V (f x) ∩ hits D sites (a y) (b y) U V (f y)).card ≤ 6) :
    L.card ≤ 68 := by
  apply weak_sixteen (S := fun z => hits D sites (a z) (b z) U V (f z))
    (hit_rectangle D a b U V f sep low) n _ large weak
  exact fun _ _ _ hi => ((mem_hits D).mp hi).1

#print axioms hit_rectangle
#print axioms weak_cubic

/-- A seven-site core with at most nine sections and a weak family of outsiders.
The outsiders use at least five exterior sites each. -/
theorem one_rich {I : Type} [DecidableEq I] (D : I ↪ F) {sites : Finset I}
    (U V : W → I → F) (L : Finset Z)
    (sep : ∀ x y, x ≠ y → a x * b y - a y * b x ≠ 0)
    (low : ∀ z w, (f z w).natDegree < 4) (n : sites.card = 16)
    (large : ∀ z ∈ L, 8 ≤ (hits D sites (a z) (b z) U V (f z)).card)
    (weak : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      (hits D sites (a x) (b x) U V (f x) ∩ hits D sites (a y) (b y) U V (f y)).card ≤ 6)
    (C : Finset I) (cs : C ⊆ sites) (seven : C.card = 7)
    (outside : ∀ z ∈ L, (C ∩ hits D sites (a z) (b z) U V (f z)).card ≤ 3)
    {sections : ℕ} (rich : sections ≤ 9) : L.card + sections ≤ 66 := by
  let S := fun z => hits D sites (a z) (b z) U V (f z)
  have sub : ∀ z ∈ L, S z ⊆ sites := fun _ _ _ hi => ((mem_hits D).mp hi).1
  have cap := weak_pair (S := S) (hit_rectangle D a b U V f sep low) n sub large weak
  have bound : L.card ≤ 57 := by
    apply outside_nine (sites := sites \ C) (S := fun z => S z \ C)
    · rw [card_sdiff_of_subset cs, n, seven]
    · exact fun z hz => sdiff_subset_sdiff (sub z hz) (Subset.refl _)
    · intro z hz
      have eq : S z \ C = S z \ (C ∩ S z) := by
        ext i
        simp only [mem_sdiff, mem_inter]
        tauto
      rw [eq, card_sdiff_of_subset inter_subset_right]
      have h : 8 ≤ (S z).card := large z hz
      have h' : (C ∩ S z).card ≤ 3 := outside z hz
      omega
    · intro Q hQ
      obtain ⟨hq,two⟩ := mem_powersetCard.mp hQ
      apply le_trans _ (cap Q (mem_powersetCard.mpr ⟨hq.trans sdiff_subset, two⟩))
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans sdiff_subset⟩
  omega

#print axioms one_rich

end ProximityGap.McaAnchorShortening
