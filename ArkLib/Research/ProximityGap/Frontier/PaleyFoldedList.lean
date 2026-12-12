/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paley rows and scalar Reed–Solomon lists

For the indicated affine family a support at the first agreement count
above the dimension is determined by one root sum. The direction cannot
be explained on such a support by any message of degree below the dimension.
-/

namespace ProximityGap.PaleyFoldedList

open Finset Polynomial

section Field

variable {F : Type*} [Field F]

/-- Received polynomial on the folded line. -/
noncomputable def received (k : ℕ) (a : F) : F[X] := X ^ (k + 1) - C a * X ^ k

/-- Candidate message indexed by an agreement support. -/
noncomputable def candidate (k : ℕ) (a : F) (T : Finset F) : F[X] :=
  received k a - ∏ z ∈ T, (X - C z)

theorem agrees (k : ℕ) (a : F) (T : Finset F) (x : F) :
    (candidate k a T).eval x = (received k a).eval x ↔ x ∈ T := by
  classical
  simp [candidate, eval_prod, prod_eq_zero_iff, sub_eq_zero]

private theorem deg {k : ℕ} (a : F) (T : Finset F) (ht : T.card = k + 1) :
    (candidate k a T).natDegree ≤ k := by
  let P : F[X] := ∏ z ∈ T, (X - C z)
  have hP : P.natDegree = k + 1 := by simp [P, ht]
  have hm : P.Monic := monic_prod_X_sub_C _ _
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have h : k ≠ i := by omega
  simp only [candidate, received, coeff_sub, coeff_C_mul, coeff_X_pow]
  change (_ - _ * _) - P.coeff i = 0
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with e | e
  · subst i
    have htop := hm.coeff_natDegree
    rw [hP] at htop
    simp [htop]
  · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt e)]
    simp [h.symm, e.ne']

theorem support {k : ℕ} (hk : 0 < k) (a : F) (T : Finset F) (ht : T.card = k + 1)
    (f : F[X]) :
    (f.natDegree < k ∧ ∀ x ∈ T, f.eval x = (received k a).eval x) ↔
      f = candidate k a T ∧ ∑ x ∈ T, x = a := by
  have hd := deg a T ht
  have hc : (candidate k a T).coeff k = (∑ x ∈ T, x) - a := by
    have hp := prod_X_sub_C_coeff_card_pred T (fun x => x) (by omega)
    rw [ht, Nat.add_sub_cancel] at hp
    simp [candidate, received, hp, coeff_X_pow]
    ring
  constructor
  · rintro ⟨hf, he⟩
    have eq : f = candidate k a T := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ T
      · exact fun x hx => (he x hx).trans ((agrees k a T x).mpr hx).symm
      · omega
    subst f
    exact ⟨rfl, sub_eq_zero.mp (hc.symm.trans (coeff_eq_zero_of_natDegree_lt hf))⟩
  · rintro ⟨rfl, ha⟩
    refine ⟨lt_of_le_of_ne hd ?_, fun x hx => (agrees k a T x).mpr hx⟩
    intro he
    have hz : (candidate k a T).leadingCoeff = 0 := by
      rw [leadingCoeff, he, hc, ha, sub_self]
    rw [leadingCoeff_eq_zero.mp hz, natDegree_zero] at he
    omega

/-- The coefficient of the folding parameter has no joint explanation. -/
theorem no_direction {k : ℕ} (T : Finset F) (ht : T.card = k + 1) (f : F[X])
    (hf : f.natDegree < k) : ¬ ∀ x ∈ T, f.eval x = x ^ k := by
  intro he
  have eq : f = X ^ k := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ T
    · simpa using he
    · rw [natDegree_X_pow]
      omega
  rw [eq, natDegree_X_pow] at hf
  exact (lt_irrefl k) hf

end Field

/-- A support omits the roots in S, uses the markers in J, and includes the
origin exactly when b = 1. The field congruence forces one marker and one omission. -/
theorem one_swap {p n u x b : ℕ} (hp : (13 * n + 12) * u < p)
    (hx : 1 ≤ x) (hxu : x ≤ u) (hb : b ≤ 1)
    (S J : Finset ℕ) (hs : ∀ s ∈ S, s ≤ 6 * u)
    (hj : ∀ y ∈ J, 1 ≤ y ∧ y ≤ u) (hn : J.card ≤ n)
    (hc : S.card + 1 = J.card + b) :
    (((∑ s ∈ S, s) + 12 * u : ℕ) : ZMod p) =
      (((∑ y ∈ J, (12 * u + y)) + x : ℕ) : ZMod p) ↔
      b = 1 ∧ ∃ y, J = {y} ∧ S = {x + y} := by
  have hsj : S.card ≤ J.card := by omega
  have hsu : ∑ s ∈ S, s ≤ J.card * (6 * u) := by
    calc
      _ ≤ ∑ _s ∈ S, 6 * u := sum_le_sum hs
      _ = S.card * (6 * u) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hsj
  have hju : ∑ y ∈ J, (12 * u + y) ≤ J.card * (13 * u) := by
    calc
      _ ≤ ∑ _y ∈ J, 13 * u :=
        sum_le_sum fun y hy => by have := hj y hy; omega
      _ = _ := by simp
  have hme := Nat.mul_le_mul_right u hn
  have hleft : (∑ s ∈ S, s) + 12 * u < p := by nlinarith
  have hright : (∑ y ∈ J, (12 * u + y)) + x < p := by nlinarith
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hleft, Nat.mod_eq_of_lt hright]
  constructor
  · intro he
    have hjl : J.card * (12 * u) ≤ ∑ y ∈ J, (12 * u + y) := by
      simpa using (sum_le_sum (s := J) (f := fun _ => 12 * u)
        (g := fun y => 12 * u + y) fun _ _ => Nat.le_add_right _ _)
    have hsmall : J.card < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_right u h
      nlinarith
    have hpos : J.card ≠ 0 := by
      intro h
      rw [card_eq_zero.mp h, sum_empty] at he
      omega
    obtain ⟨y, hy⟩ := card_eq_one.mp (show J.card = 1 by omega)
    have hyl := hj y (by simp [hy])
    rw [hy, sum_singleton] at he
    have hsc : S.card ≠ 0 := by
      intro h
      rw [card_eq_zero.mp h, sum_empty] at he
      omega
    obtain ⟨s, hss⟩ := card_eq_one.mp (show S.card = 1 by omega)
    rw [hss, sum_singleton] at he
    exact ⟨by omega, y, hy, hss.trans (by rw [show s = x + y by omega])⟩
  · rintro ⟨_, y, rfl, rfl⟩
    simp only [sum_singleton]
    omega

/-- For a choice of omitted roots S, selected markers J and an optional zero I,
the scalar agreement test is equivalent to one labelled swap. -/
theorem labelled_support {p n u x : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (hp : (13 * n + 12) * u < p) (hx : 1 ≤ x) (hxu : x ≤ u)
    (R S J I : Finset ℕ) (hk : 0 < R.card)
    (hr : ∀ s ∈ R, 1 ≤ s ∧ s ≤ 6 * u) (hs : S ⊆ R)
    (hj : ∀ y ∈ J, 1 ≤ y ∧ y ≤ u) (hcj : J.card ≤ n)
    (hi : I ⊆ {0}) (hc : S.card + 1 = J.card + I.card)
    (f : (ZMod p)[X]) :
    let T := ((R \ S) ∪ J.image (fun y => 12 * u + y) ∪ I).image
      (fun z : ℕ => (z : ZMod p))
    let a := (((∑ z ∈ R, z) + 12 * u : ℕ) : ZMod p) - x
    (f.natDegree < R.card ∧ ∀ z ∈ T, f.eval z = (received R.card a).eval z) ↔
      f = candidate R.card a T ∧ I.card = 1 ∧ ∃ y, J = {y} ∧ S = {x + y} := by
  let M := J.image (fun y => 12 * u + y)
  let A := ((R \ S) ∪ M) ∪ I
  have hM : ∀ z ∈ M, 12 * u < z ∧ z ≤ 13 * u := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have := hj y hy
    omega
  have hI : ∀ i ∈ I, i = 0 := fun _ h => mem_singleton.mp (hi h)
  have hd : Disjoint (R \ S) M := by
    refine disjoint_left.mpr fun z h h' => ?_
    have := hr z (mem_sdiff.mp h).1
    have := hM z h'
    omega
  have he : Disjoint ((R \ S) ∪ M) I := by
    refine disjoint_left.mpr fun z h h' => ?_
    have := hI z h'
    rcases mem_union.mp h with h | h
    · have := hr z (mem_sdiff.mp h).1
      omega
    · have := hM z h
      omega
  have hl : 13 * u < p := by nlinarith
  have ha : ∀ z ∈ A, z < p := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with h | h
      · have := hr z (mem_sdiff.mp h).1
        omega
      · have := hM z h
        omega
    · have := hI z h
      omega
  have hinj : Set.InjOn (fun z : ℕ => (z : ZMod p)) A := by
    intro z hz w hw eq
    exact (ZMod.val_natCast_of_lt (ha z hz)).symm.trans
      ((congrArg ZMod.val eq).trans (ZMod.val_natCast_of_lt (ha w hw)))
  have hm : Function.Injective (fun y : ℕ => 12 * u + y) :=
    fun _ _ h => Nat.add_left_cancel h
  have hcard : (A.image (fun z : ℕ => (z : ZMod p))).card = R.card + 1 := by
    rw [card_image_of_injOn hinj]
    unfold A
    rw [card_union_of_disjoint he,
      card_union_of_disjoint hd, card_sdiff_of_subset hs,
      show M.card = J.card from card_image_of_injective _ hm]
    have := card_le_card hs
    omega
  have hsum : (∑ z ∈ A, z) + ∑ z ∈ S, z =
      (∑ z ∈ R, z) + ∑ y ∈ J, (12 * u + y) := by
    have hzero : ∑ z ∈ I, z = 0 := sum_eq_zero hI
    have hjs : ∑ z ∈ M, z = ∑ y ∈ J, (12 * u + y) := sum_image hm.injOn
    unfold A
    rw [sum_union he, sum_union hd, hzero, hjs]
    have := sum_sdiff hs (f := fun z => z)
    omega
  have hmod := congrArg (fun v : ℕ => (v : ZMod p)) hsum
  have hb : I.card ≤ 1 := (card_le_card hi).trans (by simp)
  have hcrit := one_swap hp hx hxu hb S J (fun s h => (hr s (hs h)).2) hj hcj hc
  dsimp only
  rw [support hk _ _ hcard, sum_image hinj, ← hcrit]
  refine and_congr_right fun _ => ?_
  simp only [Nat.cast_add, Nat.cast_sum] at hmod ⊢
  constructor
  · intro h
    linear_combination hmod - h
  · intro h
    linear_combination hmod - h

section List

variable {p : ℕ} [Fact p.Prime]

private def sites (p u : ℕ) (R S J I : Finset ℕ) : Finset (ZMod p) :=
  ((R \ S) ∪ J.image (fun y => 12 * u + y) ∪ I).image (fun z : ℕ => (z : ZMod p))

private def target (p u x : ℕ) (R : Finset ℕ) : ZMod p :=
  (((∑ z ∈ R, z) + 12 * u : ℕ) : ZMod p) - x

/-- A message with k+1 hits, with its support parametrized by omitted roots,
chosen markers and the optional origin. -/
def Listed (u x : ℕ) (R W : Finset ℕ) (f : (ZMod p)[X]) : Prop :=
  ∃ S J I : Finset ℕ, S ⊆ R ∧ J ⊆ W ∧ I ⊆ {0} ∧ S.card + 1 = J.card + I.card ∧
    f.natDegree < R.card ∧ ∀ z ∈ sites p u R S J I,
      f.eval z = (received R.card (target p u x R)).eval z

private theorem marker {u x y w : ℕ} {R : Finset ℕ}
    (hl : 13 * u < p) (hr : ∀ s ∈ R, 1 ≤ s ∧ s ≤ 6 * u)
    (hy : 1 ≤ y ∧ y ≤ u) (hw : 1 ≤ w ∧ w ≤ u) :
    ((↑(12 * u + w : ℕ) : ZMod p) ∈ sites p u R {x + y} {y} {0}) ↔ w = y := by
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := mem_image.mp h
    have hsmall : s ≤ 6 * u ∨ s = 12 * u + y := by
      rcases mem_union.mp hs with h₁ | h₁
      · rcases mem_union.mp h₁ with h₂ | h₂
        · exact Or.inl (hr s (mem_sdiff.mp h₂).1).2
        · exact Or.inr (by simpa using h₂)
      · simp only [mem_singleton] at h₁
        omega
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : s < p),
      Nat.mod_eq_of_lt (by omega : 12 * u + w < p)] at he
    omega
  · rintro rfl
    exact mem_image.mpr ⟨_, mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨_, mem_singleton_self _, rfl⟩)), rfl⟩

/-- Each admissible marker counts a different polynomial, including for an empty list. -/
theorem list_count {u x : ℕ} (R W : Finset ℕ)
    (hp : (13 * W.card + 12) * u < p) (hw : 1 ≤ W.card)
    (hx : 1 ≤ x) (hxu : x ≤ u) (hk : 0 < R.card)
    (hr : ∀ s ∈ R, 1 ≤ s ∧ s ≤ 6 * u) (hW : ∀ y ∈ W, 1 ≤ y ∧ y ≤ u) :
    ∃ L : Finset ((ZMod p)[X]), (∀ f, f ∈ L ↔ Listed u x R W f) ∧
      L.card = (W.filter (fun y => x + y ∈ R)).card := by
  classical
  let T := fun y => sites p u R {x + y} {y} {0}
  let a := target p u x R
  let g := fun y => candidate R.card a (T y)
  let B := W.filter (fun y => x + y ∈ R)
  refine ⟨B.image g, ?_, card_image_of_injOn ?_⟩
  · intro f
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨hyW, hyR⟩ := mem_filter.mp hy
      have hs : ({x + y} : Finset ℕ) ⊆ R := singleton_subset_iff.mpr hyR
      have hj : ({y} : Finset ℕ) ⊆ W := singleton_subset_iff.mpr hyW
      refine ⟨_, _, {0}, hs, hj, Subset.rfl, by simp, ?_⟩
      exact (labelled_support hw hp hx hxu R _ _ {0} hk hr hs
        (fun j h => hW j (hj h)) (card_le_card hj) Subset.rfl (by simp) (g y)).mpr
          ⟨rfl, by simp, y, rfl, rfl⟩
    · rintro ⟨S, J, I, hs, hj, hi, hc, hf⟩
      obtain ⟨he, hi', y, rfl, rfl⟩ := (labelled_support hw hp hx hxu R S J I hk hr hs
        (fun j h => hW j (hj h)) (card_le_card hj) hi hc f).mp hf
      have hI : I = {0} := eq_of_subset_of_card_le hi (by simp [hi'])
      subst I
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨singleton_subset_iff.mp hj,
        singleton_subset_iff.mp hs⟩, he.symm⟩
  · intro y hy w hw' he
    have hl : 13 * u < p := by nlinarith
    have hy' := hW y (mem_filter.mp hy).1
    have hw'' := hW w (mem_filter.mp hw').1
    let z : ZMod p := ↑(12 * u + y : ℕ)
    have hm : z ∈ T y := (marker hl hr hy' hy').mpr rfl
    have hv : (g y).eval z = (received R.card a).eval z :=
      (agrees R.card a (T y) z).mpr hm
    rw [he] at hv
    exact (marker hl hr hw'' hy').mp ((agrees R.card a (T w) z).mp hv)

/-- For the prescribed quadratic roots the centered scalar list count is
exactly the internal Paley row, including the entry at the challenge itself. -/
theorem paley_row {u x : ℕ} (R W : Finset ℕ)
    (hp : (13 * W.card + 12) * u < p) (hw : 1 ≤ W.card)
    (hx : 1 ≤ x) (hxu : x ≤ u) (hk : 0 < R.card)
    (hr : ∀ s ∈ R, 1 ≤ s ∧ s ≤ 6 * u) (hW : ∀ y ∈ W, 1 ≤ y ∧ y ≤ u)
    (hD : ∀ s : ℕ, 1 ≤ s → s ≤ 2 * u → (s ∈ R ↔ IsSquare (s : ZMod p))) :
    ∃ L : Finset ((ZMod p)[X]), (∀ f, f ∈ L ↔ Listed u x R W f) ∧
      2 * (L.card : ℤ) - W.card =
        ∑ y ∈ W, quadraticChar (ZMod p) ((x : ZMod p) + y) := by
  obtain ⟨L, hL, hcount⟩ := list_count R W hp hw hx hxu hk hr hW
  refine ⟨L, hL, ?_⟩
  have hu : 2 * u < p := by nlinarith
  have hval (y : ℕ) (hy : y ∈ W) :
      quadraticChar (ZMod p) ((x : ZMod p) + y) =
        (if x + y ∈ R then (2 : ℤ) else 0) - 1 := by
    have := hW y hy
    have h := hD (x + y) (by omega) (by omega)
    rw [← Nat.cast_add]
    split_ifs with hs
    · have hz : ((x + y : ℕ) : ZMod p) ≠ 0 := by
        intro he
        have hv := congrArg ZMod.val he
        rw [ZMod.val_natCast_of_lt (by omega : x + y < p), ZMod.val_zero] at hv
        omega
      rw [(quadraticChar_one_iff_isSquare hz).mpr (h.mp hs)]
      decide
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr (mt h.mpr hs)]
      decide
  rw [sum_congr rfl hval, sum_sub_distrib, ← sum_filter, hcount]
  simp [mul_comm]

#print axioms paley_row

end List

#print axioms list_count
#print axioms labelled_support
#print axioms one_swap
#print axioms support
#print axioms no_direction

end ProximityGap.PaleyFoldedList
