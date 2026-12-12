/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Lifting a simultaneous cubic remainder to a list

The quotient locator divisor is `X * (X ^ 3 - 1)`. Negative doubling on a
dyadic group replaces one factor by two modulo the cubic. The construction
uses the congruence directly over the field and does not require the cubic
to split. The population and common labels of the tree family are external
inputs to the final theorem.
-/

namespace ProximityGap.CubicLocatorLift

open Finset Polynomial

variable {I J F : Type} [Field F]

noncomputable def loc (a : I → F) (S : Finset I) : F[X] :=
  ∏ i ∈ S, (X - C (a i))

noncomputable def denom (F : Type) [Field F] : F[X] :=
  X * (X ^ 3 - 1)

noncomputable def quotient (R L : F[X]) : F[X] :=
  (R - L) /ₘ denom F

/-- If the two children have labels `v,-v`, their parent has label `v⁻²`. -/
theorem negative_doubling (u v : F) (huv : u * v ^ 2 = 1) :
    (X ^ 3 - 1 : F[X]) ∣
      (X - C u) - (-X * C u) * ((X - C v) * (X - C (-v))) := by
  refine ⟨C u, ?_⟩
  have hC : C u * C v ^ 2 = (1 : F[X]) := by
    simpa only [map_mul, map_pow, map_one] using congrArg (C : F →+* F[X]) huv
  rw [map_neg]
  linear_combination -X * hC

/-- Joining the constant and cubic conditions works even in characteristic three. -/
theorem denom_dvd {R L : F[X]} (hz : L.eval 0 = R.eval 0)
    (hc : (X ^ 3 - 1 : F[X]) ∣ R - L) : denom F ∣ R - L := by
  obtain ⟨q, hq⟩ := hc
  have h : (X : F[X]) ∣ q := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    have he := congrArg (eval 0) hq
    simpa [hz] using he
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  rw [hq, hr, denom]
  ac_rfl

/-- A cubic root among the 512th roots is necessarily 1. -/
theorem denominator_ne_zero {a : F} (ha : a ^ 512 = 1) (h1 : a ≠ 1) :
    a * (a ^ 3 - 1) ≠ 0 := by
  apply mul_ne_zero
  · intro he
    simp [he] at ha
  · apply sub_ne_zero.mpr
    intro he
    apply h1
    calc
      a = a ^ 512 * a := by rw [ha, one_mul]
      _ = a ^ (3 * 171) := (pow_succ a 512).symm
      _ = 1 := by rw [pow_mul, he, one_pow]

/-- The numerator loses its leading term. Division saves four more degrees. -/
theorem quotient_spec {b : ℕ} (hb : 0 < b) (R L : F[X])
    (hR : R.IsMonicOfDegree (b + 4)) (hL : L.IsMonicOfDegree (b + 4))
    (hd : denom F ∣ R - L) :
    (quotient R L).natDegree < b ∧
    ∀ u : F, u * (u ^ 3 - 1) ≠ 0 →
      (quotient R L).eval u = (R.eval u - L.eval u) / (u * (u ^ 3 - 1)) := by
  have hm : (denom F).Monic :=
    monic_X.mul (monic_X_pow_sub_one (by decide : 3 ≠ 0))
  have hn : (denom F).natDegree = 4 := by
    rw [denom, natDegree_mul X_ne_zero (monic_X_pow_sub_one (by decide : 3 ≠ 0)).ne_zero,
      natDegree_X, ← C_1, natDegree_X_pow_sub_C]
  constructor
  · have := IsMonicOfDegree.natDegree_sub_lt (by omega : b + 4 ≠ 0) hR hL
    rw [quotient, natDegree_divByMonic _ hm, hn]
    omega
  · intro u hu
    have eq : denom F * quotient R L = R - L := by
      obtain ⟨q, hq⟩ := hd
      rw [quotient, hq, mul_divByMonic_cancel_left _ hm]
    apply (eq_div_iff hu).mpr
    have he := congrArg (eval u) eq
    simp only [denom, eval_mul, eval_X, eval_sub, eval_pow, eval_one] at he
    exact (mul_comm _ _).trans he

/-- A single received word serves all the locators in the family. The
ordinary fibres recover the selected set from the evaluation word, and
the exceptional fibre contributes an additional `h-1` common agreements. -/
theorem realize [Fintype I] [Fintype J] [DecidableEq F]
    (D : I × J ↪ F) (a : I ↪ F) (p : I)
    (ha : ∀ i, i ≠ p → a i * (a i ^ 3 - 1) ≠ 0)
    {h b : ℕ} (hj : Fintype.card J = h) (hh : 0 < h) (hb : 0 < b)
    (powers : ∀ i j, D (i, j) ^ h = a i)
    (family : Finset (Finset I)) (R : F[X]) (hR : R.IsMonicOfDegree (b + 4))
    (data : ∀ S ∈ family, S.card = b + 4 ∧ p ∉ S ∧ denom F ∣ R - loc a S) :
    ∃ (w : I × J → F) (P : Finset I → F[X]),
      Set.InjOn (fun S => fun x => (P S).eval (D x)) (family : Set (Finset I)) ∧
      ∀ S ∈ family, (P S).natDegree < b * h ∧
        (b + 4) * h + (h - 1) ≤ (univ.filter fun x => (P S).eval (D x) = w x).card := by
  classical
  obtain ⟨Z, _, zc⟩ := exists_subset_card_eq (s := (univ : Finset J))
    (show h - 1 ≤ univ.card by rw [card_univ, hj]; omega)
  let H : F[X] := ∏ j ∈ Z, (X - C (D (p, j)))
  have hH : H.natDegree = h - 1 := by simpa [H] using zc
  have zero (i : I) (j : J) : H.eval (D (i, j)) = 0 ↔ i = p ∧ j ∈ Z := by
    simp [H, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, D.injective.eq_iff, and_comm]
  let q (S : Finset I) := quotient R (loc a S)
  let P (S : Finset I) := H * (q S).comp (X ^ h)
  let value (i : I) (v : F) := (R.eval (a i) - v) / (a i * (a i ^ 3 - 1))
  let w (x : I × J) := H.eval (D x) * value x.1 0
  have spec (S : Finset I) (hs : S ∈ family) : (q S).natDegree < b ∧
      ∀ i, i ≠ p → (q S).eval (a i) = value i ((loc a S).eval (a i)) := by
    obtain ⟨sz, _, hd⟩ := data S hs
    have hL : (loc a S).IsMonicOfDegree (b + 4) :=
      ⟨by simpa [loc] using sz, monic_prod_X_sub_C _ _⟩
    have hq := quotient_spec hb R _ hR hL hd
    exact ⟨hq.1, fun i hi => hq.2 _ (ha i hi)⟩
  have ordinary (S : Finset I) (hs : S ∈ family) (i : I) (j : J) (hi : i ≠ p) :
      (P S).eval (D (i, j)) = w (i, j) ↔ i ∈ S := by
    have nz : H.eval (D (i, j)) ≠ 0 := by simp [zero, hi]
    simp only [P, eval_mul, eval_comp, eval_pow, eval_X, powers, (spec S hs).2 i hi]
    simp [w, nz, value, div_left_inj' (ha i hi), loc, eval_prod, Finset.prod_eq_zero_iff,
      sub_eq_zero, a.injective.eq_iff]
  refine ⟨w, P, ?_, ?_⟩
  · intro S hs T ht eq
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (hj.symm ▸ hh : 0 < Fintype.card J)
    ext i
    by_cases hi : i = p
    · subst i
      simp [(data S hs).2.1, (data T ht).2.1]
    rw [← ordinary S hs i j hi, ← ordinary T ht i j hi]
    exact iff_of_eq (congrArg (fun y => y = w (i, j)) (congrFun eq (i, j)))
  · intro S hs
    obtain ⟨sz, sp, _⟩ := data S hs
    constructor
    · apply lt_of_le_of_lt (natDegree_mul_le (p := H) (q := (q S).comp (X ^ h)))
      rw [hH, natDegree_comp, natDegree_X_pow]
      have := Nat.mul_le_mul_right h (spec S hs).1
      rw [Nat.succ_mul] at this
      omega
    let A := S ×ˢ (univ : Finset J)
    let B := ({p} : Finset I) ×ˢ Z
    have cab : Disjoint A B := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h h'
      have hip : i = p := mem_singleton.mp (mem_product.mp h').1
      subst i
      exact sp (mem_product.mp h).1
    have hcard : (A ∪ B).card = (b + 4) * h + (h - 1) := by
      rw [card_union_of_disjoint cab]
      simp [A, B, sz, hj, zc]
    rw [← hcard]
    apply card_le_card
    rintro ⟨i, j⟩ hmem
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hmem with ha' | hb'
    · have hi := (mem_product.mp ha').1
      exact (ordinary S hs i j (fun h => sp (h ▸ hi))).2 hi
    · have hip := mem_singleton.mp (mem_product.mp hb').1
      have hz := (zero i j).mpr ⟨hip, (mem_product.mp hb').2⟩
      simp [P, w, hz]

#print axioms negative_doubling
#print axioms denom_dvd
#print axioms denominator_ne_zero
#print axioms quotient_spec
#print axioms realize

private theorem count_errors {x y : ℕ} (hits : 132 * 2097152 + (2097152 - 1) ≤ x)
    (total : x + y = 512 * 2097152) : y ≤ 794820609 := by
  omega

/-- The quarter-rate failure count from a population and a joint label.
All codewords in the resulting list are distinct as functions on the grid. -/
theorem quarter [Fintype I] [Fintype J] [DecidableEq F]
    (D : I × J ↪ F) (a : I ↪ F) (p : I) (hp : a p = 1)
    (ha : ∀ i, a i ^ 512 = 1) (hi : Fintype.card I = 512)
    (hj : Fintype.card J = 2097152) (powers : ∀ i j, D (i, j) ^ 2097152 = a i)
    (sets : Finset (Finset I)) (label : Finset I → Fin 512)
    (pop : 780065740149614783437684101026995903093214576 ≤ sets.card)
    (data : ∀ S ∈ sets, S.card = 132 ∧ p ∉ S)
    (same : ∀ S ∈ sets, ∀ T ∈ sets, label S = label T → denom F ∣ loc a S - loc a T) :
    ∃ (w : I × J → F) (words : Finset (I × J → F)),
      1523565898729716373901726759818351373228935 ≤ words.card ∧
      ∀ v ∈ words, (∃ P : F[X], P.natDegree < 268435456 ∧ ∀ x, v x = P.eval (D x)) ∧
        (univ.filter fun x => v x ≠ w x).card ≤ 794820609 := by
  classical
  have hnum : (univ : Finset (Fin 512)).card *
      1523565898729716373901726759818351373228934 < sets.card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨v, _, hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := label) (fun _ _ => mem_univ _) hnum
  let family := sets.filter fun S => label S = v
  have hcount : 1523565898729716373901726759818351373228935 ≤ family.card := hv
  have hpos : 0 < family.card :=
    lt_of_lt_of_le (by decide : 0 < 1523565898729716373901726759818351373228935) hcount
  obtain ⟨R, hR⟩ := card_pos.mp hpos
  obtain ⟨hr, er⟩ := mem_filter.mp hR
  have mon : (loc a R).IsMonicOfDegree (128 + 4) :=
    ⟨by simpa [loc] using (data R hr).1, monic_prod_X_sub_C _ _⟩
  have hn (i : I) (h : i ≠ p) : a i * (a i ^ 3 - 1) ≠ 0 :=
    denominator_ne_zero (ha i) (by rw [← hp]; exact a.injective.ne h)
  have hd (S : Finset I) (hs : S ∈ family) :
      S.card = 128 + 4 ∧ p ∉ S ∧ denom F ∣ loc a R - loc a S := by
    obtain ⟨hs', es⟩ := mem_filter.mp hs
    exact ⟨(data S hs').1, (data S hs').2, same R hr S hs' (er.trans es.symm)⟩
  obtain ⟨w, P, inj, valid⟩ := realize D a p hn hj (by decide) (by decide : 0 < 128)
    powers family (loc a R) mon hd
  refine ⟨w, family.image (fun S x => (P S).eval (D x)), ?_, ?_⟩
  · rwa [card_image_iff.mpr inj]
  · intro v hv'
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hv'
    obtain ⟨deg, hits⟩ := valid S hs
    refine ⟨⟨P S, deg, fun _ => rfl⟩, ?_⟩
    have total := card_filter_add_card_filter_not (s := (univ : Finset (I × J)))
      (fun x => (P S).eval (D x) = w x)
    rw [card_univ, Fintype.card_prod, hi, hj] at total
    exact count_errors hits total

#print axioms quarter

end ProximityGap.CubicLocatorLift
