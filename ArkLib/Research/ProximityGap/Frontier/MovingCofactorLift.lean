/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A common residue with moving cofactors

The indexing family contains distinct corrected products. A support only
certifies agreements. Extra roots of the cofactor are harmless, even on
the grid. The construction specializes to the fixed cubic lift.
-/

namespace ProximityGap.MovingCofactorLift

open Finset Polynomial

variable {I J F : Type} [Field F]

/-- Monicity saves one degree and a common residue saves the divisor degree. -/
theorem quotient_spec {m r : ℕ} (hm : 0 < m) {D R L : F[X]}
    (hD : D.IsMonicOfDegree r) (hR : R.IsMonicOfDegree (m + r))
    (hL : L.IsMonicOfDegree (m + r)) (hd : D ∣ R - L) :
    ((R - L) /ₘ D).natDegree < m ∧ D * ((R - L) /ₘ D) = R - L := by
  constructor
  · have := IsMonicOfDegree.natDegree_sub_lt (by omega : m + r ≠ 0) hR hL
    rw [natDegree_divByMonic _ hD.2, hD.1]
    omega
  · obtain ⟨q, hq⟩ := hd
    rw [hq, mul_divByMonic_cancel_left _ hD.2]

/-- Lift distinct corrected products to distinct evaluated polynomials in
one ball. The hypothesis on each support only requires the selected
fibres to consist of roots away from poles. -/
theorem realize [Fintype I] [Fintype J] [DecidableEq F]
    (grid : I × J ↪ F) (a : I ↪ F) (p : I)
    {h m d l : ℕ} (hj : Fintype.card J = h) (hh : 0 < h) (hm : 0 < m)
    (hmI : m ≤ Fintype.card I) (powers : ∀ i j, grid (i, j) ^ h = a i)
    (family : Finset F[X]) (D R : F[X]) (hD : D.IsMonicOfDegree (d + l))
    (hR : R.IsMonicOfDegree (m + (d + l)))
    (data : ∀ L ∈ family, L.IsMonicOfDegree (m + (d + l)) ∧ D ∣ R - L ∧
      ∃ S : Finset I, S.card = m + d ∧ p ∉ S ∧
        ∀ i ∈ S, L.eval (a i) = 0 ∧ D.eval (a i) ≠ 0) :
    ∃ (w : I × J → F) (P : F[X] → F[X]),
      Set.InjOn (fun L => fun x => (P L).eval (grid x)) (family : Set F[X]) ∧
      ∀ L ∈ family, (P L).natDegree < m * h ∧
        (m + d) * h + (h - 1) ≤ (univ.filter fun x => (P L).eval (grid x) = w x).card := by
  classical
  obtain ⟨Z, _, zc⟩ := exists_subset_card_eq (s := (univ : Finset J))
    (show h - 1 ≤ univ.card by rw [card_univ, hj]; omega)
  let H : F[X] := ∏ j ∈ Z, (X - C (grid (p, j)))
  have hH : H.natDegree = h - 1 := by simpa [H] using zc
  have zero (i : I) (j : J) : H.eval (grid (i, j)) = 0 ↔ i = p ∧ j ∈ Z := by
    simp [H, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, grid.injective.eq_iff, and_comm]
  let q (L : F[X]) := (R - L) /ₘ D
  let P (L : F[X]) := H * (q L).comp (X ^ h)
  let w (x : I × J) := H.eval (grid x) * (R.eval (a x.1) / D.eval (a x.1))
  have spec (L) (hl : L ∈ family) : (q L).natDegree < m ∧ D * q L = R - L :=
    quotient_spec hm hD hR (data L hl).1 (data L hl).2.1
  refine ⟨w, P, ?_, ?_⟩
  · intro L hL M hM eq
    obtain ⟨j, _, hj'⟩ := exists_of_ssubset
      (show Z ⊂ (univ : Finset J) from
        ⟨subset_univ _, fun h => by
          have := card_le_card h
          rw [card_univ, hj] at this
          omega⟩)
    have same : q L = q M := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := a) a.injective
      · intro i
        have nz : H.eval (grid (i, j)) ≠ 0 := by simp [zero, hj']
        have e := congrFun eq (i, j)
        simp only [P, eval_mul, eval_comp, eval_pow, eval_X, powers] at e
        exact mul_left_cancel₀ nz e
      · exact lt_of_lt_of_le (max_lt (spec L hL).1 (spec M hM).1) hmI
    have e := (spec L hL).2
    rw [same, (spec M hM).2] at e
    exact (sub_right_inj.mp e).symm
  · intro L hL
    obtain ⟨S, sz, sp, roots⟩ := (data L hL).2.2
    constructor
    · apply lt_of_le_of_lt (natDegree_mul_le (p := H) (q := (q L).comp (X ^ h)))
      rw [hH, natDegree_comp, natDegree_X_pow]
      have := Nat.mul_le_mul_right h (spec L hL).1
      rw [Nat.succ_mul] at this
      omega
    let A := S ×ˢ (univ : Finset J)
    let B := ({p} : Finset I) ×ˢ Z
    have cab : Disjoint A B := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ hi hi'
      have hip : i = p := mem_singleton.mp (mem_product.mp hi').1
      subst i
      exact sp (mem_product.mp hi).1
    have hcard : (A ∪ B).card = (m + d) * h + (h - 1) := by
      rw [card_union_of_disjoint cab]
      simp [A, B, sz, hj, zc]
    rw [← hcard]
    apply card_le_card
    rintro ⟨i, j⟩ hmem
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hmem with ha | hb
    · obtain ⟨hl, hd⟩ := roots i (mem_product.mp ha).1
      have he := congrArg (eval (a i)) (spec L hL).2
      simp only [eval_mul, eval_sub, hl, sub_zero] at he
      have hq : (q L).eval (a i) = R.eval (a i) / D.eval (a i) :=
        (eq_div_iff hd).mpr ((mul_comm _ _).trans he)
      simp only [P, w, eval_mul, eval_comp, eval_pow, eval_X, powers, hq]
    · obtain ⟨hi, hj'⟩ := mem_product.mp hb
      have hz := (zero i j).mpr ⟨mem_singleton.mp hi, hj'⟩
      simp [P, w, hz]

/-- Scalar consequence of the two jets of a corrected product. -/
theorem jets {a b x y u v : F} (ha : a ≠ 0) (h₀ : a * x = a * y)
    (h₁ : b * x + a * u = b * y + a * v) : x = y ∧ u = v := by
  have h := mul_left_cancel₀ ha h₀
  rw [h] at h₁
  exact ⟨h, mul_left_cancel₀ ha (add_left_cancel h₁)⟩

/-- The BLS counting input is a separate written argument and exact replay. -/
theorem jet_budget {M classes : ℕ} (hclasses : classes ≤ 36475)
    (h : M ≤ classes * (33005217941479444053661277937900 * 64 * 2)) :
    M ≤ 154095187621958656428822154526901524485 := by omega

/-- A profile is charged once, at the weight of its cheapest mask.
A nonincreasing price permits replacing cumulative counts by upper bounds. -/
theorem cumulative {a c p : ℕ → ℕ} (zero : c 0 = 0)
    (hc : ∀ i, c i ≤ c (i + 1)) (hp : ∀ i, p (i + 1) ≤ p i)
    (h : ∀ i, ∑ j ∈ range i, a j ≤ c i) (n : ℕ) :
    (∑ i ∈ range n, a i * p i) + (c n - ∑ i ∈ range n, a i) * p n ≤
      ∑ i ∈ range n, (c (i + 1) - c i) * p i := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    have hs := h (n + 1)
    rw [sum_range_succ] at hs
    have he : a n + (c (n + 1) - (∑ i ∈ range n, a i) - a n) =
        (c n - ∑ i ∈ range n, a i) + (c (n + 1) - c n) := by
      have := h n
      have := hc n
      omega
    rw [← Nat.sub_sub]
    apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hp n)) _)
    rw [add_assoc, ← add_mul, he, add_mul, ← add_assoc]
    exact Nat.add_le_add_right ih _

/-- These two bounds use the new cumulative profile estimate and the
order-512 reduction after at most twelve unpaired sites, respectively. -/
theorem moving_budgets {m n : ℕ}
    (hm : m ≤ 5093564 * 30252919288735134282110333181724)
    (hn : n ≤ 512 * 276016907177766524332060268085306540) :
    m ≤ 154095187621958656428822154526901524485 ∧
    n ≤ 154095187621958656428822154526901524485 ∧
    Nat.choose 258 3 ≤ 5093564 := by
  have h₂ := Nat.add_one_mul_choose_eq 256 1
  rw [Nat.choose_one_right] at h₂
  have h₃ := Nat.add_one_mul_choose_eq 257 2
  rw [show 256 + 1 = (257 : ℕ) by rfl, show 1 + 1 = (2 : ℕ) by rfl] at h₂
  rw [show 257 + 1 = (258 : ℕ) by rfl, show 2 + 1 = (3 : ℕ) by rfl] at h₃
  exact ⟨by omega, by omega, by omega⟩

/-- With the opposite-pole counts for each of the three bands supplied,
an overflow needs a support with at least four and at most 24 pairs.
The middle band here has 18 singletons. A single small target and at
most three large targets pay its charge. -/
theorem opposite_budget {few many middle small large count : ℕ}
    (hf : few ≤ 129762556293443271627580938654788385792)
    (hm : many ≤ 934426781058517269564826215274442240)
    (hs : small ≤ 24116) (hl : large ≤ 2793)
    (hmid : middle ≤ 636102616812081705326284447033600 * (small + 3 * large))
    (hc : count ≤ few + middle + many) :
    count ≤ 151367137607810383911723377976419660032 ∧
    count < 154095187621958656428822154526901524485 := by
  omega

theorem targets :
    2^30 - ((128 + 3) * 2^22 + (2^22 - 1)) = (520093697 : ℕ) ∧
    2^30 - ((64 + 4) * 2^21 + (2^21 - 1)) = (929038337 : ℕ) := by decide

#print axioms quotient_spec
#print axioms realize
#print axioms jets
#print axioms jet_budget
#print axioms cumulative
#print axioms moving_budgets
#print axioms opposite_budget
#print axioms targets

end ProximityGap.MovingCofactorLift
