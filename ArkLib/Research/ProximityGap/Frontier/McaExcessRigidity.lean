/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaUniquePair

/-! # Rigidity at a maximum of total agreement above the dimension

Omit a parameter giving the largest joint agreement set. Every
other deletion costs at most the size of this set minus k. Except
for a small affine family, these costs are covered by gains at the
other parameters. All scores and comparisons are integral.
-/

set_option autoImplicit false
namespace ProximityGap.McaExcessRigidity
open Finset McaUniquePair

variable {I F X : Type} [Fintype I] [Fintype F]

open Classical in
/-- Each label has one budget of misses. The number gained at a
parameter is reduced by the entire new excess if the label is lost. -/
noncomputable def change (s k : ℕ) (u : F → ℕ) (lost : F → Prop) (a : F) : ℤ :=
  (u a - s : ℕ) - if lost a then (↑(u a) - k : ℤ) else 0

omit [Fintype F] in
open Classical in
/-- At most one debit is charged to each row. -/
theorem debit (u : F → ℕ) (lost : F → Prop)
    (one : ∀ a b, lost a → lost b → a = b)
    (k m : ℕ) (km : k ≤ m) (top : ∀ a, lost a → u a ≤ m)
    (A : Finset F) :
    (∑ a ∈ A, if lost a then (↑(u a) - k : ℤ) else 0) ≤ (m : ℤ) - k := by
  by_cases h : ∃ a ∈ A, lost a
  · obtain ⟨a,ha,hl⟩ := h
    rw [← add_sum_erase A _ ha]
    have eq : ∑ b ∈ A.erase a, (if lost b then (↑(u b) - k : ℤ) else 0) = 0 := by
      apply sum_eq_zero
      intro b hb
      exact ite_eq_right (fun h' => (mem_erase.mp hb).1 (one b a h' hl))
    rw [eq, add_zero, ite_eq_left hl]
    have := top a hl
    omega
  have eq : ∑ a ∈ A, (if lost a then (↑(u a) - k : ℤ) else 0) = 0 :=
    sum_eq_zero fun a ha => ite_eq_right (fun h' => h ⟨a,ha,h'⟩)
  rw [eq]
  omega

open Classical in
/-- If the score at the omitted parameter is small, or the label
is lost there, the other parameters pay at least one unit. -/
theorem row (s k m n : ℕ) (u : F → ℕ) (lost : F → Prop) (z : F)
    (one : ∀ a b, lost a → lost b → a = b)
    (km : k ≤ m) (mn : m < n) (top : ∀ a, lost a → u a ≤ m)
    (inc : s ≤ u z) (total : (∑ a, (u a - s)) + s = n) :
    let g := ∑ a ∈ univ.erase z, change s k u lost a
    (k : ℤ) - n ≤ g ∧ (u z + m < n + k ∨ lost z → 1 ≤ g) := by
  let A := univ.erase z
  have t := add_sum_erase univ (fun a => u a - s) (mem_univ z)
  have hits : (∑ a ∈ A, (↑(u a - s : ℕ) : ℤ)) + u z = (n : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ a ∈ univ.erase z, (u a - s)) + u z = n by omega)
  have cost := debit u lost one k m km top A
  have none (hz : lost z) :
      ∑ a ∈ A, (if lost a then (↑(u a) - k : ℤ) else 0) = 0 :=
    sum_eq_zero fun a ha => ite_eq_right (fun h' => (mem_erase.mp ha).1 (one a z h' hz))
  dsimp only [change]
  rw [sum_sub_distrib]
  have pos := sum_nonneg (s := A) (fun a _ => Int.natCast_nonneg (u a - s))
  unfold A at *
  constructor
  · omega
  rintro (h | h)
  · omega
  have := top z h
  rw [none h]
  omega

omit [Fintype F] in
/-- Sum the gain in both orders with a per-label exceptional set. -/
theorem aggregate (k n : ℕ) (kn : k ≤ n)
    (many : n * (n - k + 1) < Fintype.card I)
    (g : I → F → ℤ) (A : Finset F) (E : Finset I) (small : E.card ≤ n)
    (normal : ∀ i ∉ E, 1 ≤ ∑ a ∈ A, g i a)
    (all : ∀ i, (k : ℤ) - n ≤ ∑ a ∈ A, g i a)
    (maximal : ∀ a, (∑ i, g i a) ≤ 0) : False := by
  classical
  have total : (∑ i, ∑ a ∈ A, g i a) ≤ 0 := by
    rw [sum_comm]
    exact sum_nonpos fun a _ => maximal a
  have lb : (∑ i, (1 - if i ∈ E then (↑(n - k + 1 : ℕ) : ℤ) else 0)) ≤
      ∑ i, ∑ a ∈ A, g i a := by
    refine sum_le_sum fun i _ => ?_
    by_cases h : i ∈ E
    · rw [ite_eq_left h]
      have := all i
      omega
    · simpa [h] using normal i h
  rw [sum_sub_distrib, ← sum_filter] at lb
  have filt : univ.filter (fun i => i ∈ E) = E := by ext; simp
  rw [filt] at lb
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at lb
  have short : E.card * (n - k + 1) < Fintype.card I :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ small) many
  rw [← Nat.cast_mul] at lb
  omega


variable [Field F] [Fintype X]

omit [Fintype F] in
open Classical in
/-- At one parameter, the surviving labels whose masks meet the
joint set in k sites lie on an affine line of messages. Each
needs a different discrepancy site outside that joint set. -/
theorem exceptions (C : Submodule F (X → F)) (k : ℕ)
    (uniq : ∀ p ∈ C, ∀ q ∈ C, ∀ B : Finset X,
      k ≤ B.card → (∀ x ∈ B, p x = q x) → p = q)
    (t : I → F) (inj : Function.Injective t)
    (u v : X → F) (h : I → X → F) (U : I → Finset X)
    (hh : ∀ i, h i ∈ C)
    (fit : ∀ i, ∀ x ∈ U i, h i x = u x + t i * v x)
    (T : Finset X) (good : Joint C u v T) :
    (univ.filter fun i => Fintype.card X + k ≤ (U i).card + T.card ∧
      ¬ Joint C u v (U i)).card ≤ Fintype.card X := by
  obtain ⟨p,hp,q,hq,eq⟩ := good
  let E := univ.filter fun i => Fintype.card X + k ≤ (U i).card + T.card ∧
    ¬ Joint C u v (U i)
  have site (i : I) (hi : i ∈ E) :
      ∃ x, v x ≠ q x ∧ p x + t i * q x = u x + t i * v x := by
    obtain ⟨big,bad⟩ := (mem_filter.mp hi).2
    have same : h i = p + t i • q := by
      apply uniq _ (hh i) _ (C.add_mem hp (C.smul_mem _ hq)) (U i ∩ T)
      · have := card_le_univ (U i ∪ T)
        have := card_union_add_card_inter (U i) T
        omega
      intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      rw [fit i x a, (eq x b).1, (eq x b).2]
      rfl
    have agree (x : X) (hx : x ∈ U i) : p x + t i * q x = u x + t i * v x := by
      have := fit i x hx
      rw [same] at this
      exact this
    by_contra no
    apply bad
    refine ⟨p,hp,q,hq,?_⟩
    intro x hx
    have hv : v x = q x := by
      by_contra ne
      exact no ⟨x,ne,agree x hx⟩
    have := agree x hx
    rw [hv] at this
    exact ⟨(add_right_cancel this).symm,hv⟩
  let a : E → X := fun i => Classical.choose (site i.val i.property)
  have spec (i : E) := Classical.choose_spec (site i.val i.property)
  have one : Function.Injective a := by
    intro i j eqx
    have ei : p (a i) + t i.val * q (a i) = u (a i) + t i.val * v (a i) := (spec i).2
    have ej : p (a j) + t j.val * q (a j) = u (a j) + t j.val * v (a j) := (spec j).2
    rw [eqx] at ei
    have prod : (t i.val - t j.val) * (v (a j) - q (a j)) = 0 := by
      linear_combination ej - ei
    exact Subtype.ext (inj (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right
      (sub_ne_zero.mpr (spec j).1))))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ one

omit [Fintype F] in
open Classical in
/-- If a second compatible direction exists, some point of its
pencil strictly increases total excess after the joint labels are
discarded. No coverage hypothesis or higher-score safety is needed. -/
theorem unique [Finite F] (C : Submodule F (X → F)) (k : ℕ)
    (uniq : ∀ p ∈ C, ∀ q ∈ C, ∀ B : Finset X,
      k ≤ B.card → (∀ x ∈ B, p x = q x) → p = q)
    (u v w z : X → F) (t : I → F) (inj : Function.Injective t)
    (f g : I → X → F) (S : I → Finset X)
    (hf : ∀ i, f i ∈ C) (hg : ∀ i, g i ∈ C) (hs : ∀ i, k ≤ (S i).card)
    (fit : ∀ i x, x ∈ S i ↔ f i x = u x + t i * v x)
    (other : ∀ i, ∀ x ∈ S i, g i x = w x + t i * z x)
    (bad : ∀ i, ¬ Joint C u v (S i))
    (miss : ∃ i, (S i).card < Fintype.card X)
    (many : Fintype.card X * (Fintype.card X - k + 1) < Fintype.card I)
    (U : I → F → Finset X)
    (test : ∀ i a x, x ∈ U i a ↔
      (g i + a • f i) x = (w + a • u) x + t i * (z + a • v) x)
    (maximal : ∀ a : F,
      (∑ i, if Joint C (w + a • u) (z + a • v) (U i a)
        then (0 : ℤ) else (↑(U i a).card - k : ℤ)) ≤
      ∑ i, (↑(S i).card - k : ℤ)) :
    ∃ a : F, w + a • u ∈ C ∧ z + a • v ∈ C := by
  let _ := Fintype.ofFinite F
  by_contra no
  let lost := fun (i : I) (a : F) => Joint C (w + a • u) (z + a • v) (U i a)
  let n := Fintype.card X
  let s := fun i => (S i).card
  let b := fun i a => (U i a).card
  let net := fun i => change (s i) k (b i) (lost i)
  have part (i : I) :
      (∀ a, S i ⊆ U i a) ∧ (∑ a, (b i a - s i)) + s i = n := by
    let D := fun x => f i x - (u x + t i * v x)
    let E := fun x => g i x - (w x + t i * z x)
    apply partition D E (S i) (fun x => (fit i x).trans sub_eq_zero.symm)
      (fun x hx => sub_eq_zero.mpr (other i x hx))
    intro a x
    rw [test, ← sub_eq_zero]
    simp only [D, E, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
  have inc (i : I) (a : F) : s i ≤ b i a := card_le_card ((part i).1 a)
  have max (a : F) : ∑ i, net i a ≤ 0 := by
    have eq (i : I) : net i a =
        (if lost i a then (0 : ℤ) else (↑(U i a).card - k : ℤ)) - (↑(S i).card - k) := by
      dsimp only [net, change, b, s]
      rw [Nat.cast_sub (inc i a)]
      dsimp only [s, b]
      split <;> omega
    simp_rw [eq]
    rw [sum_sub_distrib]
    exact sub_nonpos.mpr (maximal a)
  let L := univ.filter fun p : I × F => lost p.1 p.2
  have someLoss : L.Nonempty := by
    by_contra empty
    obtain ⟨i,hi⟩ := miss
    have zero (a : F) (l : I) : net l a = ↑(b l a - s l : ℕ) := by
      have h : ¬ lost l a := fun h' =>
        empty ⟨(l,a),mem_filter.mpr ⟨mem_univ _,h'⟩⟩
      simp [net, change, h]
    have h (a : F) : (b i a - s i : ℕ) = 0 := by
      have h₁ := max a
      simp_rw [zero] at h₁
      have h₂ := single_le_sum (f := fun l => (↑(b l a - s l : ℕ) : ℤ))
        (fun l _ => Int.natCast_nonneg _) (mem_univ i)
      omega
    have ht := (part i).2
    simp_rw [h, sum_const_zero, zero_add] at ht
    exact hi.ne ht
  obtain ⟨⟨l,a⟩,ha,top⟩ := exists_max_image L (fun p => b p.1 p.2) someLoss
  have ha' : lost l a := (mem_filter.mp ha).2
  let m := b l a
  have km : k ≤ m := (hs l).trans (inc l a)
  have mn : m < n := by
    by_contra fail
    have e : U l a = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) (le_of_not_gt fail))
    obtain ⟨p,hp,q,hq,hit⟩ := ha'
    rw [e] at hit
    have h₁ : w + a • u = p := funext fun x => (hit x (mem_univ _)).1
    have h₂ : z + a • v = q := funext fun x => (hit x (mem_univ _)).2
    exact no ⟨a,h₁.symm ▸ hp,h₂.symm ▸ hq⟩
  have estimate (i : I) :
      (k : ℤ) - n ≤ ∑ c ∈ univ.erase a, net i c ∧
      (b i a + m < n + k ∨ lost i a → 1 ≤ ∑ c ∈ univ.erase a, net i c) := by
    have one (x y : F) (hx : lost i x) (hy : lost i y) : x = y :=
      onlyOne C u v w z (S i) (bad i) ((part i).1 x) ((part i).1 y) hx hy
    exact row _ _ _ _ _ _ a one km mn
      (fun c hc => top (i,c) (mem_filter.mpr ⟨mem_univ _,hc⟩)) (inc i a) (part i).2
  let E := univ.filter fun i => n + k ≤ b i a + m ∧ ¬lost i a
  have small : E.card ≤ n := exceptions C k uniq t inj _ _
    (fun i => g i + a • f i) (fun i => U i a)
    (fun i => C.add_mem (hg i) (C.smul_mem _ (hf i)))
    (fun i x hx => (test i a x).mp hx) (U l a) ha'
  apply aggregate k n (km.trans mn.le) many net (univ.erase a) E small _
    (fun i => (estimate i).1) max
  intro i hi
  apply (estimate i).2
  by_cases h : lost i a
  · exact Or.inr h
  exact Or.inl (lt_of_not_ge fun e => hi (mem_filter.mpr ⟨mem_univ _,e,h⟩))

/-- Numerical consequences of the excess budget for the half-rate
instance. The first count uses the finite Johnson bound at 759260000,
and the symmetry estimate uses the high-score incidence bound at
760000000. -/
theorem bls (L H : ℕ)
    (hi : H ≤ 684 * 1073741824 * 10 ^ 18)
    (mass : 154095187621958656428822154526901524486 * 16779667 ≤
      L * (759260000 - 536870912) + H * 536870912) :
    11626764440437983931573923101766351606 ≤ L ∧
    1073741824 * (1073741824 - 536870912 + 1) < L ∧
    7545 * 154095187621958656428822154526901524486 < 100000 * L := by
  omega

/-- If a two-point quotient move cannot improve the total excess
after dropping D exceptions, D is large. -/
theorem manyExceptions (L D H : ℕ)
    (many : 11626764440437983931573923101766351606 ≤ L)
    (hi : H ≤ 3730522439072523105)
    (maximal : (L - D - H) * (1073741824 - 760000000) ≤
      1073741824 * (D * (760000000 - 536870912) + H * 536870912)) :
    15 * 10 ^ 27 < D := by
  omega

end ProximityGap.McaExcessRigidity

#print axioms ProximityGap.McaExcessRigidity.debit
#print axioms ProximityGap.McaExcessRigidity.row
#print axioms ProximityGap.McaExcessRigidity.aggregate
#print axioms ProximityGap.McaExcessRigidity.exceptions
#print axioms ProximityGap.McaExcessRigidity.unique
#print axioms ProximityGap.McaExcessRigidity.bls
#print axioms ProximityGap.McaExcessRigidity.manyExceptions
