/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.LinearCombination

/-!
# Consecutive rotation masks separate high-agreement messages

Only the zero/nonzero status of each adjacent residual product is retained.
Two packing inequalities on the exclusive agreement sets give a separation
threshold. The result bounds a single mask class, not the number of masks.
-/
set_option autoImplicit false
noncomputable section
open Finset Polynomial Function
namespace ProximityGap.CommonRotationMasks

/-- Disjoint translates of an isolated set pack into their common container. -/
theorem isolated_packing {I : Type*} [DecidableEq I] (T : I → I)
    (hT : Injective T) (A C : Finset I) (b : ℕ)
    (hiso : ∀ x ∈ A, ∀ j, 0 < j → j < b → T^[j] x ∉ A)
    (hcontain : ∀ x ∈ A, ∀ j, j < b → T^[j] x ∈ C) :
    b*A.card ≤ C.card := by
  let e : A × Fin b → C := fun p => ⟨T^[p.2.val] p.1.val,
    hcontain p.1.val p.1.property p.2.val p.2.isLt⟩
  have inj : Injective e := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    have eq : T^[i.val] x.val = T^[j.val] y.val := congrArg Subtype.val he
    have ex (hij : i.val < j.val) : False := by
      have hh : T^[i.val] x.val = T^[i.val] (T^[j.val-i.val] y.val) := by
        rw [← iterate_add_apply, Nat.add_sub_of_le hij.le]
        exact eq
      have xy := (hT.iterate i.val) hh
      have hn := hiso y.val y.property (j.val-i.val) (by omega) (by omega)
      exact hn (xy ▸ x.property)
    have ey (hji : j.val < i.val) : False := by
      have hh : T^[j.val] y.val = T^[j.val] (T^[i.val-j.val] x.val) := by
        rw [← iterate_add_apply, Nat.add_sub_of_le hji.le]
        exact eq.symm
      have xy := (hT.iterate j.val) hh
      have hn := hiso x.val x.property (i.val-j.val) (by omega) (by omega)
      exact hn (xy ▸ y.property)
    have ij : i = j := by
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact False.elim (ex h)
      · exact Fin.ext h
      · exact False.elim (ey h)
    subst j
    have xy : x = y := Subtype.ext ((hT.iterate i.val) eq)
    subst y
    rfl
  have hc := Fintype.card_le_of_injective e inj
  simpa [Fintype.card_prod, Fintype.card_coe, mul_comm] using hc

/-- Two independent packing inequalities force the sharp linear obstruction. -/
theorem two_packings (b r a c t : ℕ) (hb : 2 ≤ b)
    (ha : b * a ≤ r + a+c) (hc : b * c ≤ r + a+c)
    (hta : t ≤ r + a) (htc : t ≤ r + c) :
    (b-2)*t ≤ (b-1)*r := by
  have hb1 : b-1+1=b := by omega
  have hb2 : b-2+2=b := by omega
  have hm1 := Nat.mul_le_mul_left (b-2) hta
  have hm2 := Nat.mul_le_mul_left (b-2) htc
  rcases le_total a c with h | h
  · nlinarith
  · nlinarith

/-- A binary mask records whether both endpoints are errors. -/
def mask {I : Type*} (T : I → I) (E : Finset I) (j : ℕ) (x : I) : Prop :=
  x ∈ E ∧ T^[j] x ∈ E

/-- Common masks and a bound on common hits separate distinct agreement sets.
The larger set `R` can include all sites where two messages agree. -/
theorem masks_force_degree_charge {I : Type*} [Fintype I] [DecidableEq I]
    (T : I → I) (hT : Injective T) (H K R : Finset I) (b t : ℕ)
    (hb : 2 ≤ b) (hH : t ≤ H.card) (hK : t ≤ K.card)
    (hR : H ∩ K ⊆ R)
    (hm : ∀ j, 0 < j → j < b → ∀ x, mask T Hᶜ j x ↔ mask T Kᶜ j x) :
    (b-2)*t ≤ (b-1)*R.card := by
  let A := H \ K
  let B := K \ H
  let C := R ∪ (A ∪ B)
  have moveA : ∀ x ∈ A, ∀ j, 0 < j → j < b → T^[j] x ∈ K := by
    intro x hx j hj hjb
    have hxH : x ∈ H := (mem_sdiff.mp hx).1
    have hxK : x ∉ K := (mem_sdiff.mp hx).2
    by_contra hn
    have hh := (hm j hj hjb x).mpr ⟨mem_compl.mpr hxK, mem_compl.mpr hn⟩
    exact (mem_compl.mp hh.1) hxH
  have moveB : ∀ x ∈ B, ∀ j, 0 < j → j < b → T^[j] x ∈ H := by
    intro x hx j hj hjb
    have hxK : x ∈ K := (mem_sdiff.mp hx).1
    have hxH : x ∉ H := (mem_sdiff.mp hx).2
    by_contra hn
    have hh := (hm j hj hjb x).mp ⟨mem_compl.mpr hxH, mem_compl.mpr hn⟩
    exact (mem_compl.mp hh.1) hxK
  have intoC : H ∪ K ⊆ C := by
    intro x hx
    simp only [C, mem_union, A, B, mem_sdiff] at ⊢
    by_cases hxh : x ∈ H <;> by_cases hxk : x ∈ K
    · exact Or.inl (hR (mem_inter.mpr ⟨hxh, hxk⟩))
    · exact Or.inr (Or.inl ⟨hxh, hxk⟩)
    · exact Or.inr (Or.inr ⟨hxk, hxh⟩)
    · exact False.elim ((mem_union.mp hx).elim hxh hxk)
  have pa : b*A.card ≤ C.card := isolated_packing T hT A C b
    (by
      intro x hx j hj hjb hy
      exact (mem_sdiff.mp hy).2 (moveA x hx j hj hjb))
    (by
      intro x hx j hj
      rcases Nat.eq_zero_or_pos j with rfl | hp
      · exact intoC (mem_union.mpr (Or.inl (mem_sdiff.mp hx).1))
      · exact intoC (mem_union.mpr (Or.inr (moveA x hx j hp hj))))
  have pb : b*B.card ≤ C.card := isolated_packing T hT B C b
    (by
      intro x hx j hj hjb hy
      exact (mem_sdiff.mp hy).2 (moveB x hx j hj hjb))
    (by
      intro x hx j hj
      rcases Nat.eq_zero_or_pos j with rfl | hp
      · exact intoC (mem_union.mpr (Or.inr (mem_sdiff.mp hx).1))
      · exact intoC (mem_union.mpr (Or.inl (moveB x hx j hp hj))))
  have pc : C.card ≤ R.card+A.card+B.card := by
    calc
      _ ≤ R.card+(A ∪ B).card := card_union_le _ _
      _ ≤ _ := by have := card_union_le A B; omega
  have hh : H.card ≤ R.card+A.card := by
    have hs : H ⊆ R ∪ A := by
      intro x hx
      by_cases hk : x ∈ K
      · exact mem_union.mpr (Or.inl (hR (mem_inter.mpr ⟨hx, hk⟩)))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hx, hk⟩))
    exact (card_le_card hs).trans (card_union_le _ _)
  have hk : K.card ≤ R.card+B.card := by
    have hs : K ⊆ R ∪ B := by
      intro x hx
      by_cases hh : x ∈ H
      · exact mem_union.mpr (Or.inl (hR (mem_inter.mpr ⟨hh, hx⟩)))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hx, hh⟩))
    exact (card_le_card hs).trans (card_union_le _ _)
  exact two_packings b R.card A.card B.card t hb (pa.trans pc) (pb.trans pc)
    (hH.trans hh) (hK.trans hk)

/-- Independent rotation masks are injective on any family obeying the
Reed--Solomon pair-intersection cap at the stated agreement threshold. -/
theorem masks_distinguish_supports {I : Type*} [Fintype I] [DecidableEq I]
    (T : I → I) (hT : Injective T) (H K : Finset I) (b t D : ℕ)
    (hb : 2 ≤ b) (hH : t ≤ H.card) (hK : t ≤ K.card)
    (hinter : (H ∩ K).card ≤ D) (hsep : (b - 1) * D < (b - 2) * t) :
    ¬ (∀ j, 0 < j → j < b → ∀ x, mask T Hᶜ j x ↔ mask T Kᶜ j x) := by
  intro hm
  have hh := masks_force_degree_charge T hT H K (H ∩ K) b t hb hH hK
    (Subset.refl _) hm
  exact (hh.trans (Nat.mul_le_mul_left (b-1) hinter)).not_gt hsep

/-- Actual polynomial messages sharing the zero/nonzero product masks coincide.
The permutation can be any injective coordinate map, in particular a rotation. -/
theorem polynomial_eq_of_masks {I F : Type*} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]
    (pts : I ↪ F) (T : I → I) (hT : Injective T) (u : I → F)
    (f g : F[X]) (b t D : ℕ) (hb : 2 ≤ b)
    (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (htf : t ≤ (univ.filter fun x => u x = f.eval (pts x)).card)
    (htg : t ≤ (univ.filter fun x => u x = g.eval (pts x)).card)
    (hsep : (b - 1) * D < (b - 2) * t)
    (hm : ∀ j, 0 < j → j < b → ∀ x,
      ((u x - f.eval (pts x)) * (u (T^[j] x) - f.eval (pts (T^[j] x))) = 0) ↔
      ((u x - g.eval (pts x)) * (u (T^[j] x) - g.eval (pts (T^[j] x))) = 0)) :
    f = g := by
  classical
  by_contra hne
  let H := univ.filter fun x => u x = f.eval (pts x)
  let K := univ.filter fun x => u x = g.eval (pts x)
  have hinter : (H ∩ K).card ≤ D := by
    by_contra! hh
    have hd : (f-g).natDegree < (H ∩ K).card :=
      ((natDegree_sub_le ..).trans (max_le hf hg)).trans_lt hh
    have hz : f-g = 0 := eq_zero_of_degree_lt_of_eval_index_eq_zero (H ∩ K)
      pts.injective.injOn (degree_le_natDegree.trans_lt (by exact_mod_cast hd)) (by
        intro x hx
        have hx' := mem_inter.mp hx
        have hf' : u x = f.eval (pts x) := (mem_filter.mp hx'.1).2
        have hg' : u x = g.eval (pts x) := (mem_filter.mp hx'.2).2
        simp only [eval_sub, sub_eq_zero]
        exact hf'.symm.trans hg')
    exact hne (sub_eq_zero.mp hz)
  exact False.elim (masks_distinguish_supports T hT H K b t D hb htf htg hinter hsep
    (by
      intro j hj hjb x
      have h := not_congr (hm j hj hjb x)
      simpa [mask, H, K, mul_eq_zero, sub_eq_zero] using h))

/-- The actual production separation inequalities. Here b-1 is the number of rotations. -/
theorem production_separation :
    (15-1 : ℕ)*536870911 < (15-2)*578816246 ∧
    (15-1 : ℕ)*536870911 < (15-2)*578814772 ∧
    (45-1 : ℕ)*536870911 < (45-2)*549453955 := by norm_num

/-- The local identity used by the lower construction. -/
theorem alias_edge {F : Type*} [Field F] (a b r s : F)
    (h : r = 0 ∨ s = 0 ∨ a + b=1) :
    (a*r)*(b*s) = ((a-1)*r)*((b-1)*s) := by
  rcases h with rfl | rfl | h
  · ring
  · ring
  · linear_combination r*s*h

/-- Exact spare-degree and space certificates for the aliases one rotation below
all three production separation counts. -/
theorem production_alias_space :
    12*(578816246-536870911 : ℕ)+14 ≤ 536870911 ∧
    12*(578814772-536870911 : ℕ)+14 ≤ 536870911 ∧
    42*(549453955-536870911 : ℕ)+44 ≤ 536870911 ∧
    536870911+2*(578816246-536870911 : ℕ) < 2^30 ∧
    536870911+2*(578814772-536870911 : ℕ) < 2^30 ∧
    536870911+2*(549453955-536870911 : ℕ) < 2^30 := by norm_num

/-- Permitted color pairs: a root endpoint, opposite exclusive hits, or two
common errors. The last pair receives opposite half-residuals. -/
def allowed (a b : Fin 4) : Prop :=
  a = 0 ∨ b = 0 ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 3)

/-- Every permitted graph partition gives genuine distinct polynomial messages
with identical full product states. No special geometry of the grid is used. -/
theorem graph_partition_witness {I F : Type*} [Fintype I] [DecidableEq I]
    [Field F] [DecidableEq F] (pts : I ↪ F) (E : I → I → Prop)
    (color : I → Fin 4) (D t : ℕ) (h2 : (2 : F) ≠ 0)
    (hroot : (univ.filter fun x => color x = 0).card ≤ D)
    (hfirst : t ≤ (univ.filter fun x => color x = 0 ∨ color x = 2).card)
    (hsecond : t ≤ (univ.filter fun x => color x = 0 ∨ color x = 1).card)
    (hedge : ∀ x y, E x y → allowed (color x) (color y)) :
    ∃ (u : I → F) (f g : F[X]), f ≠ g ∧ f.natDegree ≤ D ∧ g.natDegree ≤ D ∧
      t ≤ (univ.filter fun x => u x = f.eval (pts x)).card ∧
      t ≤ (univ.filter fun x => u x = g.eval (pts x)).card ∧
      ∀ x y, E x y → (u x-f.eval (pts x))*(u y-f.eval (pts y)) =
        (u x-g.eval (pts x))*(u y-g.eval (pts y)) := by
  classical
  let R := univ.filter fun x => color x = 0
  let P : F[X] := ∏ x ∈ R, (X-C (pts x))
  let scale (x : I) : F := if color x = 1 then 1 else if color x = 2 then 0 else 1/2
  let u (x : I) := scale x * P.eval (pts x)
  have proot (x : I) (hx : color x = 0) : P.eval (pts x) = 0 := by
    simp only [P, eval_prod]
    have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, hx⟩
    apply prod_eq_zero hxR
    simp
  have pn : P ≠ 0 := (monic_prod_X_sub_C (fun x => pts x) R).ne_zero
  have pd : P.natDegree = R.card := by simp [P]
  refine ⟨u, 0, P, Ne.symm pn, by simp, pd ▸ hroot, ?_, ?_, ?_⟩
  · apply hfirst.trans
    apply card_le_card
    intro x hx
    have hx' := (mem_filter.mp hx).2
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hx' with hx' | hx'
    · simp [u, proot x hx']
    · simp [u, scale, hx']
  · apply hsecond.trans
    apply card_le_card
    intro x hx
    have hx' := (mem_filter.mp hx).2
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hx' with hx' | hx'
    · simp [u, proot x hx']
    · simp [u, scale, hx']
  · intro x y he
    have hh : P.eval (pts x) = 0 ∨ P.eval (pts y) = 0 ∨ scale x+scale y=1 := by
      rcases hedge x y he with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (proot x h)
      · exact Or.inr (Or.inl (proot y h))
      · right; right; simp [scale, h, h']
      · right; right; simp [scale, h, h']
      · right; right; simp only [scale, h, h']; norm_num; field_simp; ring
    have ha := alias_edge (scale x) (scale y) (P.eval (pts x)) (P.eval (pts y)) hh
    simp only [eval_zero, sub_zero]
    dsimp [u]
    linear_combination ha

/-- Every collision of binary masks with the pair-intersection cap can be
realized by a pair of actual low-degree polynomials over any odd field with
this grid. This is a pairwise realization, not a simultaneous list lift. -/
theorem support_collision_realizable {I F : Type*} [Fintype I] [DecidableEq I]
    [Field F] [DecidableEq F] (pts : I ↪ F) (E : I → I → Prop)
    (H K : Finset I) (D t : ℕ) (h2 : (2 : F) ≠ 0)
    (hr : (H ∩ K).card ≤ D) (hh : t ≤ H.card) (hk : t ≤ K.card)
    (hm : ∀ x y, E x y → (x ∉ H ∧ y ∉ H ↔ x ∉ K ∧ y ∉ K)) :
    ∃ (u : I → F) (f g : F[X]), f ≠ g ∧ f.natDegree ≤ D ∧ g.natDegree ≤ D ∧
      t ≤ (univ.filter fun x => u x = f.eval (pts x)).card ∧
      t ≤ (univ.filter fun x => u x = g.eval (pts x)).card ∧
      ∀ x y, E x y → (u x-f.eval (pts x))*(u y-f.eval (pts y)) =
        (u x-g.eval (pts x))*(u y-g.eval (pts y)) := by
  classical
  let c (x : I) : Fin 4 := if x ∈ H then (if x ∈ K then 0 else 2)
    else (if x ∈ K then 1 else 3)
  have hr' : (univ.filter fun x => c x = 0) = H ∩ K := by
    ext x
    by_cases h : x ∈ H <;> by_cases k : x ∈ K <;> simp [c, h, k]
  have hh' : (univ.filter fun x => c x = 0 ∨ c x = 2) = H := by
    ext x
    by_cases h : x ∈ H <;> by_cases k : x ∈ K <;> simp [c, h, k]
  have hk' : (univ.filter fun x => c x = 0 ∨ c x = 1) = K := by
    ext x
    by_cases h : x ∈ H <;> by_cases k : x ∈ K <;> simp [c, h, k]
  apply graph_partition_witness pts E c D t h2 (hr' ▸ hr) (hh' ▸ hh) (hk' ▸ hk)
  intro x y he
  have hm' := hm x y he
  by_cases xh : x ∈ H <;> by_cases xk : x ∈ K <;>
    by_cases yh : y ∈ H <;> by_cases yk : y ∈ K <;> simp_all [allowed, c]

/-- A degree-budget certificate for the greedy independent-set obstruction
against arbitrary sets of ten BLS rotations or three named rotations. -/
theorem arbitrary_rotation_obstruction_parameters :
    4*10*(549453955-536870911 : ℕ) ≤ 536870911 ∧
    (2*10+1)*2*(549453955-536870911 : ℕ) ≤ 2^30 ∧
    4*3*(578816246-536870911 : ℕ) ≤ 536870911 ∧
    (2*3+1)*2*(578816246-536870911 : ℕ) ≤ 2^30 ∧
    4*3*(578814772-536870911 : ℕ) ≤ 536870911 ∧
    (2*3+1)*2*(578814772-536870911 : ℕ) ≤ 2^30 := by norm_num

/-- Polarization of a quadratic on a Boolean square. A nonzero mixed
coefficient forces at least one nonzero value on every such square. -/
theorem boolean_square_nonzero {F : Type*} [Field F] (a b c d : F) (hd : d ≠ 0) :
    a ≠ 0 ∨ a+b ≠ 0 ∨ a+c ≠ 0 ∨ a+b+c+d ≠ 0 := by
  by_contra h
  push Not at h
  apply hd
  linear_combination h.2.2.2-h.2.1-h.2.2.1+h.1

set_option exponentiation.threshold 512 in
/-- Arithmetic for the explicit 407-dimensional binary support obstruction.
A quadratic Boolean table on 28 variables has length 2^28 and minimum
nonzero weight at least 2^26. Padding its graph gives the three target weights. -/
theorem support_obstruction_parameters :
    1+28+28*27/2 = (407 : ℕ) ∧
    578816246+2^28 ≤ (2^30 : ℕ) ∧ 578814772+2^28 ≤ (2^30 : ℕ) ∧
    549453955+2^28 ≤ (2^30 : ℕ) ∧
    578816246-2^26 ≤ (536870911 : ℕ) ∧
    578814772-2^26 ≤ (536870911 : ℕ) ∧
    549453955-2^26 ≤ (536870911 : ℕ) ∧
    (2^128 : ℕ) < 2^407 := by norm_num

#print axioms support_collision_realizable
#print axioms graph_partition_witness
#print axioms arbitrary_rotation_obstruction_parameters
#print axioms boolean_square_nonzero
#print axioms support_obstruction_parameters
#print axioms masks_distinguish_supports
#print axioms polynomial_eq_of_masks
#print axioms production_separation
#print axioms alias_edge
#print axioms production_alias_space
#print axioms isolated_packing
#print axioms two_packings
#print axioms masks_force_degree_charge
end ProximityGap.CommonRotationMasks
