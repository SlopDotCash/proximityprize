/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
# A pole on the quotient and a palette on an opposite fibre

A family of monic locators of degree b+2 with common values at zero and one
gives actual distinct evaluation words of degree below b*h. Their common
centre serves the remaining locator values at a separate quotient point.
No extension of the ground field is required.
-/

namespace ProximityGap.PolePalette

open Finset Polynomial

variable {I J F : Type} [Field F]

noncomputable def loc (a : I → F) (S : Finset I) : F[X] :=
  ∏ i ∈ S, (X - C (a i))

noncomputable def quotient (R L : F[X]) : F[X] :=
  (R-L).divX /ₘ (X-C 1)

/-- At every nonzero ordinary point the quotient records precisely the
locator value, and cancellation of the two coefficients saves two degrees. -/
theorem quotient_spec {b : ℕ} (hb : 0 < b) (R L : F[X])
    (hR : R.IsMonicOfDegree (b+2)) (hL : L.IsMonicOfDegree (b+2))
    (hz : L.eval 0 = R.eval 0) (ho : L.eval 1 = R.eval 1) :
    (quotient R L).natDegree < b ∧
    ∀ u : F, u ≠ 0 → u ≠ 1 →
      (quotient R L).eval u = (R.eval u - L.eval u) / (u * (u-1)) := by
  have hd := IsMonicOfDegree.natDegree_sub_lt (by omega : b+2 ≠ 0) hR hL
  have hx : (R-L).divX * X = R-L := by
    have h := divX_mul_X_add (R-L)
    simpa only [coeff_zero_eq_eval_zero, eval_sub, hz, sub_self, C_0, add_zero] using h
  have root : (R-L).divX.IsRoot 1 := by
    have h := congrArg (eval 1) hx
    simpa only [IsRoot, eval_mul, eval_X, mul_one, eval_sub, ho, sub_self] using h
  have eq : (X-C 1)*quotient R L = (R-L).divX := mul_divByMonic_eq_iff_isRoot.mpr root
  constructor
  · unfold quotient
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C,
      natDegree_divX_eq_natDegree_tsub_one]
    omega
  · intro u hu h1
    apply (eq_div_iff (mul_ne_zero hu (sub_ne_zero.mpr h1))).mpr
    rw [← eq] at hx
    have h := congrArg (eval u) hx
    simp only [eval_mul,eval_X,eval_sub,eval_C] at h
    rw [← h]
    ac_rfl

/-- A simultaneous scalar list, with a common centre and distinct words.
Here p is the quotient point over 1, m is the partial anchor and h is the
size of every fibre. The family and its palette are finite input data. -/
theorem realize [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq F]
    (D : I × J ↪ F) (a : I ↪ F) (p m : I) (hp : a p = 1) (hne : m ≠ p)
    (ha : ∀ i, a i ≠ 0) {h b g : ℕ} (hj : Fintype.card J = h) (hh : 0 < h) (hb : 0 < b)
    (powers : ∀ i j, D (i,j) ^ h = a i)
    (family : Finset (Finset I)) (R : F[X]) (hR : R.IsMonicOfDegree (b+2))
    (palette : Finset F) (cap : palette.card*g ≤ h)
    (data : ∀ S ∈ family, S.card = b+2 ∧ p ∉ S ∧ m ∉ S ∧
      (loc a S).eval 0 = R.eval 0 ∧ (loc a S).eval 1 = R.eval 1 ∧
      (loc a S).eval (a m) ∈ palette) :
    ∃ (w : I × J → F) (P : Finset I → F[X]),
      Set.InjOn (fun S => fun x => (P S).eval (D x)) (family : Set (Finset I)) ∧
      ∀ S ∈ family, (P S).natDegree < b*h ∧
        (b+2)*h + (h-1) + g ≤ (univ.filter fun x => (P S).eval (D x) = w x).card := by
  classical
  obtain ⟨Z, _, zc⟩ := exists_subset_card_eq (s := (univ : Finset J))
    (show h-1 ≤ univ.card by rw [card_univ,hj]; omega)
  let H : F[X] := ∏ j ∈ Z, (X-C (D (p,j)))
  have hH : H.natDegree = h-1 := by simpa [H] using zc
  have zero (i : I) (j : J) : H.eval (D (i,j)) = 0 ↔ i = p ∧ j ∈ Z := by
    simp [H,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,D.injective.eq_iff,and_comm]
  let q (S : Finset I) := quotient R (loc a S)
  let P (S : Finset I) := H * (q S).comp (X^h)
  let value (i : I) (v : F) := (R.eval (a i)-v)/(a i*(a i-1))
  have unit (i : I) (hi : i ≠ p) : a i ≠ 1 := by rw [← hp]; exact a.injective.ne hi
  have spec (S : Finset I) (hs : S ∈ family) : (q S).natDegree < b ∧
      ∀ i, i ≠ p → (q S).eval (a i) = value i ((loc a S).eval (a i)) := by
    obtain ⟨sz,_,_,hc,h1,_⟩ := data S hs
    have hL : (loc a S).IsMonicOfDegree (b+2) :=
      ⟨by simpa [loc] using sz, monic_prod_X_sub_C _ _⟩
    have hq := quotient_spec hb R _ hR hL hc h1
    exact ⟨hq.1, fun i hi => hq.2 _ (ha i) (unit i hi)⟩
  obtain ⟨slot⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (palette × Fin g) ≤ Fintype.card J by simpa [hj] using cap)
  let serve (j : J) : F :=
    if h : ∃ z, slot z = j then h.choose.1.val else 0
  have serves (v : palette) (l : Fin g) : serve (slot (v,l)) = v.val := by
    have h : ∃ z, slot z = slot (v,l) := ⟨_,rfl⟩
    simp only [serve,dite_eq_left h,slot.injective h.choose_spec]
  let w (x : I × J) := H.eval (D x) *
    value x.1 (if x.1 = m then serve x.2 else 0)
  have ev (S : Finset I) (hs : S ∈ family) (i : I) (j : J) (hi : i ≠ p) :
      (P S).eval (D (i,j)) = H.eval (D (i,j)) * value i ((loc a S).eval (a i)) := by
    simp only [P,eval_mul,eval_comp,eval_pow,eval_X,powers,(spec S hs).2 i hi]
  have ordinary (S : Finset I) (hs : S ∈ family) (i : I) (j : J)
      (hi : i ≠ p) (im : i ≠ m) :
      (P S).eval (D (i,j)) = w (i,j) ↔ i ∈ S := by
    have nz : H.eval (D (i,j)) ≠ 0 := by simp [zero,hi]
    have den := mul_ne_zero (ha i) (sub_ne_zero.mpr (unit i hi))
    rw [ev S hs i j hi]
    simp [w,im,nz,value,div_left_inj' den,loc,eval_prod,Finset.prod_eq_zero_iff,
      sub_eq_zero,a.injective.eq_iff]
  refine ⟨w, P, ?_, ?_⟩
  · intro S hs T ht eq
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (hj.symm ▸ hh : 0 < Fintype.card J)
    ext i
    by_cases hi : i = p
    · subst i; simp [(data S hs).2.1,(data T ht).2.1]
    by_cases im : i = m
    · subst i; simp [(data S hs).2.2.1,(data T ht).2.2.1]
    rw [← ordinary S hs i j hi im, ← ordinary T ht i j hi im]
    exact iff_of_eq (congrArg (fun y => y = w (i,j)) (congrFun eq (i,j)))
  · intro S hs
    obtain ⟨sz,sp,sm,_,_,hm⟩ := data S hs
    constructor
    · apply lt_of_le_of_lt (natDegree_mul_le (p := H) (q := (q S).comp (X^h)))
      rw [hH,natDegree_comp,natDegree_X_pow]
      have := Nat.mul_le_mul_right h (spec S hs).1
      rw [Nat.succ_mul] at this
      omega
    let v : palette := ⟨_,hm⟩
    let A := S ×ˢ (univ : Finset J)
    let B := ({p} : Finset I) ×ˢ Z
    let C' := (univ : Finset (Fin g)).image (fun l => (m,slot (v,l)))
    have cab : Disjoint A B := by
      rw [Finset.disjoint_left]
      rintro ⟨i,j⟩ h h'
      have hip : i = p := mem_singleton.mp (mem_product.mp h').1
      subst i
      exact sp (mem_product.mp h).1
    have cc : Disjoint (A ∪ B) C' := by
      rw [Finset.disjoint_left]
      intro x hx h'
      obtain ⟨l,_,rfl⟩ := mem_image.mp h'
      simp [A,B,sm,hne.symm] at hx
    have hcard : (A ∪ B ∪ C').card = (b+2)*h+(h-1)+g := by
      rw [card_union_of_disjoint cc, card_union_of_disjoint cab]
      have inj : Function.Injective (fun l : Fin g => (m,slot (v,l))) :=
        fun _ _ he => (Prod.mk.inj (slot.injective (Prod.mk.inj he).2)).2
      simp [A,B,C',card_image_of_injective _ inj,sz,hj,zc]
    rw [← hcard]
    apply card_le_card
    rintro ⟨i,j⟩ hmem
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hmem with hab|hc
    · rcases mem_union.mp hab with ha'|hb'
      · have hi := (mem_product.mp ha').1
        exact (ordinary S hs i j (fun h => sp (h ▸ hi)) (fun h => sm (h ▸ hi))).2 hi
      · have hip := mem_singleton.mp (mem_product.mp hb').1
        have hz := (zero i j).mpr ⟨hip,(mem_product.mp hb').2⟩
        simp [P,w,hz]
    · obtain ⟨l,_,he⟩ := mem_image.mp hc
      rw [← he, ev S hs m _ hne]
      simp [w,serves,v]

#print axioms quotient_spec
#print axioms realize

end ProximityGap.PolePalette
