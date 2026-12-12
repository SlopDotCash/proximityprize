/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicPrizeFailure
import ArkLib.Research.ProximityGap.Frontier.SmoothPowerOrbit
import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eight cubics with seven agreements at sixteen sites

Seven of the messages are zero or a multiple of a split cubic. The last
one differs from the second word at all but three sites. These facts and
the named agreements give distinctness without dividing by any scalar.
-/

open Polynomial Finset Code
namespace ProximityGap.EightCubics
variable {F : Type} [Field F]

private def site (z : F) (i : Fin 16) : F := z ^ i.val

private noncomputable def loc (z : F) : List (Fin 16) → F[X]
  | [] => 1
  | i :: s => (X - C (site z i)) * loc z s

private theorem monic_loc (z : F) (s : List (Fin 16)) :
    (loc z s).IsMonicOfDegree s.length := by
  induction s with
  | nil => exact ⟨natDegree_one, monic_one⟩
  | cons i s ih =>
    rw [loc]
    refine ⟨?_, (monic_X_sub_C _).mul ih.2⟩
    rw [natDegree_mul (monic_X_sub_C _).ne_zero ih.2.ne_zero, ih.1,
      natDegree_X_sub_C, List.length_cons, Nat.add_comm]

private theorem minus_one {z : F} (hz : IsPrimitiveRoot z 16) : z ^ 8 = -1 := by
  apply (sq_eq_one_iff.mp (by simpa only [← pow_mul] using hz.pow_eq_one)).resolve_left
  intro he
  have := hz.pow_inj (i := 8) (j := 0) (by decide) (by decide) (by simpa using he)
  omega

private def rootsAt : Fin 8 → List (Fin 16) :=
  ![[0, 1, 2, 7, 8, 10, 13], [0, 1, 8], [0, 2, 7], [0, 8, 13], [1, 2, 10],
    [2, 10, 13], [7, 8, 10], []]

private def marks : Fin 8 → List (Fin 16) :=
  ![[], [3, 5, 6, 14], [3, 4, 6, 15], [4, 5, 11, 12], [6, 9, 11, 14],
    [3, 4, 9, 12], [3, 12, 14, 15], [4, 5, 6, 9, 12, 14, 15]]

private def owner : Fin 16 → Fin 8 :=
  ![0, 0, 0, 1, 2, 1, 1, 0, 0, 4, 0, 3, 3, 0, 1, 2]

private def coeff (z : F) : Fin 8 → F :=
  ![0, 2, 2 + (z + z^3 - z^5 - z^7), 1 + z^4, 1 - z^4, 2,
    2 - (z + z^3 - z^5 - z^7), 0]

private noncomputable def msg (z : F) (i : Fin 8) : F[X] :=
  if i = 7 then (loc z [0, 1, 8] - loc z [5, 6, 14]) * C 2
  else loc z (rootsAt i) * C (coeff z i)

private noncomputable def center (z : F) (j : Fin 16) : F :=
  (msg z (owner j)).eval (site z j)

private theorem degree (z : F) (i : Fin 8) : (msg z i).natDegree < 4 := by
  by_cases hi : i = 0
  · subst i
    simp [msg, coeff]
  by_cases hs : i = 7
  · rw [msg, ite_eq_left hs]
    apply (natDegree_mul_le ..).trans_lt
    rw [natDegree_C, Nat.add_zero]
    apply (natDegree_sub_le ..).trans_lt
    rw [(monic_loc z _).1, (monic_loc z _).1]
    decide
  rw [msg, ite_eq_right hs]
  apply (natDegree_mul_le ..).trans_lt
  rw [(monic_loc z (rootsAt i)).1, natDegree_C, Nat.add_zero]
  exact (by decide +kernel : ∀ a, a ≠ 0 → (rootsAt a).length < 4) i hi

private theorem mark1 (z : F) (j : Fin 16)
    (h : j ∈ marks 1) : (msg z 1).eval (site z j) = center z j := by
  have c : j = 3 ∨ j = 5 ∨ j = 6 ∨ j = 14 :=
    (by decide +kernel : ∀ j, j ∈ marks 1 → j = 3 ∨ j = 5 ∨ j = 6 ∨ j = 14) j h
  rcases c with rfl | rfl | rfl | rfl
  all_goals rfl

set_option maxHeartbeats 2500000 in
-- Expand the locator products and reduce all marked identities modulo z^8 + 1.
private theorem mark2 {z : F} (hz : IsPrimitiveRoot z 16) (j : Fin 16)
    (h : j ∈ marks 2) : (msg z 2).eval (site z j) = center z j := by
  have c : j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 15 :=
    (by decide +kernel : ∀ j, j ∈ marks 2 → j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 15) j h
  have h8 := minus_one hz
  rcases c with rfl | rfl | rfl | rfl
  all_goals norm_num [center, owner, msg, rootsAt, loc, coeff, site]
  all_goals grind (splits := 0)

set_option maxHeartbeats 2500000 in
-- Expand the locator products and reduce all marked identities modulo z^8 + 1.
private theorem mark3 {z : F} (hz : IsPrimitiveRoot z 16) (j : Fin 16)
    (h : j ∈ marks 3) : (msg z 3).eval (site z j) = center z j := by
  have c : j = 4 ∨ j = 5 ∨ j = 11 ∨ j = 12 :=
    (by decide +kernel : ∀ j, j ∈ marks 3 → j = 4 ∨ j = 5 ∨ j = 11 ∨ j = 12) j h
  have h8 := minus_one hz
  rcases c with rfl | rfl | rfl | rfl
  all_goals norm_num [center, owner, msg, rootsAt, loc, coeff, site]
  all_goals grind (splits := 0)

set_option maxHeartbeats 2500000 in
-- Expand the locator products and reduce all marked identities modulo z^8 + 1.
private theorem mark4 {z : F} (hz : IsPrimitiveRoot z 16) (j : Fin 16)
    (h : j ∈ marks 4) : (msg z 4).eval (site z j) = center z j := by
  have c : j = 6 ∨ j = 9 ∨ j = 11 ∨ j = 14 :=
    (by decide +kernel : ∀ j, j ∈ marks 4 → j = 6 ∨ j = 9 ∨ j = 11 ∨ j = 14) j h
  have h8 := minus_one hz
  rcases c with rfl | rfl | rfl | rfl
  all_goals norm_num [center, owner, msg, rootsAt, loc, coeff, site]
  all_goals grind (splits := 0)

set_option maxHeartbeats 2500000 in
-- Expand the locator products and reduce all marked identities modulo z^8 + 1.
private theorem mark5 {z : F} (hz : IsPrimitiveRoot z 16) (j : Fin 16)
    (h : j ∈ marks 5) : (msg z 5).eval (site z j) = center z j := by
  have c : j = 3 ∨ j = 4 ∨ j = 9 ∨ j = 12 :=
    (by decide +kernel : ∀ j, j ∈ marks 5 → j = 3 ∨ j = 4 ∨ j = 9 ∨ j = 12) j h
  have h8 := minus_one hz
  rcases c with rfl | rfl | rfl | rfl
  all_goals norm_num [center, owner, msg, rootsAt, loc, coeff, site]
  all_goals first | (apply Or.inl; grind (splits := 0)) | grind (splits := 0)

set_option maxHeartbeats 2500000 in
-- Expand the locator products and reduce all marked identities modulo z^8 + 1.
private theorem mark6 {z : F} (hz : IsPrimitiveRoot z 16) (j : Fin 16)
    (h : j ∈ marks 6) : (msg z 6).eval (site z j) = center z j := by
  have c : j = 3 ∨ j = 12 ∨ j = 14 ∨ j = 15 :=
    (by decide +kernel : ∀ j, j ∈ marks 6 → j = 3 ∨ j = 12 ∨ j = 14 ∨ j = 15) j h
  have h8 := minus_one hz
  rcases c with rfl | rfl | rfl | rfl
  all_goals norm_num [center, owner, msg, rootsAt, loc, coeff, site]
  all_goals grind (splits := 0)

set_option maxHeartbeats 2500000 in
-- Expand the locator products and reduce all marked identities modulo z^8 + 1.
private theorem mark7 {z : F} (hz : IsPrimitiveRoot z 16) (j : Fin 16)
    (h : j ∈ marks 7) : (msg z 7).eval (site z j) = center z j := by
  have c : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 9 ∨ j = 12 ∨ j = 14 ∨ j = 15 :=
    (by decide +kernel : ∀ j, j ∈ marks 7 →
      j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 9 ∨ j = 12 ∨ j = 14 ∨ j = 15) j h
  have h8 := minus_one hz
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [center, owner, msg, rootsAt, loc, coeff, site]
  all_goals grind (splits := 0)

private theorem at_mark {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 8)
    (j : Fin 16) (h : j ∈ marks i) : (msg z i).eval (site z j) = center z j := by
  fin_cases i
  · exact False.elim (List.not_mem_nil h)
  · exact mark1 z j h
  · exact mark2 hz j h
  · exact mark3 hz j h
  · exact mark4 hz j h
  · exact mark5 hz j h
  · exact mark6 hz j h
  · exact mark7 hz j h

private theorem at_root (z : F) (i : Fin 8) (j : Fin 16)
    (hj : j ∈ rootsAt i) : (msg z i).eval (site z j) = 0 := by
  have aux (s : List (Fin 16)) (hs : j ∈ s) : (loc z s).eval (site z j) = 0 := by
    induction s with
    | nil => simp at hs
    | cons k s ih =>
      rcases List.mem_cons.mp hs with h | h
      · simp [loc, h]
      · simp [loc, ih h]
  have hi : i ≠ 7 := by
    rintro rfl
    exact List.not_mem_nil hj
  simp [msg, hi, aux _ hj]

private theorem two_ne {z : F} (hz : IsPrimitiveRoot z 16) : (2 : F) ≠ 0 := by
  intro h
  have he : z ^ 8 = z ^ 0 := by
    rw [minus_one hz, pow_zero, neg_eq_iff_add_eq_zero]
    simpa only [one_add_one_eq_two] using h
  have := hz.pow_inj (by decide) (by decide) he
  omega

private theorem diff {z : F} (hz : IsPrimitiveRoot z 16)
    (j k : Fin 16) (h : j ≠ k) : site z j - site z k ≠ 0 :=
  sub_ne_zero.mpr (fun he => h (Fin.ext (hz.pow_inj j.isLt k.isLt he)))

private theorem nonzero {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 8) (hi : i ≠ 0) :
    msg z i ≠ 0 := by
  obtain ⟨j, hm, ho, h0, h1, h8⟩ :=
    (by decide +kernel : ∀ a, a ≠ 0 → ∃ j, j ∈ marks a ∧ owner j = 1 ∧
      j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 8) i hi
  intro h
  have eq := at_mark hz i j hm
  rw [h, eval_zero, center, ho] at eq
  have ne := diff hz j
  exact (by simp [msg, coeff, rootsAt, loc, two_ne hz, ne 0 h0, ne 1 h1, ne 8 h8] :
    (msg z 1).eval (site z j) ≠ 0) eq.symm

private theorem last_apart {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 8) (hi : i ≠ 7) :
    (fun j => (msg z i).eval (site z j)) ≠ (fun j => (msg z 7).eval (site z j)) := by
  obtain ⟨j, h5, h6, h14, hj⟩ :=
    (by decide +kernel : ∀ a, a ≠ 7 → ∃ j : Fin 16, j ≠ 5 ∧ j ≠ 6 ∧ j ≠ 14 ∧
      ((j ∈ rootsAt a ∧ j ∈ rootsAt 1) ∨ (j ∈ marks a ∧ owner j = 1))) i hi
  intro h
  have he : (msg z i).eval (site z j) = (msg z 1).eval (site z j) := by
    rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [at_root z i j ha, at_root z 1 j hb]
    · rw [at_mark hz i j ha, center, hb]
  have e : (msg z 7).eval (site z j) = (msg z 1).eval (site z j) :=
    (congrFun h j).symm.trans he
  have ne := diff hz j
  have nz : (loc z [5, 6, 14]).eval (site z j) ≠ 0 := by
    simp [loc, ne 5 h5, ne 6 h6, ne 14 h14]
  have e' : ((loc z [0, 1, 8]).eval (site z j) - (loc z [5, 6, 14]).eval (site z j)) * 2 =
      (loc z [0, 1, 8]).eval (site z j) * 2 := by
    simpa [msg, rootsAt, coeff] using e
  exact nz (sub_eq_self.mp (mul_right_cancel₀ (two_ne hz) e'))

private def zeros (i : Fin 8) := (rootsAt i).toFinset

private theorem apart {z : F} (hz : IsPrimitiveRoot z 16) :
    Function.Injective (fun i j => (msg z i).eval (site z j)) := by
  intro a b eq
  by_contra h
  by_cases ha7 : a = 7
  · subst a
    exact last_apart hz b (Ne.symm h) eq.symm
  by_cases hb7 : b = 7
  · subst b
    exact last_apart hz a ha7 eq
  let S := zeros a ∪ zeros b
  have large : 4 ≤ S.card :=
    (by decide +kernel : ∀ i j, i ≠ j → i ≠ 7 → j ≠ 7 →
      4 ≤ (zeros i ∪ zeros j).card) a b h ha7 hb7
  have inj : Function.Injective (site z) := fun i j he => Fin.ext (hz.pow_inj i.isLt j.isLt he)
  have ha : msg z a = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun j : S => site z j.val)
      (inj.comp Subtype.val_injective)
    · intro j
      rcases mem_union.mp j.property with hj | hj
      · exact at_root z a _ (List.mem_toFinset.mp hj)
      · exact (congrFun eq j.val).trans (at_root z b _ (List.mem_toFinset.mp hj))
    · rw [Fintype.card_coe]
      exact (degree z a).trans_le large
  have hb : msg z b = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
    · intro j
      exact (congrFun eq j).symm.trans (by change (msg z a).eval (site z j) = 0; rw [ha, eval_zero])
    · rw [Fintype.card_fin]
      exact (degree z b).trans_le (by decide)
  by_cases h0 : a = 0
  · exact nonzero hz b (fun he => h (h0.trans he.symm)) hb
  · exact nonzero hz a h0 ha

/-- A single centre with eight distinct words at seven or more agreements. -/
theorem eight [DecidableEq F] {z : F} (hz : IsPrimitiveRoot z 16) :
    ∃ (f : Fin 8 → F[X]) (y : Fin 16 → F),
      (∀ i, (f i).natDegree < 4) ∧
      Function.Injective (fun i (j : Fin 16) => (f i).eval (z ^ j.val)) ∧
      ∀ i, 7 ≤ Code.agree (fun j => (f i).eval (z ^ j.val)) y := by
  refine ⟨msg z, center z, degree z, apart hz, ?_⟩
  intro i
  have count : ∀ a, 7 ≤ (zeros a ∪ (marks a).toFinset).card := by decide +kernel
  apply (count i).trans
  apply card_le_card
  intro j hj
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases mem_union.mp hj with h | h
  · have hx : j ∈ zeros 0 := (by decide +kernel : ∀ a, zeros a ⊆ zeros 0) i h
    have hy : center z j = 0 := by
      have ho : owner j = 0 :=
        (by decide +kernel : ∀ a, a ∈ zeros 0 → owner a = 0) j hx
      simp [center, ho, msg, coeff]
    exact (at_root z i j (List.mem_toFinset.mp h)).trans hy.symm
  · exact at_mark hz i j (List.mem_toFinset.mp h)

#print axioms eight

/-- In the prize conventions the code list size is at least eight
at radius 9/16 for every order-sixteen coset and every positive width. -/
theorem smooth [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (m : ℕ) [NeZero m] :
    8 ≤ Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 4 : Set (I → F))) (9 / 16) := by
  classical
  obtain ⟨z, a, e, hz, he⟩ := SmoothPowerOrbit.reindex D hn
  obtain ⟨f, y, deg, inj, hit⟩ := eight hz
  let E : Fin 16 ↪ F := ⟨fun j => z ^ j.val, fun j k h => Fin.ext (hz.pow_inj j.isLt k.isLt h)⟩
  let w (i : Fin 8) (j : I) (_ : Fin m) := (f i).eval (z ^ (e j).val)
  let center' (j : I) (_ : Fin m) := y (e j)
  have unique : Function.Injective w := by
    intro i k h
    apply inj
    funext j
    simpa [w] using congrFun (congrFun h (e.symm j)) 0
  let W := univ.image w
  have size : W.card = 8 := (card_image_of_injective _ unique).trans (by simp)
  have ball : (W : Set (I → Fin m → F)) ⊆ closeCodewordsRel
      (interleavedCodeSet (κ := Fin m) (ReedSolomon.code D 4 : Set (I → F)))
      center' (9 / 16) := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    apply mem_closeCodewordsRel_iff.mpr
    constructor
    · intro j
      apply SmoothDomainMcaEquivalence.mem_code_scale (E := E)
        (w := fun x => (f i).eval (E x)) e a he
      exact ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval (f i) (deg i) (fun _ => rfl)
    · have enough : 7 ≤ Code.agree (w i) center' := by
        apply (hit i).trans
        unfold Code.agree
        apply card_le_card_of_injOn e.symm
        · intro j hj
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          funext k
          simpa [w, center'] using (mem_filter.mp hj).2
        · exact e.symm.injective.injOn
      have bound := relHammingDist_le_one_sub_div_of_le_agree enough
      norm_num [hn] at bound ⊢
      exact bound
  simpa [size] using encard_le_Lambda_of_subset_closeCodewordsRel ball

#print axioms smooth

end ProximityGap.EightCubics
