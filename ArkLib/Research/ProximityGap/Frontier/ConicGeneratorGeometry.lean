/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Projective conic incidence for the module-alphabet generator counterexample

The projective line is `Option F`; `none` is infinity. Quadratic forms use
coefficients `(X², XY, Y²)`. This file proves the odd-characteristic obstruction
to bijectivity of a degree-two projective map, in the precise incidence form
needed for generator MCA. No coding-theoretic hypotheses are assumed here.
-/

namespace ConicGenerator

variable {F : Type} [Field F]

abbrev Quad (F : Type) := F × F × F
abbrev Alphabet (F : Type) := F × F

/-- Evaluation at the zero of the corresponding linear factor. -/
def ev (i : Option F) (v : Quad F) : F :=
  match i with
  | none => v.1
  | some t => v.2.2 - t * v.2.1 + t ^ 2 * v.1

/-- Coefficient pairing with the projective generator `(1,t)` or `(0,1)`. -/
def pairing (s : Option F) (a b : F) : F :=
  match s with
  | none => b
  | some t => a + t * b

lemma pairing_unique {a b : F} (hn : a ≠ 0 ∨ b ≠ 0)
    {s t : Option F} (hs : pairing s a b = 0) (ht : pairing t a b = 0) : s = t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some t =>
      simp only [pairing] at hs ht
      simp [hs] at ht
      exact False.elim (hn.elim (fun h => h ht) (fun h => h hs))
  | some s =>
    cases t with
    | none =>
      simp only [pairing] at hs ht
      simp [ht] at hs
      exact False.elim (hn.elim (fun h => h hs) (fun h => h ht))
    | some t =>
      simp only [pairing] at hs ht
      have hb : b ≠ 0 := by
        intro h
        simp [h] at hs
        exact hn.elim (fun ha => ha hs) (fun hb => hb h)
      congr 1
      apply mul_right_cancel₀ hb
      linear_combination hs - ht

lemma pairing_transport {a b c d : F} (hn : a ≠ 0 ∨ b ≠ 0)
    (hdet : a * d - b * c = 0) {s : Option F}
    (hs : pairing s a b = 0) : pairing s c d = 0 := by
  cases s with
  | none =>
    simp only [pairing] at hs ⊢
    have ha : a ≠ 0 := hn.resolve_right (by simp [hs])
    apply (mul_eq_zero.mp (show a * d = 0 by simpa [hs] using hdet)).resolve_left ha
  | some t =>
    simp only [pairing] at hs ⊢
    have hb : b ≠ 0 := by
      intro h
      simp [h] at hs
      exact hn.elim (fun ha => ha hs) (fun hb => hb h)
    apply (mul_eq_zero.mp (show b * (c + t * d) = 0 by
      linear_combination d * hs - hdet)).resolve_left hb

/-- Any two quadratic forms have two distinct projective evaluation sites whose
value pairs have zero determinant. Odd characteristic is essential. -/
theorem quadratic_collision (hodd : (2 : F) ≠ 0) (A B : Quad F) :
    ∃ i j : Option F, i ≠ j ∧
      ev i A * ev j B - ev i B * ev j A = 0 := by
  let c := A.1 * B.2.1 - B.1 * A.2.1
  let d := A.1 * B.2.2 - B.1 * A.2.2
  by_cases hc : c ≠ 0
  · refine ⟨none, some (d / c), by simp, ?_⟩
    simp only [ev]
    dsimp [c, d] at *
    field_simp
    ring
  · have hc0 : c = 0 := not_ne_iff.mp hc
    by_cases hd : d = 0
    · refine ⟨none, some 0, by simp, ?_⟩
      simpa [ev, d] using hd
    · let e := A.2.1 * B.2.2 - B.2.1 * A.2.2
      by_cases he : e = 0
      · refine ⟨some 1, some (-1), ?_, ?_⟩
        · intro h
          have h1 : (1 : F) = -1 := Option.some.inj h
          apply hodd
          linear_combination h1
        · simp only [ev]
          dsimp [c, e] at hc0 he
          linear_combination -2 * he + 2 * hc0
      · refine ⟨some 0, some (e / d), ?_, ?_⟩
        · intro h
          have h0 : (0 : F) = e / d := Option.some.inj h
          exact he ((div_eq_zero_iff).mp h0.symm |>.resolve_right hd)
        · simp only [ev, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero]
          have hdc : d ≠ 0 := hd
          field_simp [hdc]
          dsimp [d, e]
          ring

variable [Fintype F]

/-- Incidence badness: the seed hits a factor plane which does not jointly
contain the two input syndromes. -/
def IncidenceBad (A B : Quad F) (s : Option F) : Prop :=
  ∃ i : Option F, pairing s (ev i A) (ev i B) = 0 ∧
    (ev i A ≠ 0 ∨ ev i B ≠ 0)

/-- Some projective seed is good, for every syndrome pair over an odd field. -/
theorem exists_good_seed (hodd : (2 : F) ≠ 0) (A B : Quad F) :
    ∃ s : Option F, ¬ IncidenceBad A B s := by
  classical
  by_contra! hall
  choose site hroot hn using hall
  have hinj : Function.Injective site := by
    intro s t hst
    apply pairing_unique (hn s) (hroot s)
    simpa [← hst] using hroot t
  have hsurj := (Finite.injective_iff_surjective).mp hinj
  obtain ⟨i, j, hij, hdet⟩ := quadratic_collision hodd A B
  obtain ⟨s, rfl⟩ := hsurj i
  obtain ⟨t, rfl⟩ := hsurj j
  have hst : s = t := pairing_unique (hn t)
    (pairing_transport (hn s) hdet (hroot s)) (hroot t)
  exact hij (congrArg site hst)

open Classical in
/-- The universal base numerator bound is exactly one less than the seed count. -/
theorem incidence_count_le (hodd : (2 : F) ≠ 0) (A B : Quad F) :
    (Finset.univ.filter (IncidenceBad A B)).card ≤ Fintype.card F := by
  classical
  obtain ⟨s, hs⟩ := exists_good_seed hodd A B
  have hsub : Finset.univ.filter (IncidenceBad A B) ⊆
      (Finset.univ : Finset (Option F)).erase s := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun he => hs (he ▸ ht)
  simpa using Finset.card_le_card hsub

#print axioms quadratic_collision
#print axioms exists_good_seed
#print axioms incidence_count_le

end ConicGenerator
