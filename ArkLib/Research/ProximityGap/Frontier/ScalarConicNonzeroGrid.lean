/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicThreeTagsSharp

/-! # Five nonzero matches between two translated scalar triangles

The usual six-match bound counts zero rows and columns. When both tag
coefficients are nonzero, these rows cannot explain a nonjoint event.
The surviving nonzero projective matches number at most five.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def NonzeroRelated (x y : Quad F) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ ∃ a : F, x = a • y

lemma NonzeroRelated.symm {x y : Quad F} (h : NonzeroRelated x y) : NonzeroRelated y x := by
  obtain ⟨hx,hy,a,ha⟩ := h
  have ha0 : a ≠ 0 := by intro hh; simp [hh] at ha; exact hx ha
  refine ⟨hy,hx,a⁻¹,?_⟩
  rw [ha,smul_smul,inv_mul_cancel₀ ha0,one_smul]

lemma NonzeroRelated.trans {x y z : Quad F}
    (h : NonzeroRelated x y) (h' : NonzeroRelated y z) : NonzeroRelated x z := by
  obtain ⟨hx,_,a,ha⟩ := h
  obtain ⟨_,hz,b,hb⟩ := h'
  exact ⟨hx,hz,a*b,by rw [ha,hb,smul_smul]⟩

open Classical in
lemma translated_triangle_line_count (h2 : (2 : F) ≠ 0) (i : Option F) (P d : Quad F) :
    (Finset.univ.filter (fun k : Fin 3 => ∃ a : F, P-vertex i k = a • d)).card ≤ 2 := by
  let u : Syn F := (Pi.single i 1,P)
  let v : Syn F := (0,d)
  apply (Finset.card_le_card (show
    Finset.univ.filter (fun k : Fin 3 => ∃ a : F, P-vertex i k = a • d) ⊆
      Finset.univ.filter (fun k : Fin 3 => column (i,k) ∈ Submodule.span F {u,v}) from ?_)).trans
      (block_in_pair_span_count h2 i u v)
  intro k hk
  obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hk).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have he : column (i,k) = u-a • v := by
    apply Prod.ext
    · simp [column,u,v]
    · change vertex i k = P-a • d
      rw [← ha]
      abel
  rw [he]
  exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

open Classical in
lemma related_triangle_row_count (h2 : (2 : F) ≠ 0) (i : Option F) (P d : Quad F) :
    (Finset.univ.filter (fun k : Fin 3 => NonzeroRelated d (P-vertex i k))).card ≤ 2 := by
  apply (Finset.card_le_card (show
    Finset.univ.filter (fun k : Fin 3 => NonzeroRelated d (P-vertex i k)) ⊆
      Finset.univ.filter (fun k : Fin 3 => ∃ a : F, P-vertex i k = a • d) from ?_)).trans
      (translated_triangle_line_count h2 i P d)
  intro k hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(NonzeroRelated.symm (Finset.mem_filter.mp hk).2).2.2⟩

def GridAdmissible (R : Fin 3 → Fin 3 → Bool) : Prop :=
  (∀ i, (Finset.univ.filter (fun j => R i j = true)).card ≤ 2) ∧
  (∀ j, (Finset.univ.filter (fun i => R i j = true)).card ≤ 2) ∧
  (∀ i j k l, R i j = true → R k j = true → R k l = true → R i l = true)

instance (R : Fin 3 → Fin 3 → Bool) : Decidable (GridAdmissible R) := by
  unfold GridAdmissible
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A 3x3 union of complete bipartite components, with degrees at most two,
has at most five edges. Finite Boolean check, independent of the field. -/
lemma boolean_grid_five : ∀ R : Fin 3 → Fin 3 → Bool, GridAdmissible R →
    (Finset.univ.filter (fun p : Fin 3 × Fin 3 => R p.1 p.2 = true)).card ≤ 5 := by decide

open Classical in
/-- The sharp nonzero part of the translated-triangle grid count. -/
theorem nonzero_triangle_grid_le_five (h2 : (2 : F) ≠ 0) (i j : Option F) (P Q : Quad F) :
    (Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
      NonzeroRelated (P-vertex i p.1) (Q-vertex j p.2))).card ≤ 5 := by
  let R : Fin 3 → Fin 3 → Bool := fun a b => decide (NonzeroRelated (P-vertex i a) (Q-vertex j b))
  have hR : GridAdmissible R := by
    constructor
    · intro a
      simpa [R] using related_triangle_row_count h2 j Q (P-vertex i a)
    constructor
    · intro b
      have he (a : Fin 3) : NonzeroRelated (P-vertex i a) (Q-vertex j b) ↔
          NonzeroRelated (Q-vertex j b) (P-vertex i a) :=
        ⟨NonzeroRelated.symm,NonzeroRelated.symm⟩
      simpa [R,he] using related_triangle_row_count h2 i P (Q-vertex j b)
    · intro a b c d hab hcb hcd
      simp only [R,decide_eq_true_eq] at hab hcb hcd ⊢
      exact hab.trans (hcb.symm.trans hcd)
  simpa [R] using boolean_grid_five R hR

#print axioms boolean_grid_five
#print axioms nonzero_triangle_grid_le_five
end ScalarConic
