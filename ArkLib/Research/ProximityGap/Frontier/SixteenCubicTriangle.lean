/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier._HalfPredecessorCoreFreshDecode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Three cubic heads for the sixteen-site quarter-rate boundary

The determinant identity constructs a noncollinear triangle from three
quadratic root pairs. The event bridge converts a seven-site joint core
and one fresh agreement into the literal eight-error MCA event.
The cyclotomic enumeration and characteristic sieve are external exact
certificates; this module does not assert their outputs as hypotheses of
a purported unconditional threshold theorem.
-/
set_option autoImplicit false
noncomputable section

namespace ProximityGap.SixteenCubicTriangle
open Polynomial
open scoped NNReal
variable {F : Type} [Field F]

/-- The quadratic vanishing on a designated pair. -/
def pair (a b : F) : F[X] := (X - C a) * (X - C b)

/-- The first numerator of linear interpolation on the third root pair. -/
def first (c d s t : F) : F[X] := C s * (X - C d) - C t * (X - C c)

/-- The second numerator interpolates the coordinate times the first data. -/
def second (c d s t : F) : F[X] :=
  C (c*s) * (X - C d) - C (d*t) * (X - C c)

/-- The two interpolants have a quadratic determinant with prescribed roots. -/
theorem interpolation_determinant (c d s t : F) :
    first c d s t * X - second c d s t = C (s-t) * pair c d := by
  simp only [first, second, pair, map_sub, map_mul]
  ring

/-- Clearing denominators preserves a determinant with all six prescribed roots.
Here s=B(c)A(d), t=B(d)A(c), and D=(c-d)A(c)A(d) in the construction. -/
theorem triangle_determinant (A B : F[X]) (c d s t D : F) :
    (A * first c d s t) * (C D * X * B) -
      (A * second c d s t) * (C D * B) =
      C (D*(s-t)) * A * B * pair c d := by
  simp only [first, second, pair, map_sub, map_mul]
  ring

/-- Away from the six roots, a nonzero determinant excludes collinearity
with the zero head. This is what gives three different hole directions. -/
theorem triangle_eval_ne (A B : F[X]) (c d s t D x : F)
    (hD : D ≠ 0) (hst : s ≠ t) (hA : A.eval x ≠ 0) (hB : B.eval x ≠ 0)
    (hc : x ≠ c) (hd : x ≠ d) :
    ((A * first c d s t) * (C D * X * B) -
      (A * second c d s t) * (C D * B)).eval x ≠ 0 := by
  rw [triangle_determinant]
  simp only [eval_mul, eval_C, pair, eval_sub, eval_X]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD (sub_ne_zero.mpr hst))
    hA) hB) (mul_ne_zero (sub_ne_zero.mpr hc) (sub_ne_zero.mpr hd))

omit [Field F] in
private theorem avoid [Fintype F] [DecidableEq F] (S : Finset F)
    (small : S.card < Fintype.card F) : ∃ x, x ∉ S := by
  by_contra! h
  have eq : S = Finset.univ := Finset.eq_univ_of_forall h
  simp [eq] at small

/-- Any three distinct head values admit three new finite folding labels,
avoiding 24 old labels. The explicit field-size bound covers all prime
powers in the budget window, including nonsplit characteristics. -/
theorem three_fresh_labels [Fintype F] [DecidableEq F]
    (a b : Fin 3 → F) (distinct : Function.Injective (fun i => (a i, b i)))
    (T : Finset F) (old : T.card ≤ 24) (large : 81 < Fintype.card F) :
    ∃ x y : F, ∃ g : Fin 3 → F, Function.Injective g ∧
      ∀ i, g i ∉ T ∧ y ≠ b i ∧ x + g i * y = a i + g i * b i := by
  classical
  obtain ⟨y, hy⟩ := avoid (Finset.univ.image b) (by
    have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := b)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega)
  have yn (i : Fin 3) : y ≠ b i := by
    intro eq
    exact hy (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, eq.symm⟩)
  let U := ((Finset.univ : Finset (Fin 3)).product T).image
    (fun p => a p.1 + p.2 * (b p.1 - y))
  let V := (Finset.univ : Finset (Fin 3 × Fin 3)).image
    (fun p => (a p.1 * (y - b p.2) - a p.2 * (y - b p.1)) / (b p.1 - b p.2))
  have ucard : U.card ≤ 72 := by
    calc
      U.card ≤ ((Finset.univ : Finset (Fin 3)).product T).card := Finset.card_image_le
      _ = 3 * T.card := by simp
      _ ≤ 72 := by omega
  have vcard : V.card ≤ 9 := by
    apply (Finset.card_image_le).trans
    norm_num
  obtain ⟨x, hx⟩ := avoid (U ∪ V) ((Finset.card_union_le U V).trans_lt (by omega))
  have xu : x ∉ U := fun h => hx (Finset.mem_union_left _ h)
  have xv : x ∉ V := fun h => hx (Finset.mem_union_right _ h)
  let g : Fin 3 → F := fun i => (a i - x) / (y - b i)
  have eq (i : Fin 3) : g i * (y - b i) = a i - x :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (yn i))
  refine ⟨x, y, g, ?_, ?_⟩
  · intro i j hij
    by_cases same : b i = b j
    · have h : a i - x = a j - x := by rw [← eq i, ← eq j, hij, same]
      have aa : a i = a j := by linear_combination h
      exact distinct (Prod.ext aa same)
    · have cross : (a i - x) * (y - b j) = (a j - x) * (y - b i) :=
        (div_eq_div_iff (sub_ne_zero.mpr (yn i)) (sub_ne_zero.mpr (yn j))).mp hij
      have xe : x = (a i * (y - b j) - a j * (y - b i)) / (b i - b j) := by
        apply (eq_div_iff (sub_ne_zero.mpr same)).mpr
        linear_combination -cross
      exact False.elim (xv (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, xe.symm⟩))
  · intro i
    refine ⟨?_, yn i, ?_⟩
    · intro ht
      have xe : x = a i + g i * (b i - y) := by linear_combination eq i
      exact xu (Finset.mem_image.mpr ⟨(i,g i),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, ht⟩, xe.symm⟩)
    · linear_combination eq i

/-- Seven joint matches and a nonjoint eighth match give an actual bad
scalar on the length-sixteen dimension-four code, over any field. -/
theorem core_event [Fintype F] [DecidableEq F]
    (domain : Fin 16 ↪ F) (u v : Fin 16 → F) (a b : F[X])
    (ha : a.degree < 4) (hb : b.degree < 4)
    (S : Finset (Fin 16)) (hS : S.card = 7)
    (core : ∀ i ∈ S, a.eval (domain i) = u i ∧ b.eval (domain i) = v i)
    (j : Fin 16) (hj : j ∉ S) (γ : F)
    (fresh : a.eval (domain j) + γ * b.eval (domain j) = u j + γ * v j)
    (different : (a.eval (domain j), b.eval (domain j)) ≠ (u j, v j)) :
    mcaEvent (ReedSolomon.code domain 4 : Set (Fin 16 → F)) (1/2) u v γ := by
  let rows : Code.WordStack F (Fin 2) (Fin 16) := ![u,v]
  have hm : (C γ * b).degree ≤ b.degree := by
    by_cases h : γ = 0
    · simp [h]
    · rw [degree_C_mul h]
  have hq : (a + C γ * b).degree < (4 : ℕ) := by
    exact (degree_add_le a (C γ * b)).trans_lt
      (max_lt ha (hm.trans_lt hb))
  apply ArkLib.ProximityGap.Frontier.HalfPredecessorCoreFreshDecode.mcaEvent_of_affine_core_fresh
    domain 4 (1/2) rows γ S j a b hj ha hb hq
  · omega
  · norm_num [hS, ← NNReal.coe_le_coe, NNReal.coe_sub (by norm_num : (1:ℝ≥0)/2 ≤ 1)]
  · exact core
  · simpa [rows] using fresh
  · exact different

/-- Change just the unused coordinate to create three simultaneous new
literal MCA events. All seven-site cores remain intact. -/
theorem fill_hole [Fintype F] [DecidableEq F]
    (domain : Fin 16 ↪ F) (u v : Fin 16 → F)
    (a b : Fin 3 → F[X]) (ha : ∀ i, (a i).degree < 4) (hb : ∀ i, (b i).degree < 4)
    (S : Fin 3 → Finset (Fin 16)) (hS : ∀ i, (S i).card = 7)
    (core : ∀ i, ∀ l ∈ S i, (a i).eval (domain l) = u l ∧ (b i).eval (domain l) = v l)
    (j : Fin 16) (hole : ∀ i, j ∉ S i)
    (distinct : Function.Injective (fun i => ((a i).eval (domain j), (b i).eval (domain j))))
    (T : Finset F) (old : T.card ≤ 24) (large : 81 < Fintype.card F) :
    ∃ x y : F, ∃ g : Fin 3 → F, Function.Injective g ∧ ∀ i, g i ∉ T ∧
      mcaEvent (ReedSolomon.code domain 4 : Set (Fin 16 → F)) (1/2)
        (Function.update u j x) (Function.update v j y) (g i) := by
  classical
  obtain ⟨x,y,g,ginj,hg⟩ := three_fresh_labels
    (fun i => (a i).eval (domain j)) (fun i => (b i).eval (domain j)) distinct T old large
  refine ⟨x,y,g,ginj,fun i => ⟨(hg i).1, ?_⟩⟩
  refine core_event domain (Function.update u j x) (Function.update v j y)
    (a i) (b i) (ha i) (hb i) (S i) (hS i) ?_ j (hole i) (g i) ?_ ?_
  · intro l hl
    have ne : l ≠ j := by rintro rfl; exact hole i hl
    simpa [Function.update_of_ne ne] using core i l hl
  · simpa using (hg i).2.2.symm
  · intro eq
    have h : (b i).eval (domain j) = y := by simpa using congrArg Prod.snd eq
    exact (hg i).2.1 h.symm

end ProximityGap.SixteenCubicTriangle
#print axioms ProximityGap.SixteenCubicTriangle.interpolation_determinant
#print axioms ProximityGap.SixteenCubicTriangle.triangle_determinant
#print axioms ProximityGap.SixteenCubicTriangle.triangle_eval_ne
#print axioms ProximityGap.SixteenCubicTriangle.three_fresh_labels
#print axioms ProximityGap.SixteenCubicTriangle.core_event
#print axioms ProximityGap.SixteenCubicTriangle.fill_hole
