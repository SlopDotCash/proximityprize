/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Fill a hole on an extra decoder's line

The hole must keep a prescribed extra fold `x + δ*y = c`. Provided this
fold disagrees there with each of three heads, one can simultaneously add
three distinct head labels, avoiding 24 old labels and `δ`. This is the
new finite-field selection step for the 28-label cubic witness.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.ThreeHeadExtraHole
variable {F : Type*} [Field F] [Fintype F]

omit [Field F] in
private theorem avoid (S : Finset F) (h : S.card < Fintype.card F) :
    ∃ x : F, x ∉ S := by
  classical
  by_contra hn
  push Not at hn
  have hs : S = Finset.univ := Finset.eq_univ_of_forall hn
  simp [hs] at h

/-- The three new labels remain distinct from the prescribed fourth label. -/
theorem three_on_prescribed_line
    (a b : Fin 3 → F) (distinct : Function.Injective (fun i => (a i, b i)))
    (δ c : F) (off : ∀ i, a i + δ * b i ≠ c)
    (T : Finset F) (old : T.card ≤ 24) (large : 84 < Fintype.card F) :
    ∃ x y : F, ∃ g : Fin 3 → F,
      x + δ * y = c ∧ Function.Injective g ∧
      ∀ i, g i ∉ T ∧ g i ≠ δ ∧ y ≠ b i ∧ x + g i * y = a i + g i * b i := by
  classical
  let L : Fin 3 → F := fun i => a i + δ * b i - c
  have ln (i : Fin 3) : L i ≠ 0 := sub_ne_zero.mpr (off i)
  let U := ((Finset.univ : Finset (Fin 3)).product T).image
    (fun p => b p.1 + L p.1 / (p.2 - δ))
  let V := (Finset.univ : Finset (Fin 3 × Fin 3)).image
    (fun p => (L p.1 * b p.2 - L p.2 * b p.1) / (L p.1 - L p.2))
  let W := (Finset.univ : Finset (Fin 3)).image b
  have hu : U.card ≤ 72 := by
    calc
      U.card ≤ ((Finset.univ : Finset (Fin 3)).product T).card := Finset.card_image_le
      _ = 3 * T.card := by simp
      _ ≤ 72 := by omega
  have hv : V.card ≤ 9 := by
    exact (Finset.card_image_le).trans (by norm_num)
  have hw : W.card ≤ 3 := by
    exact (Finset.card_image_le).trans (by norm_num)
  have hcard : (U ∪ V ∪ W).card < Fintype.card F := by
    have h₁ := Finset.card_union_le U V
    have h₂ := Finset.card_union_le (U ∪ V) W
    omega
  obtain ⟨y, hy⟩ := avoid (U ∪ V ∪ W) hcard
  have yu : y ∉ U := fun h => hy (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have yv : y ∉ V := fun h => hy (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have yn (i : Fin 3) : y ≠ b i := by
    intro he
    exact hy (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩))
  let g : Fin 3 → F := fun i => δ + L i / (y - b i)
  have ge (i : Fin 3) : (g i - δ) * (y - b i) = L i := by
    dsimp [g]
    simp only [add_sub_cancel_left]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (yn i))
  have gd (i : Fin 3) : g i ≠ δ := by
    intro h
    have he := ge i
    rw [h, sub_self, zero_mul] at he
    exact ln i he.symm
  refine ⟨c - δ * y, y, g, by ring,?_,?_⟩
  · intro i j hij
    have eqn : L i * (y - b j) = L j * (y - b i) := by
      rw [← ge i, ← ge j, hij]
      ring
    by_cases hl : L i = L j
    · have hb : b i = b j := by
        have hm : L j * (b i - b j) = 0 := by linear_combination eqn - (y - b j) * hl
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (ln j))
      have ha : a i = a j := by
        dsimp [L] at hl
        linear_combination hl - δ * hb
      exact distinct (Prod.ext ha hb)
    · have he : y = (L i * b j - L j * b i) / (L i - L j) := by
        apply (eq_div_iff (sub_ne_zero.mpr hl)).mpr
        linear_combination eqn
      exact False.elim (yv (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, he.symm⟩))
  · intro i
    refine ⟨?_, gd i, yn i,?_⟩
    · intro ht
      have he : y = b i + L i / (g i - δ) := by
        have he : y - b i = L i / (g i - δ) := by
          apply (eq_div_iff (sub_ne_zero.mpr (gd i))).mpr
          linear_combination ge i
        linear_combination he
      exact yu (Finset.mem_image.mpr ⟨(i, g i),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, ht⟩,he.symm⟩)
    · have he := ge i
      dsimp [L] at he
      linear_combination he

#print axioms three_on_prescribed_line
end ProximityGap.ThreeHeadExtraHole
