/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedPromotion
import ArkLib.Research.ProximityGap.Frontier.TriangularLocalRank

/-! # From the actual contact matrix to the graded order sum

The weight and jet-degree caps and the grade 3t+2x are simultaneous.
Every admitted column contributes within the enlarged triangular sum.
The ordinal side is the same function used for weighted interpolation.
-/

set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative MvPolynomial PolynomialDifferential

namespace ProximityGap.GradedCurvature
open TriangularContact

def caps (W V k C : ℕ) : Caps := ⟨V,W,k,fun t => (C-3*t)/2⟩

def positive (e : Jet) : Tuple := ⟨e.i,e.j,e.a,e.r⟩

def rows (W V k C : ℕ) (t : Tuple) : Row := t.row W V k C

variable {W V k C : ℕ}

theorem fits_grade (hC : 3*V ≤ C) {e : Jet} (he : Fits (caps W V k C) e) :
    5*e.pos+3*e.b ≤ C := by
  simp only [Fits,caps,Jet.total] at he
  omega

private theorem need_eq (c d : ℕ) :
    Tuple.need c d = max ((d+3)/4) ((d+2-c)/3) := by
  unfold Tuple.need
  omega

private theorem extra_eq (c i d : ℕ) :
    Tuple.extra c i d = max ((d+2-i-Tuple.need c d)/3) ((d+1-i-Tuple.need c d-c)/2) := by
  unfold Tuple.extra
  omega

private theorem admits {e : Jet} {d : ℕ}
    (hg : 5*e.pos+3*e.b ≤ C)
    (ha : (positive e).accept (W-e.wt) (k-e.r) (min e.b ((C-5*e.pos-3*e.b)/2)) d) :
    Accepts (caps W V k C) e d := by
  rw [Tuple.accept,extra_eq,need_eq] at ha
  simp only [positive,Tuple.loss] at ha
  dsimp only [Accepts,caps,Jet.total]
  exact ⟨(le_min_iff.mp ha.1).1,by
    have := (le_min_iff.mp ha.1).2
    omega,(le_min_iff.mp ha.2.1).1,(le_min_iff.mp ha.2.1).2,ha.2.2⟩

theorem column_price (hC : 3*V ≤ C) {e : Jet} (he : Fits (caps W V k C) e) (m : ℕ) :
    ((m-e.b-saving (caps W V k C) m e : ℕ) : ℝ) ≤
      max ((m:ℝ) - (rows W V k C (positive e)).order e.b) 0 := by
  let d := (positive e).promotion (W-e.wt) (k-e.r) (min e.b ((C-5*e.pos-3*e.b)/2))
  have hsave : min (m-e.b) d ≤ saving (caps W V k C) m e := by
    rw [← card_range (min (m-e.b) d)]
    apply card_le_card
    intro j hj
    have hs := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),admits (fits_grade hC he)
      ((positive e).promotion_iff.mp (show j+1 ≤ d by omega))⟩
  rw [rows,Tuple.order_eq]
  change _ ≤ max ((m:ℝ) - ↑(e.b+d)) 0
  by_cases hl : e.b+d ≤ m
  · apply le_trans _ (le_max_left _ _)
    rw [← Nat.cast_sub hl]
    exact_mod_cast (show m-e.b-saving (caps W V k C) m e ≤ m-(e.b+d) by omega)
  · rw [show m-e.b-saving (caps W V k C) m e = 0 by omega,Nat.cast_zero]
    exact le_max_right _ _

/-- Any finite cover of the projected support can serve as the row set.
The production count uses all tuples of weight ≤ W and fourth exponent ≤ k. -/
theorem cost_le_rank (hC : 3*V ≤ C) (T : Finset Tuple)
    (ht : ∀ t : Tuple, t.wt ≤ W → t.r ≤ k → t ∈ T) (m : ℕ) :
    (cost (caps W V k C) m : ℝ) ≤ rank T (rows W V k C) m := by
  classical
  let key (e : ↥(jets (caps W V k C))) : Σ _ : Tuple, ℕ := ⟨positive e.val,e.val.b⟩
  have inj : Function.Injective key := by
    rintro ⟨⟨b,i,j,a,r⟩,he⟩ ⟨⟨b',i',j',a',r'⟩,hf⟩ eq
    have eb : b = b' := congrArg (fun x => x.2) eq
    have et : (⟨i,j,a,r⟩ : Tuple) = ⟨i',j',a',r'⟩ := congrArg (fun x => x.1) eq
    cases eb
    cases et
    rfl
  rw [cost,Nat.cast_sum,rank,sum_sigma']
  refine sum_le_sum_of_injOn key inj.injOn ?_ (fun e _ => column_price hC
    (mem_jets.mp e.property) m) (fun _ _ _ => le_max_right _ _)
  intro p hp
  obtain ⟨e,_,rfl⟩ := mem_image.mp hp
  have he := mem_jets.mp e.property
  have hg := fits_grade hC he
  refine mem_sigma.mpr ⟨ht (positive e.val) he.2.1 he.2.2.1,?_⟩
  have hd : e.val.b + e.val.pos ≤ V := he.1
  change e.val.b ∈ (range (V+1)).filter (fun b => b+e.val.pos ≤ V ∧ 5*e.val.pos+3*b ≤ C)
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hd,hg⟩

theorem matrix_rank {F J : Type} [Field F] [Fintype J]
    (hC : 3*V ≤ C) (T : Finset Tuple)
    (ht : ∀ t : Tuple, t.wt ≤ W → t.r ≤ k → t ∈ T)
    (m : ℕ) (x y : F) (es : J → JetVariable 4 →₀ ℕ)
    (he : ∀ i, Fits (caps W V k C) (extract (es i))) :
    ((Matrix.of fun j i => localConstraintCoordinatesAt m x y
       (monomial (es i) (1:F)) j).rank : ℝ) ≤ rank T (rows W V k C) m := by
  have hs : Antitone (caps W V k C).X := by
    intro a b hab
    dsimp only [caps]
    omega
  apply le_trans _ (cost_le_rank hC T ht m)
  exact_mod_cast (clipped_rank _ hs m x y es he)

#print axioms matrix_rank

end ProximityGap.GradedCurvature
