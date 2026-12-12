/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularLocalRank

/-!
# Simultaneous fourth-order constraints on a clipped support

For arbitrary coefficient widths the actual stacked contact kernel has
dimension at least the sum of widths minus the number of sites times
the explicit local cost. For primary widths this proves the strict
dimension inequality needed to exceed the allowable common coefficient
degree. The assertions are uniform over fields and received values.
-/

namespace ProximityGap.TriangularContact
open ReedSolomon.HiddenDerivative PolynomialDifferential Finset Module

noncomputable section
variable {F : Type} [Field F]

/-- Index one column per allowed exponent and parameter power. -/
abbrev Labels (s : Caps) (w : Jet → ℕ) :=
  Σ j : ↥(jets s), Fin (w j.val)

def columns (s : Caps) (w : Jet → ℕ) (j : Labels s w) : SourceColumn 4 :=
  let e := j.1.val
  ⟨j.2.val, e.b, ![e.i,e.j,e.a,e.r]⟩

private theorem extract_col (s : Caps) (w : Jet → ℕ) (j : Labels s w) :
    extract (columns s w j).exponent = j.1.val := by
  let c := columns s w j
  change (⟨c.exponent (some 0), c.exponent (some (0:Fin 4).succ),
    c.exponent (some (1:Fin 4).succ), c.exponent (some (2:Fin 4).succ),
    c.exponent (some (3:Fin 4).succ)⟩ : Jet) = _
  simp only [SourceColumn.exponent_zero, SourceColumn.exponent_succ]
  rfl

theorem columns_injective (s : Caps) (w : Jet → ℕ) : Function.Injective (columns s w) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have h₁ := congrArg (fun c => extract c.exponent) h
  change extract (columns s w ⟨i,a⟩).exponent = extract (columns s w ⟨j,b⟩).exponent at h₁
  rw [extract_col, extract_col] at h₁
  have eq : i = j := Subtype.ext h₁
  subst j
  have eq' : a = b := Fin.ext (congrArg SourceColumn.x h)
  subst b
  rfl

/-- Actual simultaneous matrix rank, including the positive-order cut. -/
theorem stack_rank {n : ℕ} (s : Caps) (hs : Antitone s.X) (w : Jet → ℕ)
    (m : ℕ) (x y : Fin n → F) :
    (localConstraintMatrix m x y (columns s w)).rank ≤ n * cost s m := by
  apply (Matrix.rank_prod_rows_le_sum _).trans
  calc
    _ ≤ ∑ _ : Fin n, cost s m := by
      apply sum_le_sum
      intro i _
      exact clipped_rank s hs m (x i) (y i) (fun j : Labels s w => (columns s w j).exponent)
        (fun j => by rw [extract_col]; exact mem_jets.mp j.1.property)
    _ = _ := by simp

/-- Number of independent coefficient vectors satisfying all contact tests. -/
def nullity {n : ℕ} (s : Caps) (w : Jet → ℕ) (m : ℕ) (x y : Fin n → F) : ℕ :=
  finrank F (LinearMap.ker (localConstraintMatrix m x y (columns s w)).mulVecLin)

theorem stack_nullity {n : ℕ} (s : Caps) (hs : Antitone s.X) (w : Jet → ℕ)
    (m : ℕ) (x y : Fin n → F) :
    (∑ j : ↥(jets s), w j.val) ≤ nullity s w m x y + n * cost s m := by
  let B := localConstraintMatrix m x y (columns s w)
  have hr : finrank F (LinearMap.range B.mulVecLin) ≤ n * cost s m :=
    stack_rank s hs w m x y
  have hrn := B.mulVecLin.finrank_range_add_finrank_ker
  simp only [finrank_fintype_fun_eq_card, Labels, Fintype.card_sigma, Fintype.card_fin] at hrn
  change _ ≤ finrank F (LinearMap.ker B.mulVecLin) + _
  exact hrn.ge.trans ((add_le_add hr le_rfl).trans_eq (add_comm ..))

/-- The strict primary cutoff gives width L - D t. -/
def primaryWidth (D L : ℕ) (e : Jet) : ℕ := L - D*e.total

/-- Primary source surplus forces more than L independent coordinate vectors.
There is no positivity assumption on the individual truncated widths. -/
theorem primary_dimension {n : ℕ} (s : Caps) (hs : Antitone s.X)
    (m D L : ℕ) (x y : Fin n → F)
    (surplus : D * (∑ j : ↥(jets s), j.val.total) + n * cost s m + L <
      L * (jets s).card) :
    L < nullity s (primaryWidth D L) m x y := by
  have h := stack_nullity s hs (primaryWidth D L) m x y
  have ht : L * (jets s).card ≤
      (∑ j : ↥(jets s), primaryWidth D L j.val) + D * ∑ j : ↥(jets s), j.val.total := by
    rw [mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _ : ↥(jets s), L := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        unfold primaryWidth
        omega
  omega

#print axioms stack_nullity
#print axioms primary_dimension

end
end ProximityGap.TriangularContact
