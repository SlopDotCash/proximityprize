/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Finite ranks for compatible diagonal lifts

The obstruction to a continuation is the image in the quotient by the next block.
Independently cutting the leading space retains the ambient obstruction. The last
lemma sums projected ranks over the actual descending filtration of coefficients.
The application to symmetric tensors is written in projected-lifts.md.
-/

namespace ProximityPrize.ProjectedLifts

open Module LinearMap

variable {F C W Y Z : Type*} [Field F]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

omit [FiniteDimensional F W] in
/-- Dimension drop when the leading coefficient is exposed. -/
theorem step (A : Submodule F C) (T : C →ₗ[F] W) :
    finrank F ↥(A.map T) + finrank F ↥(A ⊓ ker T) = finrank F A := by
  have h := (T.domRestrict A).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq A
    ((ker T).comap A.subtype), Submodule.map_comap_subtype] at h
  exact h

/-- Rank lost to one further block, or to a whole stacked tail, after an arbitrary
restriction of the leading rows. The tail map stays ambient. -/
theorem obstruction (A : Submodule F W) (H : W →ₗ[F] Y) (δ : Z →ₗ[F] Y) :
    finrank F ↥(A.map ((range δ).mkQ.comp H)) +
      finrank F ↥(A ⊓ (range δ).comap H) = finrank F A := by
  have h := step A ((range δ).mkQ.comp H)
  rw [ker_comp, Submodule.ker_mkQ] at h
  exact h

/-- Cutting the first block loses at most the codimension of the cut from the
rank of any ambient obstruction. -/
theorem inherited (A : Submodule F W) (O : W →ₗ[F] Y) :
    finrank F (range O) + finrank F A ≤ finrank F ↥(A.map O) + finrank F W := by
  have h := Submodule.finrank_mono (inf_le_right : A ⊓ ker O ≤ ker O)
  have g := step A O
  have f := O.finrank_range_add_finrank_ker
  omega

/-- Sum the projected dimensions, allowing different target spaces at every degree.
The vanishing of the last coefficient subspace is the separation hypothesis. -/
theorem projected_bound {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    [∀ i, FiniteDimensional F (E i)]
    (A : ℕ → Submodule F C) (T : ∀ i, C →ₗ[F] E i) (P : ∀ i, Submodule F (E i))
    (m : ℕ) (hzero : A 0 = ⊤) (hsep : A m = ⊥)
    (hstep : ∀ i < m, A (i + 1) = A i ⊓ ker (T i))
    (hlift : ∀ i < m, (A i).map (T i) ≤ P i) :
    finrank F C ≤ ∑ i ∈ Finset.range m, finrank F (P i) := by
  have aux (d : ℕ) (hd : d ≤ m) :
      finrank F C ≤ (∑ i ∈ Finset.range d, finrank F (P i)) + finrank F (A d) := by
    induction d with
    | zero => rw [hzero]; simp
    | succ i ih =>
      rw [Finset.sum_range_succ, hstep i hd]
      have h := step (A i) (T i)
      have hle := Submodule.finrank_mono (hlift i hd)
      have hi := ih (Nat.le_of_succ_le hd)
      omega
  have h := aux m le_rfl
  rw [hsep] at h
  simpa using h

#print axioms step
#print axioms obstruction
#print axioms inherited
#print axioms projected_bound

end ProximityPrize.ProjectedLifts
