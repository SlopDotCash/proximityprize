/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointProductWitness

/-! # General joint-cap Taylor rank bound from supported products

The seven-term product bound is now an inequality for the actual truncated
third-order Taylor map on every homogeneous derivative band, over every field.
There is no assumption supplying kernel polynomials, a rank oracle, or geometry.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointProductRank
open MvPolynomial Finset Module ThirdTaylorParent ThirdTaylorParentBand
open ThirdJointProductWitness ThirdJointInitialRank
noncomputable section
variable {F : Type*} [Field F]

/-- Contact guaranteed by a supported seven-parent replacement product. -/
def contact (W cap : ℕ) (e : Exp) : ℕ := e 2 + 2 * e 3 +
  ThirdJointContactGain.gain (e 0) (e 1) (e 2)
    (W - (e 1 + 2 * e 2 + 3 * e 3)) (cap - (e 2 + e 3))

/-- The lexicographic initial key distinguishes all monomials of one degree. -/
theorem key_injective {a b : Exp}
    (hd : a 0 + a 1 + a 2 + a 3 = b 0 + b 1 + b 2 + b 3)
    (hk : key a = key b) : a = b := by
  have hI := congrArg (fun k : ℕ ×ₗ (ℕ ×ₗ ℕ) => (ofLex k).1) hk
  have h2 := congrArg (fun k : ℕ ×ₗ (ℕ ×ₗ ℕ) => (ofLex (ofLex k).2).1) hk
  have h3 := congrArg (fun k : ℕ ×ₗ (ℕ ×ₗ ℕ) => (ofLex (ofLex k).2).2) hk
  change a 1 + 2 * a 2 + 3 * a 3 = b 1 + 2 * b 2 + 3 * b 3 at hI
  change a 2 = b 2 at h2
  change a 3 = b 3 at h3
  ext i
  fin_cases i <;> dsimp at * <;> omega

/-- Each exponent supplies its own supported unit-initial polynomial. -/
theorem supported (t lo W cap : ℕ) {e : Exp} (he : e ∈ band t lo W cap) :
    ∃ P : MvPolynomial (Fin 4) F,
      Initial key P e ∧ P.support ⊆ band t lo W cap ∧
      taylor P ∈ restrictWeightedOrder outputWeight (contact W cap e) := by
  obtain ⟨P, hP⟩ := optimal_witness (F := F) (e 0) (e 1) (e 2) (e 3)
    (W - (e 1 + 2 * e 2 + 3 * e 3)) (cap - (e 2 + e 3))
  have heq : exponent (e 0) (e 1) (e 2) (e 3) = e := by
    ext i
    fin_cases i <;> simp [exponent]
  rw [heq] at hP
  refine ⟨P, hP.initial, ?_, hP.contact⟩
  intro a ha
  have hp := hP.support a ha
  have he' := (mem_band t lo W cap e).mp he
  apply (mem_band t lo W cap a).mpr
  omega

/-- Every high-contact pivot removes one dimension from the actual Taylor image. -/
theorem rank_plus_kernels (t lo W cap c : ℕ) :
    rank (F := F) t lo W cap c +
      ((band t lo W cap).filter fun e => c ≤ contact W cap e).card ≤
      (band t lo W cap).card := by
  classical
  let S := band t lo W cap
  let U := S.filter (fun e => c ≤ contact W cap e)
  have hex : ∀ e : U, ∃ P : MvPolynomial (Fin 4) F,
      Initial key P e.val ∧ P.support ⊆ S ∧
      taylor P ∈ restrictWeightedOrder outputWeight c := by
    intro e
    have he := mem_filter.mp e.property
    obtain ⟨P, hp, hs, hc⟩ := supported (F := F) t lo W cap he.1
    exact ⟨P, hp, hs, restrictWeightedOrder_anti outputWeight he.2 hc⟩
  choose P hP using hex
  have hinj : Function.Injective (fun e : U => key e.val) := by
    intro a b h
    apply Subtype.ext
    have ha := (mem_band t lo W cap a.val).mp (mem_filter.mp a.property).1
    have hb := (mem_band t lo W cap b.val).mp (mem_filter.mp b.property).1
    exact key_injective (ha.1.trans hb.1.symm) h
  have h := rank_of_initials key S c P Subtype.val
    (fun e => (hP e).1) hinj (fun e => (hP e).2.1) (fun e => (hP e).2.2)
  simpa only [Fintype.card_coe, rank, S, U] using h

/-- The all-block rank formula is an unconditional upper bound, not an equality. -/
theorem rank_bound (t lo W cap c : ℕ) :
    rank (F := F) t lo W cap c ≤
      ((band t lo W cap).filter fun e => contact W cap e < c).card := by
  classical
  have h := rank_plus_kernels (F := F) t lo W cap c
  have hc := card_filter_add_card_filter_not (s := band t lo W cap)
    (p := fun e => c ≤ contact W cap e)
  simp only [not_le] at hc
  omega

/-- A directly enumerable bound using triples of positive-jet exponents. -/
def bound (t lo W cap c : ℕ) : ℕ :=
  ((triples t lo W cap).filter fun q => q.2.1 + 2 * q.2.2 +
    ThirdJointContactGain.gain (t - q.1 - q.2.1 - q.2.2) q.1 q.2.1
      (W - (q.1 + 2 * q.2.1 + 3 * q.2.2)) (cap - (q.2.1 + q.2.2)) < c).card

/-- Executable triple count for the universal rank bound. -/
theorem rank_le_bound (t lo W cap c : ℕ) :
    rank (F := F) t lo W cap c ≤ bound t lo W cap c := by
  classical
  have h := rank_bound (F := F) t lo W cap c
  rw [band, filter_image] at h
  have hi : Function.Injective (fun q : ℕ × ℕ × ℕ =>
      exponent (t - q.1 - q.2.1 - q.2.2) q.1 q.2.1 q.2.2) := by
    intro a b he
    exact Prod.ext (congrArg (fun e : Exp => e 1) he)
      (Prod.ext (congrArg (fun e : Exp => e 2) he) (congrArg (fun e : Exp => e 3) he))
  rw [card_image_of_injective _ hi] at h
  simpa [bound, contact, exponent] using h

/-- The previous table-certified block follows from the uniform formula alone. -/
theorem block156 : rank (F := F) 16 10 18 5 16 ≤ 156 := by
  have h := rank_le_bound (F := F) 16 10 18 5 16
  have hc : bound 16 10 18 5 16 = 156 := by decide +kernel
  rwa [hc] at h

#print axioms key_injective
#print axioms supported
#print axioms rank_plus_kernels
#print axioms rank_bound
#print axioms rank_le_bound
#print axioms block156
end
end ProximityGap.ThirdJointProductRank
