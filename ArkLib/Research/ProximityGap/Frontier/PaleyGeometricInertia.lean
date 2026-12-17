/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic

/-!
# A coordinate argument for geometric branch points

The distance-d graph joins two exponents when their difference has
absolute value d. For an asymmetric exponent set, an invariant family
of vectors whose two endpoint coordinates agree modulo constants must
vanish after normalization. This is the finite step in the argument
using divided inertia on two-torsion.
-/

namespace ProximityGap.PaleyGeometricInertia

open Finset

variable {F : Type*} [AddCommGroup F]

/-- The graph Laplacian. The input is extended by zero outside A. -/
def lap (A : Finset ℤ) (d : ℤ) (z : ℤ → F) (i : ℤ) : F :=
  (if i - d ∈ A then z i - z (i - d) else 0) +
    (if i + d ∈ A then z i - z (i + d) else 0)

/-- The representative in the quotient by constants which vanishes at zero. -/
def act (A : Finset ℤ) (d : ℤ) (z : ℤ → F) (i : ℤ) : F :=
  if i ∈ A then lap A d z i - lap A d z 0 else 0

/-- At a zero coordinate the Laplacian reads the two neighboring values. -/
theorem lap_zero {A : Finset ℤ} {z : ℤ → F} (d i : ℤ)
    (hout : ∀ j, j ∉ A → z j = 0) (hi : z i = 0) :
    lap A d z i = -(z (i - d) + z (i + d)) := by
  unfold lap
  rw [hi]
  have h (j : ℤ) : (if j ∈ A then (0 : F) - z j else 0) = -z j := by
    by_cases hj : j ∈ A
    · simp [hj]
    · simp [hj, hout j hj]
  rw [h, h, neg_add]

/-- A reflection symmetry and one translation recurrence force zero. -/
theorem recurrence {A : Finset ℤ} {D k : ℤ} {z : ℤ → F}
    (hk : 0 < k) (hD : k < D) (hout : ∀ j, j ∉ A → z j = 0)
    (hlo : ∀ j ∈ A, 0 ≤ j) (hhi : ∀ j ∈ A, j ≤ D)
    (h₀ : z 0 = 0) (h₁ : z D = 0)
    (symm : ∀ d, 0 < d → d < D → z d = z (D - d))
    (step : ∀ d, 0 < d → d < D → z d = z (k - d) + z (k + d)) :
    ∀ j, z j = 0 := by
  classical
  intro j
  by_contra hj
  let S := A.filter fun i => z i ≠ 0
  have hjA : j ∈ A := Classical.byContradiction fun hn => hj (hout j hn)
  have hs : S.Nonempty := ⟨j, mem_filter.mpr ⟨hjA, hj⟩⟩
  let d := S.max' hs
  obtain ⟨hdA, hd⟩ := mem_filter.mp (show d ∈ S from S.max'_mem hs)
  have hh (i : ℤ) (hi : d < i) : z i = 0 := by
    by_contra hn
    have hiA : i ∈ A := Classical.byContradiction fun h => hn (hout i h)
    exact (not_lt_of_ge (show i ≤ d from le_max' S i (mem_filter.mpr ⟨hiA, hn⟩))) hi
  have hd0 : 0 < d := lt_of_le_of_ne (hlo d hdA) (by intro he; exact hd (by rw [← he, h₀]))
  have hdD : d < D := lt_of_le_of_ne (hhi d hdA) (by intro he; exact hd (by rw [he, h₁]))
  have hkd : z (k - d) = 0 := by
    by_cases ha : 0 < k - d
    · rw [symm (k - d) ha (by omega)]
      exact hh _ (by omega)
    rcases (not_lt.mp ha).eq_or_lt with he | he
    · rw [he, h₀]
    · exact hout _ fun h => (not_lt_of_ge (hlo _ h)) he
  exact hd (by rw [step d hd0 hdD, hkd, hh (k + d) (by omega), add_zero])

/-- It suffices to know that the normalized family is closed under each
distance operator and vanishes at both endpoints. -/
theorem asymmetric {A : Finset ℤ} {D k : ℤ} (W : (ℤ → F) → Prop)
    (hlo : ∀ i ∈ A, 0 ≤ i) (hhi : ∀ i ∈ A, i ≤ D) (hD : D ∈ A)
    (hk : k ∈ A) (hk0 : 0 < k) (hkD : k < D) (hmiss : D - k ∉ A)
    (hsupp : ∀ z, W z → ∀ i, i ∉ A → z i = 0)
    (hz : ∀ z, W z → z 0 = 0 ∧ z D = 0)
    (hact : ∀ z, W z → ∀ d, 0 < d → d < D → W (act A d z)) :
    ∀ z, W z → ∀ j, z j = 0 := by
  have hzero (z : ℤ → F) (hw : W z) (d : ℤ) (hd : 0 < d) :
      lap A d z 0 = -z d := by
    rw [lap_zero d 0 (hsupp z hw) (hz z hw).1, hsupp z hw (0 - d)
      (fun hi => by have := hlo _ hi; omega), zero_add, show (0 : ℤ) + d = d by omega]
  have hs (z : ℤ → F) (hw : W z) (d : ℤ) (hd : 0 < d) (hd' : d < D) :
      z d = z (D - d) := by
    have he := (hz _ (hact z hw d hd hd')).2
    rw [act, ite_eq_left hD, sub_eq_zero] at he
    rw [hzero z hw d hd, lap_zero d D (hsupp z hw) (hz z hw).2,
        hsupp z hw (D + d) (fun hi => by have := hhi _ hi; omega), add_zero] at he
    exact neg_injective he.symm
  have hzk (z : ℤ → F) (hw : W z) : z k = 0 :=
    (hs z hw k hk0 hkD).trans (hsupp z hw _ hmiss)
  intro z hw
  refine recurrence hk0 hkD (hsupp z hw) hlo hhi (hz z hw).1 (hz z hw).2 (hs z hw) ?_
  intro d hd hd'
  have he := hzk _ (hact z hw d hd hd')
  rw [act, ite_eq_left hk, sub_eq_zero] at he
  rw [hzero z hw d hd, lap_zero d k (hsupp z hw) (hzk z hw)] at he
  exact neg_injective he.symm

#print axioms lap_zero
#print axioms recurrence
#print axioms asymmetric

end ProximityGap.PaleyGeometricInertia
