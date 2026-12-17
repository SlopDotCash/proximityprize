/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PrizeMaximalSupport

/-!
# Cubic products on a quotient grid

The omitted positions give independent products by a triangular test.
A common vanishing set with complete polynomial space in the message
space forces other minimal supports inside it, even for a one-dimensional
defect. This file also checks the arithmetic for the two populations.
The geometric reduction is in the companion note cubic-locator-quotient.md.
-/

namespace ProximityGap.CubicLocatorQuotient

open Module PrizeMaximalSupport

section Omitted

variable {K E α ι : Type*} [Field K] [AddCommGroup E] [Module K E] [Fintype ι]

/-- A triangular test for products indexed by their omitted sets.
In the application the testing functional evaluates a form at the
polynomial whose roots are precisely the omitted positions. -/
theorem omission_independent (S : ι → Finset α) (hinj : Function.Injective S)
    (v : ι → E) (test : ι → E →ₗ[K] K)
    (diag : ∀ i, test i (v i) ≠ 0)
    (off : ∀ i j, ¬ S i ⊆ S j → test i (v j) = 0) :
    LinearIndependent K v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  by_contra hj
  let T := Finset.univ.filter fun i => a i ≠ 0
  have hT : T.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image T (fun i => (S i).card) hT
  have ai := (Finset.mem_filter.mp hi).2
  have h := congrArg (test i) ha
  rw [map_sum, Finset.sum_eq_single i] at h
  · rw [map_smul, smul_eq_mul, map_zero] at h
    exact mul_ne_zero ai (diag i) h
  · intro k _ hki
    rw [map_smul, smul_eq_mul]
    by_cases hk : a k = 0
    · rw [hk, zero_mul]
    have hnk : ¬ S i ⊆ S k := fun hsub =>
      hki (hinj (Finset.eq_of_subset_of_card_le hsub
        (hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))).symm)
    rw [off _ _ hnk, mul_zero]
  · simp

end Omitted

section Defect

variable {K E α : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [DecidableEq α]

/-- A complete subspace W(C) ⊆ U can be added without increasing the
image in E/U. If there is a nonzero intersection, minimality forces
the remaining support into C. The predicate allows arbitrary bounds
on the dimension of the quotient image. -/
theorem forced_into_union (U : Submodule K E) (W : Finset α → Submodule K E)
    (D : ℕ) (dim : ∀ I, finrank K (W I) = D - I.card)
    (anti : ∀ {I J}, I ⊆ J → W J ≤ W I)
    (union : ∀ I J, W (I ∪ J) = W I ⊓ W J)
    (T C : Finset α) (complete : W C ≤ U)
    (minimal : ∀ I, I ⊆ T → W I ≤ W T ⊔ U → T.card ≤ I.card)
    (meets : 0 < finrank K (W T ⊓ W C : Submodule K E)) :
    T ⊆ C := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (W T) (W C)
  rw [← union, dim, dim, dim] at hsum
  rw [← union, dim] at meets
  have ht : W T ⊔ W C ≤ W (T ∩ C) :=
    sup_le (anti Finset.inter_subset_left) (anti Finset.inter_subset_right)
  have heq : W T ⊔ W C = W (T ∩ C) := by
    apply Submodule.eq_of_le_of_finrank_le ht
    rw [dim]
    have h := Finset.card_union_add_card_inter T C
    omega
  have hle : W (T ∩ C) ≤ W T ⊔ U := by
    rw [← heq]
    exact sup_le_sup_left complete _
  exact Finset.inter_eq_left.mp
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (minimal _ Finset.inter_subset_left hle))

/-- The nonzero triple intersection needed for the common-union argument. -/
theorem triple_meets (A B C U : Submodule K E) (hA : A ≤ U) (hB : B ≤ U)
    (hC : C ≤ U)
    (h : 2 * finrank K U < finrank K A + finrank K B + finrank K C) :
    0 < finrank K ((A ⊓ B) ⊓ C : Submodule K E) := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) C
  have h₃ := Submodule.finrank_mono (sup_le hA hB)
  have h₄ := Submodule.finrank_mono (sup_le (inf_le_left.trans hA : A ⊓ B ≤ U) hC)
  omega

/-- Two compatible local interpolants glue in the same affine translate.
The two quotient images are independent, expressed here by the intersection
of their inverse images being exactly U. -/
theorem glue (A B U : Submodule K E)
    (h : (A ⊔ U) ⊓ (B ⊔ U) = U) {x y : E} (hd : x - y ∈ U) (hab : x - y ∈ A ⊔ B) :
    ∃ z, x - z ∈ A ∧ z - y ∈ B ∧ x - z ∈ U := by
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hab
  have haU : a ∈ U := by
    rw [← h]
    refine ⟨Submodule.mem_sup_left ha, Submodule.mem_sup.mpr ⟨-b, B.neg_mem hb, x-y, hd, ?_⟩⟩
    rw [← he]
    abel
  refine ⟨x - a, ?_, ?_, ?_⟩
  · simpa only [sub_sub_cancel] using ha
  · rw [show x - a - y = b by rw [sub_right_comm, ← he, add_sub_cancel_left]]
    exact hb
  · simpa only [sub_sub_cancel] using haU

end Defect

/-- Height of the largest allowed rank-two flat in the remaining population. -/
def flatSize (r a : ℕ) : ℕ := (r + a) / 2 + 2

/-- Lower bound on the number of ordered independent pairs. -/
def pairs (r h : ℕ) : ℕ := r ^ 2 - max (r * h / 2) ((h - 1)^2 + r - h + 1)

/-- Empty, one-, two- and three-position omissions. -/
def slots (r a : ℕ) : ℕ :=
  let h := flatSize r a
  let p := pairs r h
  1 + r + p / 2 + p * (r - h) / 6

/-- Largest excess ruled out by the uniform calculation in each band. -/
def maxExcess (r : ℕ) : ℕ := if r ≤ 62 then 10 else if r ≤ 64 then 9 else 8

def ceiling : ℕ := 150334559236740881313530621764097805032

private def row (i a : ℕ) : Bool :=
  let r := 61 + i
  decide (3 * a ≤ r → 0 < slots r a ∧
    (a + 1) * binom (136 - a) (133 - r) / (134 - r) +
      binom (136 + maxExcess r) r / slots r a ≤ ceiling)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- All twelve splits, retaining the end cases even where earlier bounds apply. -/
theorem table :
    (List.range 12).all (fun i => (List.range 25).all (row i)) = true := by
  decide +kernel

/-- A uniform consequence of the two population inequalities. -/
theorem population_bound {r a excess fixed rest : ℕ}
    (hr : 61 ≤ r) (hr' : r ≤ 72) (ha : 3 * a ≤ r)
    (hc : excess ≤ maxExcess r)
    (hf : fixed * (134 - r) ≤ (a + 1) * (136 - a).choose (133 - r))
    (ht : rest * slots r a ≤ (136 + excess).choose r) :
    fixed + rest ≤ ceiling ∧ fixed + rest < budget := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h := List.all_eq_true.mp table i (List.mem_range.mpr (by omega))
  have h' := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
  unfold row at h'
  have hh := of_decide_eq_true h' ha
  have htot : fixed + rest ≤ ceiling := by
    apply le_trans _ hh.2
    rw [binom_eq, binom_eq]
    exact Nat.add_le_add ((Nat.le_div_iff_mul_le (by omega)).mpr hf)
      ((Nat.le_div_iff_mul_le hh.1).mpr (ht.trans (Nat.choose_le_choose _ (by omega))))
  exact ⟨htot, htot.trans_lt (by decide)⟩

#print axioms omission_independent
#print axioms forced_into_union
#print axioms triple_meets
#print axioms glue
#print axioms table
#print axioms population_bound

end ProximityGap.CubicLocatorQuotient
