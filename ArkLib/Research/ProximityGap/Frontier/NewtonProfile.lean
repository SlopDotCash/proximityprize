/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.NewtonSylvester
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Choose

/-! # Constructing the Newton profile without adjoining roots

At the right endpoint of each interval choose the largest ordinate
exponent minimizing the scaled mixed order. Every coefficient lies
above the sum of the resulting truncated heights. No completeness,
ramification or separability assumption is needed.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.NewtonSylvester

variable {K : Type*} [Field K]

/-- Scaled order at slope i/S. -/
noncomputable def cost (F : K[X][X]) (a : K) (S i j : ℕ) : ℕ :=
  S * (F.coeff j).rootMultiplicity a + i*j

/-- A sequence of right-endpoint minimizers, breaking ties in favor
of the larger ordinate exponent. -/
structure Diagram (F : K[X][X]) (a : K) (S : ℕ) (x : ℕ → ℕ) : Prop where
  nonzero : ∀ i, F.coeff (x i) ≠ 0
  least : ∀ i j, F.coeff j ≠ 0 → cost F a S (i+1) (x i) ≤ cost F a S (i+1) j
  last : ∀ i j, F.coeff j ≠ 0 → x i < j → cost F a S (i+1) (x i) < cost F a S (i+1) j

theorem exists_diagram (F : K[X][X]) (a : K) (S : ℕ) (hf : F ≠ 0) :
    ∃ x, Diagram F a S x := by
  classical
  have aux (i : ℕ) : ∃ k, F.coeff k ≠ 0 ∧
      (∀ j, F.coeff j ≠ 0 → cost F a S (i+1) k ≤ cost F a S (i+1) j) ∧
      ∀ j, F.coeff j ≠ 0 → k < j → cost F a S (i+1) k < cost F a S (i+1) j := by
    let c := cost F a S (i+1)
    obtain ⟨b, hb, hmin⟩ := F.support.exists_min_image c (support_nonempty.mpr hf)
    let U := F.support.filter fun j => c j = c b
    have hu : U.Nonempty := ⟨b, mem_filter.mpr ⟨hb,rfl⟩⟩
    let k := U.max' hu
    obtain ⟨hk,hc⟩ := mem_filter.mp (U.max'_mem hu)
    refine ⟨k, mem_support_iff.mp hk, ?_, ?_⟩
    · intro j hj
      exact hc.le.trans (hmin j (mem_support_iff.mpr hj))
    · intro j hj hlt
      have hm := mem_support_iff.mpr hj
      refine lt_of_le_of_ne (hc.le.trans (hmin j hm)) ?_
      intro he
      exact (not_le.mpr hlt) (le_max' U j (mem_filter.mpr ⟨hm,he.symm.trans hc⟩))
  choose x hn hm hl using aux
  exact ⟨x, hn, hm, hl⟩

variable {F G : K[X][X]} {a y : K} {S : ℕ} {x z : ℕ → ℕ}

theorem Diagram.bound (h : Diagram F a S x) (i : ℕ) : x i ≤ F.natDegree :=
  le_natDegree_of_ne_zero (h.nonzero i)

theorem Diagram.antitone (h : Diagram F a S x) : Antitone x := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  have hi := h.least i (x j) (h.nonzero j)
  have hj := h.least j (x i) (h.nonzero i)
  unfold cost at hi hj
  by_contra! hx
  zify at hi hj hij hx
  nlinarith [mul_pos (sub_pos.mpr hij) (sub_pos.mpr hx)]

/-- A prefix estimate with any comparison ordinate k at least j.
At step i a minimizer below j adds nothing. Otherwise use the previous
bound at the minimizer and then the minimizing inequality. -/
theorem Diagram.prefix (h : Diagram F a S x) (j n : ℕ) :
    ∀ k, F.coeff k ≠ 0 → j ≤ k →
      ∑ i ∈ range n, (x i - j) ≤ S * (F.coeff k).rootMultiplicity a + n * (k-j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro k hk hj
    rw [sum_range_succ]
    by_cases hm : j ≤ x n
    · have h₁ := ih (x n) (h.nonzero n) hm
      have h₂ := h.least n k hk
      unfold cost at h₂
      have h₃ := Nat.add_le_add_right h₁ (x n - j)
      rw [add_assoc, ← Nat.succ_mul] at h₃
      apply h₃.trans
      suffices S * (F.coeff (x n)).rootMultiplicity a + (n+1)*(x n-j) + (n+1)*j ≤
          S * (F.coeff k).rootMultiplicity a + (n+1)*(k-j) + (n+1)*j by exact Nat.le_of_add_le_add_right this
      rw [add_assoc, add_assoc, ← Nat.mul_add, ← Nat.mul_add,
        Nat.sub_add_cancel hm, Nat.sub_add_cancel hj]
      exact h₂
    · have h₁ := ih k hk hj
      rw [Nat.succ_mul]
      omega

theorem Diagram.profile (h : Diagram F a S x) :
    Profile F a S (fun i : Fin S => x i.val) := by
  intro j hj
  unfold price
  rw [Fin.sum_univ_eq_sum_range (fun i => x i - j)]
  simpa using h.prefix j S j hj le_rfl

/-- At any mesh size, including a coarse mesh, the determinant
bounds the exact dot product of the two finite sequences. -/
theorem pair_of_diagrams (hS : 0 < S) (hd : 0 < F.natDegree + G.natDegree)
    (hf : Diagram (taylor (C y) F) a S x) (hg : Diagram (taylor (C y) G) a S z)
    (hne : resultant F G ≠ 0) :
    ∑ i ∈ range S, x i * z i ≤ S * (resultant F G).rootMultiplicity a := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => x i * z i)]
  exact pair_at_mark hS hd hf.profile hg.profile
    (fun i => by simpa only [natDegree_taylor] using hf.bound i.val)
    (fun i => by simpa only [natDegree_taylor] using hg.bound i.val) hne

theorem diagonal_of_diagram (hS : 0 < S) (hd : 0 < F.natDegree)
    (hd' : F.derivative.natDegree = F.natDegree - 1)
    (hf : Diagram (taylor (C y) F) a S x) (hne : resultant F F.derivative ≠ 0) :
    (∑ i ∈ range S, x i * (x i - 1)) + S * F.leadingCoeff.rootMultiplicity a ≤
      S * (resultant F F.derivative).rootMultiplicity a := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => x i * (x i - 1))]
  exact diagonal_at_mark hS hd hd' hf.profile
    (fun i => by simpa only [natDegree_taylor] using hf.bound i.val) hne

#print axioms exists_diagram
#print axioms pair_of_diagrams
#print axioms diagonal_of_diagram

end ProximityGap.NewtonSylvester
