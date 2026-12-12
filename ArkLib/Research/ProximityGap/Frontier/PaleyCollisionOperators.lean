/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Max

/-!
# Irreducibility of the collision operators for shifted squares

Each operator has a distinguished edge from the base point to j. Additional
edges may join any earlier sites. In characteristic two and even dimension the
coordinate vectors correspond to the pairs consisting of the base and one site.
The proof works over every extension of the coefficient field.
-/

namespace ProximityGap.PaleyCollisionOperators

open Finset

variable {K : Type*} [Field K] {n : ℕ}

def unitVec (j : Fin n) : Fin n → K := fun i => if j = i then 1 else 0

def extra (M : Fin n → Finset (Fin n × Fin n)) (j : Fin n) (x : Fin n → K) :
    Fin n → K :=
  ∑ e ∈ M j, (x e.1 - x e.2) • (unitVec e.1 - unitVec e.2)

def collision (M : Fin n → Finset (Fin n × Fin n)) (j : Fin n) (x : Fin n → K) :
    Fin n → K :=
  ((∑ i, x i) - x j) • unitVec j + extra M j x

theorem irreducible (hn : (n : K) ≠ 1) (M : Fin n → Finset (Fin n × Fin n))
    (hm : ∀ j, ∀ e ∈ M j, e.1 < j ∧ e.2 < j)
    (W : Submodule K (Fin n → K))
    (hw : ∀ j, ∀ x ∈ W, collision M j x ∈ W)
    (v : Fin n → K) (hv : v ∈ W) (hnv : v ≠ 0) : W = ⊤ := by
  classical
  let S := ∑ i, v i
  let A := univ.filter fun j => S ≠ v j
  have hA : A.Nonempty := by
    by_contra h
    have he (i : Fin n) : v i = S := by
      by_contra hi
      exact h ⟨i, mem_filter.mpr ⟨mem_univ _, Ne.symm hi⟩⟩
    have hs : S = (n : K) * S := by
      calc
        S = ∑ _i : Fin n, S := sum_congr rfl fun i _ => he i
        _ = _ := by simp
    have hz : S = 0 := by
      apply (mul_eq_zero.mp (show ((n : K) - 1) * S = 0 by
        rw [sub_mul, one_mul, ← hs, sub_self])).resolve_left (sub_ne_zero.mpr hn)
    exact hnv (funext fun i => (he i).trans hz)
  let j := A.min' hA
  have hj := (mem_filter.mp (A.min'_mem hA)).2
  have hbefore (i : Fin n) (hi : i < j) : v i = S := by
    by_contra h
    exact (not_le.mpr hi) (min'_le A _ (mem_filter.mpr ⟨mem_univ _, Ne.symm h⟩))
  have hx : extra M j v = 0 := by
    refine sum_eq_zero fun e he => ?_
    rw [hbefore _ (hm j e he).1, hbefore _ (hm j e he).2, sub_self, zero_smul]
  have he : (unitVec j : Fin n → K) ∈ W := by
    have h := hw j v hv
    rw [collision, hx, add_zero] at h
    have h' := W.smul_mem (S - v j)⁻¹ h
    rw [inv_smul_smul₀ (sub_ne_zero.mpr hj)] at h'
    exact h'
  have step (a b : Fin n) (ha : (unitVec a : Fin n → K) ∈ W) (hne : a ≠ b)
      (hp : ∀ i < b, (unitVec i : Fin n → K) ∈ W) :
      (unitVec b : Fin n → K) ∈ W := by
    have h := hw b _ ha
    have ht : extra M b (unitVec a : Fin n → K) ∈ W := by
      refine W.sum_mem fun e he' => W.smul_mem _ ?_
      exact W.sub_mem (hp _ (hm b e he').1) (hp _ (hm b e he').2)
    rw [collision, W.add_mem_iff_left ht] at h
    have h₁ : (∑ i, (unitVec a : Fin n → K) i) = 1 := by simp [unitVec]
    have h₀ : (unitVec a : Fin n → K) b = 0 := ite_eq_right hne
    rwa [h₁, h₀, sub_zero, one_smul] at h
  let z : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩
  have hz : (unitVec z : Fin n → K) ∈ W := by
    by_cases h : j = z
    · exact h ▸ he
    · exact step j z he h fun i hi => False.elim (Nat.not_lt_zero i.val hi)
  let B := univ.filter fun i => (unitVec i : Fin n → K) ∉ W
  have hall (i : Fin n) : (unitVec i : Fin n → K) ∈ W := by
    by_contra hi
    have hb : B.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let b := B.min' hb
    have hnb : (unitVec b : Fin n → K) ∉ W := (mem_filter.mp (B.min'_mem hb)).2
    refine hnb (step z b hz (fun h => hnb (h ▸ hz)) ?_)
    intro l hl
    by_contra h
    exact (not_le.mpr hl) (min'_le B _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  have h : ∑ i, x i • (unitVec i : Fin n → K) = x := by
    funext i
    simp [sum_apply, unitVec, mul_ite]
  exact h ▸ W.sum_mem (fun i _ => W.smul_mem (x i) (hall i))

#print axioms irreducible

end ProximityGap.PaleyCollisionOperators
