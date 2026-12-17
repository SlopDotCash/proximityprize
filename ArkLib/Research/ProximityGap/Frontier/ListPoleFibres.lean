/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Fibre sizes and relations on a component of the curve of completing pairs

The geometric argument gives one function per graph component. Its degree
is the size of that component, and it is constant on every other component.
Here we check the resulting partition, the common factor for a space of
relations, and the dimension cost of encoding those relations by block.
-/

set_option autoImplicit false

namespace ProximityGap.ListPoleFibres
open Finset

variable {K V ι B α β : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over the algebraic closure, if every relation belongs to at least
one factor subspace then a single factor works for the whole kernel. -/
theorem common_factor [Finite ι] [Infinite K] (p : ι → Submodule K V)
    (cover : ∀ x : V, ∃ i, x ∈ p i) : ∃ i, p i = ⊤ := by
  by_contra! h
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p h
  obtain ⟨i, hi⟩ := cover x
  exact hx i hi

/-- Every other block fits into a single fibre of the function of i. -/
theorem sizes (block : B → Finset α) (f : B → α → β)
    (bounded : ∀ i (s : Finset α) (b : β), (∀ x ∈ s, f i x = b) → s.card ≤ (block i).card)
    (constant : ∀ i j, i ≠ j → ∃ b, ∀ x ∈ block j, f i x = b)
    (i j : B) : (block i).card = (block j).card := by
  have le : ∀ a b, (block a).card ≤ (block b).card := by
    intro a b
    by_cases h : b = a
    · simp [h]
    obtain ⟨c, hc⟩ := constant b a h
    exact bounded b _ c hc
  exact le_antisymm (le i j) (le j i)

/-- The common fibre size divides the number of poles. -/
theorem partition_size [Fintype B] [DecidableEq B] (poles : Finset α) (label : α → B)
    (m : ℕ) (sizesEq : ∀ b, (poles.filter fun x => label x = b).card = m) :
    poles.card = Fintype.card B * m := by
  have maps : (poles : Set α).MapsTo label (univ : Finset B) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise maps]
  simp [sizesEq]

/-- A prime number of poles precludes a proper partition into blocks
of size greater than one. -/
theorem prime_connected (n k m : ℕ) (h : n.Prime) (split : n = k * m)
    (edge : 1 < m) : k = 1 := by
  have dvd : m ∣ n := ⟨k, split.trans (Nat.mul_comm _ _)⟩
  have eq := (h.dvd_iff_eq (by omega : m ≠ 1)).mp dvd
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < m)
  simpa using split.symm.trans eq

/-- The nonzero relation coefficients come only from the unpinned
blocks. Record one coordinate per such block. -/
theorem kernel_cost [Fintype B] (coord : ι → V →ₗ[K] K)
    (separate : ∀ x y, (∀ i, coord i x = coord i y) → x = y)
    (rep : B → ι)
    (propagate : ∀ i, (∀ x, coord i x = 0) ∨
      ∃ b : B, ∃ c : K, ∀ x, coord i x = c * coord (rep b) x) :
    Module.finrank K V ≤ Fintype.card B := by
  let ev : V →ₗ[K] (B → K) := LinearMap.pi fun b => coord (rep b)
  have inj : Function.Injective ev := by
    intro x y h
    apply separate
    intro i
    rcases propagate i with zero | ⟨b, c, hbc⟩
    · rw [zero, zero]
    have same : coord (rep b) x = coord (rep b) y := congrFun h b
    rw [hbc, hbc, same]
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective inj

/-- If the only other pole in the block of infinity is zero,
then every unpinned pair has the same product. -/
theorem inversion (a x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (ne : x ≠ y)
    (agree : x + a / x = y + a / y) : x * y = a := by
  field_simp at agree
  have h : (x - y) * (x * y - a) = 0 := by
    linear_combination agree
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne))

#print axioms common_factor
#print axioms sizes
#print axioms partition_size
#print axioms prime_connected
#print axioms kernel_cost
#print axioms inversion

end ProximityGap.ListPoleFibres
