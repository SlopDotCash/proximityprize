/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith

/-! # Short relations on a prescribed set of coordinates

For a binary Sidon family, a common additive invariant forces a small
integer relation inside *each* sufficiently large subset of the positions.
-/

set_option autoImplicit false
namespace ProximityGap.McaPolePairs
open Finset

variable {I A V : Type*} [Fintype I] [Fintype A] [Fintype V]

/-- If distinct ordered pairs with equal prefixes are decodable, the
diagonal costs just one word per label, regardless of prefix collisions. -/
theorem count (u : I → A) (v : I → I → V)
    (recover : ∀ i j k l, i ≠ j → k ≠ l → u i = u j → u k = u l →
      v i j = v k l → i = k ∧ j = l) :
    Fintype.card I ^ 2 ≤ Fintype.card A * (Fintype.card I + Fintype.card V) := by
  classical
  let s (a : A) := (univ : Finset I).filter fun i => u i = a
  let pairs := univ.sigma fun a : A => s a ×ˢ s a
  let code (p : Σ _ : A, I × I) : I ⊕ V :=
    if p.2.1 = p.2.2 then Sum.inl p.2.1 else Sum.inr (v p.2.1 p.2.2)
  have inj : Set.InjOn code pairs := by
    rintro ⟨a,i,j⟩ hp ⟨b,k,l⟩ hq h
    simp only [pairs, s, mem_coe, mem_sigma, mem_product, mem_univ, mem_filter,
      true_and] at hp hq
    obtain ⟨rfl, hj⟩ := hp
    obtain ⟨rfl, hl⟩ := hq
    by_cases h₁ : i = j
    · subst j
      by_cases h₂ : k = l
      · subst l
        have eq : i = k := by simpa [code] using h
        rw [eq]
      · simp [code, h₂] at h
    by_cases h₂ : k = l
    · simp [code, h₁, h₂] at h
    have eq : v i j = v k l := by simpa [code, h₁, h₂] using h
    obtain ⟨rfl, rfl⟩ := recover i j k l h₁ h₂ hj.symm hl.symm eq
    rfl
  have b := card_le_univ (pairs.image code)
  rw [card_image_of_injOn inj, Fintype.card_sum] at b
  simp only [pairs, card_sigma, card_product] at b
  have total : ∑ a, (s a).card = Fintype.card I := by
    simpa [s] using sum_card_fiberwise_eq_card_filter univ univ u
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a => (s a).card)
  simp only [total, card_univ, sq] at cs
  rw [sq]
  exact cs.trans (Nat.mul_le_mul_left _ b)

/-- Integer difference on the retained coordinates. -/
def delta (x : I → Fin 51 → Fin 2) (i j : I) (r : Fin 51) : ℤ :=
  ((x i r).val : ℤ) - ((x j r).val : ℤ)

theorem budget :
    let L := 154095187621958656428822154526901524485 - 40
    2^125 * (L + 3^80) < L^2 := by decide

/-- A common invariant may be written additively in any abelian group.
On prefix collisions its value on the retained sites is determined by
the signed suffix. Sidon is needed only among these collisions. -/
theorem short {G : Type*} [AddCommGroup G] (u : I → A) (v : I → I → V)
    (x : I → Fin 51 → Fin 2) (φ : (Fin 51 → ℤ) →+ G) (f : V → G)
    (inv : ∀ i j, u i = u j → φ (delta x i j) = f (v i j))
    (sidon : ∀ i j k l, i ≠ j → k ≠ l → u i = u j → u k = u l →
      v i j = v k l → delta x i j = delta x k l → i = k ∧ j = l)
    (hi : Fintype.card I = 154095187621958656428822154526901524485 - 40)
    (ha : Fintype.card A = 2 ^ 125) (hv : Fintype.card V = 3 ^ 80) :
    ∃ z : Fin 51 → ℤ, z ≠ 0 ∧ φ z = 0 ∧
      (∀ r, -2 ≤ z r ∧ z r ≤ 2) ∧ ∑ r, z r ^ 2 ≤ 204 := by
  by_contra h
  have recov : ∀ i j k l, i ≠ j → k ≠ l → u i = u j → u k = u l →
      v i j = v k l → i = k ∧ j = l := by
    intro i j k l hij hkl hu hw he
    apply sidon i j k l hij hkl hu hw he
    by_contra hn
    let z := delta x i j - delta x k l
    have box (r : Fin 51) : -2 ≤ z r ∧ z r ≤ 2 := by
      simp only [z, Pi.sub_apply, delta]
      omega
    apply h
    refine ⟨z, sub_ne_zero.mpr hn, ?_, box, ?_⟩
    · unfold z
      rw [map_sub, inv i j hu, inv k l hw, he, sub_self]
    have b : ∑ r, z r ^ 2 ≤ ∑ _r : Fin 51, (4 : ℤ) := by
      apply sum_le_sum
      intro r _
      obtain ⟨p,q⟩ := box r
      nlinarith
    simpa using b
  have b := count u v recov
  rw [hi, ha, hv] at b
  exact (Nat.not_lt_of_ge b) budget

#print axioms count
#print axioms budget
#print axioms short

end ProximityGap.McaPolePairs
