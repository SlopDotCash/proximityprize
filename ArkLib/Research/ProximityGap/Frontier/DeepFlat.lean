/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting exact support witnesses in an affine space

Given affine site equations on a flat, count points isolated by their hit equations.
In the sampled scalar fold the ambient coordinates are one label and one message.
The condition on pure directions is the ordinary code distance bound.
-/

namespace ProximityGap.DeepBatch.Flat
open scoped Classical
open Finset Module
variable {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype I]
omit [FiniteDimensional F V] [Module F V] [AddCommGroup V] [Fintype I] in
private theorem incidences (s : Finset V) (J : Finset I) (P : V → I → Prop)
    {a b : ℕ} (ha : ∀ x ∈ s, a ≤ #{i ∈ J | P x i})
    (hb : ∀ i ∈ J, #{x ∈ s | P x i} ≤ b) : #s * a ≤ #J * b := by
  calc
    _ = ∑ _ ∈ s, a := by simp
    _ ≤ ∑ x ∈ s, #{i ∈ J | P x i} := sum_le_sum ha
    _ = ∑ i ∈ J, #{x ∈ s | P x i} := by simp only [card_filter]; rw [sum_comm]
    _ ≤ ∑ _ ∈ J, b := sum_le_sum hb
    _ = _ := by simp

omit [FiniteDimensional F V] in
/-- A bad label has no direction with scalar increment one on all hits inside
the space of directions preserving the replies. The distance bound excludes
a nonzero direction with scalar increment zero as well. -/
theorem isolated (z : V →ₗ[F] F) (E : I → V →ₗ[F] F) (b : I → F)
    {A d : ℕ} (hd : d < A)
    (hdist : ∀ v, v ≠ 0 → z v = 0 → #{i | E i v = 0} ≤ d)
    (D : Submodule F V) (x : V) (hhit : A ≤ #{i | E i x = b i})
    (hbad : ¬ ∃ v ∈ D, z v = 1 ∧ ∀ i, E i x = b i → E i v = 0) :
    ∀ v ∈ D, (∀ i, E i x = b i → E i v = 0) → v = 0 := by
  intro v hv h
  by_contra hn
  by_cases hz : z v = 0
  · have hsub : ({i | E i x = b i} : Finset I) ⊆ ({i | E i v = 0} : Finset I) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ i, h i (mem_filter.mp hi).2⟩
    exact (not_le.mpr hd) (hhit.trans ((card_le_card hsub).trans (hdist v hn hz)))
  · apply hbad
    refine ⟨(z v)⁻¹ • v, D.smul_mem _ hv, ?_, ?_⟩
    · simp [hz]
    · intro i hi
      simp [h i hi]

private theorem scale_ratio {m c d A n B : ℕ} (hc : c ≤ d) (hd : d < A) (ha : A ≤ n)
    (hm : m * (A-c) ≤ (n-c) * B) : m * (A-d) ≤ B * (n-d) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A-c by omega)
  calc
    _ = (m * (A-c)) * (A-d) := by ring
    _ ≤ ((n-c) * B) * (A-d) := Nat.mul_le_mul_right _ hm
    _ = B * ((n-c) * (A-d)) := by ring
    _ ≤ B * ((n-d) * (A-c)) := by
      apply Nat.mul_le_mul_left
      have he : (n-d)*(A-c) = (n-c)*(A-d)+(n-A)*(d-c) := by
        have h1 : n-c = n-d+(d-c) := by omega
        have h2 : A-c = A-d+(d-c) := by omega
        have h3 : n-d = n-A+(A-d) := by omega
        rw [h1, h2, h3]; ring
      omega
    _ = _ := by ring

omit [FiniteDimensional F V] in
/-- The distance bound controls the sites constant on a direction space
of dimension at least two. -/
theorem inactive (z : V →ₗ[F] F) (E : I → V →ₗ[F] F)
    {d : ℕ} (hdist : ∀ v, v ≠ 0 → z v = 0 → #{i | E i v = 0} ≤ d)
    (D : Submodule F V) (hD : 2 ≤ finrank F D) :
    #{i | D ≤ LinearMap.ker (E i)} ≤ d := by
  have hn : ¬ Function.Injective (z.domRestrict D) := by
    intro h
    have ht := LinearMap.finrank_le_finrank_of_injective h
    rw [finrank_self] at ht
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨u, v, he, huv⟩ := hn
  change z u.val = z v.val at he
  have hne : u.val - v.val ≠ 0 := sub_ne_zero.mpr (fun h => huv (Subtype.ext h))
  apply le_trans _ (hdist _ hne (by rw [map_sub, he, sub_self]))
  apply Finset.card_le_card
  intro i hi
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2 (D.sub_mem u.property v.property)⟩

/-- In dimension at most j+1, a family isolated by active site equations
has size at most n times the j-th power of the indicated distance ratio. -/
theorem flat_bound (z : V →ₗ[F] F) (E : I → V →ₗ[F] F) (b : I → F)
    {A d : ℕ} (hd : d < A) (ha : A ≤ Fintype.card I)
    (hdist : ∀ v, v ≠ 0 → z v = 0 → #{i | E i v = 0} ≤ d)
    (j : ℕ) (D : Submodule F V) (s : Finset V)
    (hr : finrank F D ≤ j+1)
    (hspan : ∀ x ∈ s, ∀ y ∈ s, x-y ∈ D)
    (hhit : ∀ x ∈ s, A ≤ #{i | E i x = b i})
    (hiso : ∀ x ∈ s, ∀ v ∈ D, (∀ i, E i x = b i → E i v = 0) → v = 0) :
    #s * (A-d)^j ≤ Fintype.card I * (Fintype.card I-d)^j := by
  induction j generalizing D s with
  | zero =>
    simp only [pow_zero, mul_one]
    by_cases hD : D = ⊥
    · have hs : #s ≤ 1 := by
        rw [card_le_one]
        intro x hx y hy
        have h := hspan x hx y hy
        rwa [hD, Submodule.mem_bot, sub_eq_zero] at h
      omega
    let J : Finset I := {i | ¬ D ≤ LinearMap.ker (E i)}
    have hj : #J ≤ Fintype.card I := card_le_univ _
    suffices #s * 1 ≤ #J * 1 by simpa using this.trans (Nat.mul_le_mul_right 1 hj)
    apply incidences s J (fun x i => E i x = b i)
    · intro x hx
      apply Finset.card_pos.mpr
      by_contra hn
      apply hD
      rw [eq_bot_iff]
      intro v hv
      apply (Submodule.mem_bot F).mpr
      apply hiso x hx v hv
      intro i hi
      by_contra h
      exact hn ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun hh => h (hh hv)⟩, hi⟩⟩
    · intro i hi
      have hlt : D ⊓ LinearMap.ker (E i) < D :=
        lt_of_le_of_ne inf_le_left (fun h => (mem_filter.mp hi).2 (inf_eq_left.mp h))
      have hz := Submodule.finrank_lt_finrank_of_lt hlt
      have hz' : D ⊓ LinearMap.ker (E i) = ⊥ :=
        Submodule.finrank_eq_zero.mp (by omega)
      rw [card_le_one]
      intro x hx y hy
      obtain ⟨hx, hxi⟩ := mem_filter.mp hx
      obtain ⟨hy, hyi⟩ := mem_filter.mp hy
      have hmem : x-y ∈ D ⊓ LinearMap.ker (E i) :=
        ⟨hspan x hx y hy, LinearMap.mem_ker.mpr (by rw [map_sub, hxi, hyi, sub_self])⟩
      rwa [hz', Submodule.mem_bot, sub_eq_zero] at hmem
  | succ j ih =>
    by_cases hr' : finrank F D ≤ j+1
    · rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (ih D s hr' hspan hhit hiso) (Nat.sub_le_sub_right ha d)
    let I₀ : Finset I := {i | D ≤ LinearMap.ker (E i)}
    let J : Finset I := {i | ¬ D ≤ LinearMap.ker (E i)}
    have hc : #I₀ ≤ d := inactive z E hdist D (by omega)
    have hsum : #I₀ + #J = Fintype.card I :=
      (Finset.card_filter_add_card_filter_not (s := univ)
        (fun i => D ≤ LinearMap.ker (E i))).trans (card_univ)
    have hl : ∀ x ∈ s, A - #I₀ ≤ #{i ∈ J | E i x = b i} := by
      intro x hx
      have hle : ({i | E i x = b i} : Finset I) ⊆ I₀ ∪ {i ∈ J | E i x = b i} := by
        intro i hi
        by_cases hi' : D ≤ LinearMap.ker (E i)
        · exact mem_union.mpr (.inl (show i ∈ I₀ from mem_filter.mpr ⟨mem_univ _, hi'⟩))
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩,
            (mem_filter.mp hi).2⟩))
      have ht := (hhit x hx).trans ((card_le_card hle).trans (card_union_le _ _))
      omega
    have hpos : 0 < (A-d)^j := Nat.pow_pos (by omega)
    have hu : ∀ i ∈ J, #{x ∈ s | E i x = b i} ≤
        Fintype.card I * (Fintype.card I-d)^j / (A-d)^j := by
      intro i hi
      rw [Nat.le_div_iff_mul_le hpos]
      have hlt : D ⊓ LinearMap.ker (E i) < D :=
        lt_of_le_of_ne inf_le_left (fun h => (mem_filter.mp hi).2 (inf_eq_left.mp h))
      have hz := Submodule.finrank_lt_finrank_of_lt hlt
      apply ih (D ⊓ LinearMap.ker (E i)) _ (by omega)
      · intro x hx y hy
        obtain ⟨hx, hxi⟩ := mem_filter.mp hx
        obtain ⟨hy, hyi⟩ := mem_filter.mp hy
        exact ⟨hspan x hx y hy, LinearMap.mem_ker.mpr (by rw [map_sub, hxi, hyi, sub_self])⟩
      · exact fun x hx => hhit x (mem_filter.mp hx).1
      · exact fun x hx v hv => hiso x (mem_filter.mp hx).1 v hv.1
    have hinc := incidences s J (fun x i => E i x = b i) hl hu
    have he : #J = Fintype.card I - #I₀ := by omega
    rw [he] at hinc
    have hsub := scale_ratio hc hd ha hinc
    rw [pow_succ, pow_succ]
    calc
      _ = #s * (A-d) * (A-d)^j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsub
      _ = (A-d)^j * (Fintype.card I * (Fintype.card I-d)^j / (A-d)^j) *
          (Fintype.card I-d) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
      _ = _ := by ring

#print axioms isolated
#print axioms inactive
#print axioms flat_bound

end ProximityGap.DeepBatch.Flat
