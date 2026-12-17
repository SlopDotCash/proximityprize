/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Projecting compatible fixed-word tensors

The tensor slots are evaluations. Any permitted subspaces can be used, in particular
symmetric message slots with one locator slot. The actual chain has no factorials.
An explicit separating set per message gives the cutoff. Extra hits are allowed.
-/
noncomputable section

open Finset Module
namespace ProximityGap.FixedWord

variable {K I X : Type} [Field K] [Fintype I]

/-- The first `d` slots are message sites and the last site evaluates the locator. -/
abbrev Tensor (K X : Type) (d : ℕ) := (Fin d → X) → X → K

/-- The tensor contributed by a single message with a chosen locator. -/
def pure (f l : X → K) (d : ℕ) : Tensor K X d :=
  fun w x => (∏ j, f (w j)) * l x

/-- A linear combination with the same coefficient vector in every degree. -/
def moment (f l : I → X → K) (d : ℕ) : (I → K) →ₗ[K] Tensor K X d where
  toFun c := ∑ i, c i • pure (f i) (l i) d
  map_add' a b := by simp [add_smul, sum_add_distrib]
  map_smul' a b := by simp [smul_sum, mul_smul]

/-- Insert the locator site into the first message slot. -/
def diag {d : ℕ} (T : Tensor K X (d + 1)) : Tensor K X d :=
  fun w x => T (Fin.cons x w) x

/-- Multiplication on the locator slot, fixed across degrees. -/
def scale (y : X → K) {d : ℕ} (T : Tensor K X d) : Tensor K X d :=
  fun w x => y x * T w x

variable (f l : I → X → K) (y : X → K)

theorem moment_apply (c : I → K) (d : ℕ) (w : Fin d → X) (x : X) :
    moment f l d c w x = ∑ i, c i * ((∏ j, f i (w j)) * l i x) := by
  simp [moment, pure]

/-- The common-word identity couples two consecutive degrees. -/
theorem step (h : ∀ i x, f i x * l i x = y x * l i x) (c : I → K) (d : ℕ) :
    diag (moment f l (d + 1) c) = scale y (moment f l d c) := by
  funext w x
  simp only [diag, scale, moment_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_sum]
  apply sum_congr rfl
  intro i _
  calc
    _ = c i * (∏ j, f i (w j)) * (f i x * l i x) := by ring
    _ = _ := by rw [h]; ring

/-- Filter coefficients by annihilation of the lower degrees. -/
def vanishing (d : ℕ) : Submodule K (I → K) where
  carrier := {c | ∀ j < d, moment f l j c = 0}
  add_mem' := by
    intro c b hc hb j hj
    rw [map_add, hc j hj, hb j hj, add_zero]
  zero_mem' := by intro j _; exact map_zero _
  smul_mem' := by
    intro a c hc j hj
    rw [map_smul, hc j hj, smul_zero]

/-- The first slot of the truncated chain. The set spanned is a linear projection.
The initial equation is void in degree zero. -/
def projected (C : ∀ d, Submodule K (Tensor K X d)) (a b : ℕ) :
    Submodule K (Tensor K X a) :=
  Submodule.span K {t | ∃ T : ∀ j, Tensor K X j, T a = t ∧
    (∀ j, a ≤ j → j ≤ a + b → T j ∈ C j) ∧
    (∀ j, a = j + 1 → diag (T (j + 1)) = 0) ∧
    (∀ j, a ≤ j → j < a + b → diag (T (j + 1)) = scale y (T j))}

private theorem rank_step [Finite X] (C : ∀ d, Submodule K (Tensor K X d))
    (hC : ∀ d i, pure (f i) (l i) d ∈ C d)
    (h : ∀ i x, f i x * l i x = y x * l i x) (a b : ℕ) :
    finrank K (vanishing f l a) ≤
      finrank K (projected y C a b) + finrank K (vanishing f l (a + 1)) := by
  let _ := Fintype.ofFinite X
  let g := (moment f l a).domRestrict (vanishing f l a)
  have hi : g.range ≤ projected y C a b := by
    rintro t ⟨c, rfl⟩
    apply Submodule.subset_span
    refine ⟨fun j => moment f l j c.val, rfl, ?_, ?_, ?_⟩
    · intro j _ _
      exact Submodule.sum_mem _ fun i _ => (C j).smul_mem _ (hC j i)
    · intro j hj
      rw [step f l y h, c.property j (by omega)]
      funext w x
      simp [scale]
    · intro j _ _
      exact step f l y h c.val j
  have he : vanishing f l a ⊓ (moment f l a).ker = vanishing f l (a + 1) := by
    ext c
    change ((∀ j < a, moment f l j c = 0) ∧ moment f l a c = 0) ↔
      ∀ j < a + 1, moment f l j c = 0
    exact ⟨fun h j hj => if e : j = a then e.symm ▸ h.2 else h.1 j (by omega),
      fun h => ⟨fun j hj => h j (by omega), h a (by omega)⟩⟩
  have hk : finrank K g.ker = finrank K (vanishing f l (a + 1)) := by
    rw [← Submodule.finrank_map_subtype_eq (vanishing f l a) g.ker]
    have hmap : Submodule.map (vanishing f l a).subtype g.ker = vanishing f l (a + 1) := by
      unfold g
      rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype, he]
    rw [hmap]
  rw [← g.finrank_range_add_finrank_ker, hk]
  exact Nat.add_le_add_right (Submodule.finrank_mono hi) _

private theorem residual (c : I → K) (x : X) (a : ℕ)
    (hc : c ∈ vanishing f l (a + 1)) :
    (fun i => c i * (f i x - y x)) ∈ vanishing f l a := by
  intro j hj
  funext w u
  have h₁ := congrFun (congrFun (hc (j + 1) (by omega)) (Fin.cons x w)) u
  have h₂ := congrFun (congrFun (hc j (by omega)) w) u
  simp only [moment_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply] at h₁ h₂ ⊢
  have H := congrArg₂ (fun a b : K => a - y x * b) h₁ h₂
  rw [mul_zero, sub_zero, mul_sum, ← sum_sub_distrib] at H
  refine Eq.trans ?_ H
  exact sum_congr rfl fun i _ => by ring

private theorem isolated (c : I → K) (s : Finset X) (hc : c ∈ vanishing f l (s.card + 1)) :
    (fun i => c i * ∏ x ∈ s, (f i x - y x)) ∈ vanishing f l 1 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simpa using hc
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at hc
    simp only [prod_insert hx, ← mul_assoc]
    exact ih _ (residual f l y c x (s.card + 1) hc)

/-- A projected dimension sum bounds the entire family. The depths are independent.
Each separator consists of fewer than `m` actual misses, meeting every other hit set. -/
theorem card_le_sum_projected [Finite X] (C : ∀ d, Submodule K (Tensor K X d))
    (hC : ∀ d i, pure (f i) (l i) d ∈ C d)
    (h : ∀ i x, f i x * l i x = y x * l i x)
    (hl : ∀ i, ∃ x, l i x ≠ 0) (b : ℕ → ℕ) (m : ℕ)
    (sep : ∀ i, ∃ s : Finset X, s.card < m ∧
      (∀ x ∈ s, f i x ≠ y x) ∧ ∀ j, j ≠ i → ∃ x ∈ s, f j x = y x) :
    Fintype.card I ≤ ∑ a ∈ range m, finrank K (projected y C a (b a)) := by
  classical
  have hz : vanishing f l m = ⊥ := by
    apply le_bot_iff.mp
    intro c hc
    change c = 0
    funext i
    obtain ⟨s, hs, hi, hj⟩ := sep i
    obtain ⟨x, hx⟩ := hl i
    have hz := isolated f l y c s (fun j hj => hc j (by omega)) 0 (by decide)
    have he := congrFun (congrFun hz Fin.elim0) x
    rw [moment_apply, sum_eq_single i] at he
    · simp only [Fintype.prod_empty, one_mul, Pi.zero_apply] at he
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hx)).resolve_right
        (prod_ne_zero_iff.mpr fun x h => sub_ne_zero.mpr (hi x h))
    · intro j _ hji
      obtain ⟨v,hv,hjv⟩ := hj j hji
      rw [prod_eq_zero hv (sub_eq_zero.mpr hjv), mul_zero, zero_mul]
    · simp
  have bound (t : ℕ) : finrank K (vanishing f l 0) ≤
      (∑ a ∈ range t, finrank K (projected y C a (b a))) + finrank K (vanishing f l t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, Nat.add_assoc]
      exact ih.trans (Nat.add_le_add_left (rank_step f l y C hC h t (b t)) _)
  have h₀ : vanishing f l 0 = ⊤ := by
    ext c
    simp [vanishing]
  have hb := bound m
  rw [h₀, hz, finrank_top, finrank_fintype_fun_eq_card] at hb
  simpa using hb

#print axioms ProximityGap.FixedWord.card_le_sum_projected

end ProximityGap.FixedWord
