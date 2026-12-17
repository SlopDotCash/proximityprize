/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Random projections for sampled folds

A failed support with its sample replies defines a proper linear kernel.
This finite counting lemma handles a different kernel at each transcript.
-/
namespace ProximityGap.DeepBatch
open scoped Classical
open Finset

variable {F V T : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [Fintype T]

noncomputable def count (P : T → Prop) : ℕ := #{t | P t}

theorem count_sum (P : T → Prop) : count P = ∑ t, if P t then 1 else 0 := by
  simp [count]

/-- A nonzero linear form is nonzero on at least a (q-1)/q fraction of inputs. -/
theorem escape (L : V →ₗ[F] F) (hn : ∃ v, L v ≠ 0) :
    (Fintype.card F - 1) * Fintype.card V ≤
      Fintype.card F * count (fun v => L v ≠ 0) := by
  obtain ⟨v, hv⟩ := hn
  let f : F × {u : V // L u = 0} → V := fun p => p.1 • v + p.2.val
  have hinj : Function.Injective f := by
    rintro ⟨a, u⟩ ⟨b, w⟩ h
    change a • v + u.val = b • v + w.val at h
    have he := congrArg L h
    simp only [map_add, map_smul, u.property, w.property, add_zero, smul_eq_mul] at he
    have hab := mul_right_cancel₀ hv he
    subst b
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  have hk := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_subtype] at hk
  have hzero : Fintype.card F * count (fun u => L u = 0) ≤ Fintype.card V := hk
  have hsum : count (fun u => L u = 0) + count (fun u => L u ≠ 0) = Fintype.card V := by
    rw [count_sum, count_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : V, (1 : ℕ) := Finset.sum_congr rfl (fun u _ => by
        by_cases hu : L u = 0 <;> simp [hu])
      _ = _ := by simp
  rw [Nat.sub_mul, one_mul, Nat.sub_le_iff_le_add, add_comm]
  calc
    _ = Fintype.card F * count (fun u => L u = 0) +
        Fintype.card F * count (fun u => L u ≠ 0) := by rw [← mul_add, hsum]
    _ ≤ _ := Nat.add_le_add_right hzero _


/-- Each bad transcript can use its own failed support and separating form.
Averaging over directions turns a scaled bound on each projection into a bound
on all bad transcripts. The projected event may accept additional witnesses. -/
theorem transfer (A : T → Prop) (P : V → T → Prop) (d b : ℕ)
    (hw : ∀ t, A t → ∃ L : V →ₗ[F] F, (∃ v, L v ≠ 0) ∧ ∀ v, L v ≠ 0 → P v t)
    (hp : ∀ v, d * count (P v) ≤ b) :
    d * (Fintype.card F - 1) * count A ≤ Fintype.card F * b := by
  let q := Fintype.card F
  let n := Fintype.card V
  have one : ∀ t : T, (q - 1) * (if A t then 1 else 0) * n ≤
      q * count (fun v => P v t) := by
    intro t
    by_cases ht : A t
    · obtain ⟨L, hn, h⟩ := hw t ht
      simp only [ht, ↓reduceIte, mul_one]
      apply (escape L hn).trans
      apply Nat.mul_le_mul_left
      rw [count_sum, count_sum]
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : L v = 0
      · simp [hv]
      · simp [hv, h v hv]
    · simp [ht]
  have hn : 0 < n := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ = d * (∑ t, (q - 1) * (if A t then 1 else 0) * n) := by
      rw [count_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      unfold n q
      ring
    _ ≤ d * (∑ t : T, q * count (fun v => P v t)) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun t _ => one t))
    _ = q * (∑ v, d * count (P v)) := by
      simp only [count_sum, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      ring
    _ ≤ q * (∑ _v : V, b) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun v _ => hp v))
    _ = _ := by simp [q, n, mul_comm, mul_left_comm]


variable {W R D J : Type*} [AddCommGroup W] [Module F W]
    [AddCommGroup R] [Module F R] [Fintype R]
    [AddCommGroup D] [Module F D] [Fintype D]

omit [Fintype F] [Fintype V] in
/-- A single separating form suffices for the chosen support. -/
theorem separator (K : Submodule F W) (f : V →ₗ[F] W) {v : V} (h : f v ∉ K) :
    ∃ L : V →ₗ[F] F, (∃ x, L x ≠ 0) ∧ ∀ x, L x ≠ 0 → f x ∉ K := by
  obtain ⟨g, hg, hK⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨g.comp f, ⟨v, hg⟩, fun x hx hxK => hx ?_⟩
  change g (f x) = 0
  rw [← Submodule.mem_bot F, ← hK]
  exact Submodule.mem_map.mpr ⟨f x, hxK, rfl⟩

variable (K : T → J → Submodule F W)
    (Z : T → R →ₗ[F] W) (U : T → R →ₗ[F] D →ₗ[F] W)

/-- At some support, all combined rows fit but an input direction fails.
The submodule can depend on the sample tuple, which is part of the transcript. -/
def bad (t : T) : Prop :=
  ∃ s, (∀ r, Z t r ∈ K t s) ∧ ∃ r d, U t r d ∉ K t s

/-- Project to one output row and one input direction, retaining the same support. -/
def pairBad (r : R) (d : D) (t : T) : Prop :=
  ∃ s, Z t r ∈ K t s ∧ U t r d ∉ K t s

/-- An upper bound on the number of bad transcripts for every projected pair
controls every width and every number of independent input coordinates.
The two factors come from random row and input projections. -/
theorem two_projections (scale budget : ℕ)
    (hp : ∀ r d, scale * count (pairBad K Z U r d) ≤ budget) :
    scale * (Fintype.card F - 1) ^ 2 * count (bad K Z U) ≤
      Fintype.card F ^ 2 * budget := by
  let row (r : R) (t : T) := ∃ s, Z t r ∈ K t s ∧ ∃ d, U t r d ∉ K t s
  have hr : ∀ r, scale * (Fintype.card F - 1) * count (row r) ≤
      Fintype.card F * budget := by
    intro r
    apply transfer (row r) (pairBad K Z U r) scale budget _ (hp r)
    rintro t ⟨s, hz, d, hd⟩
    obtain ⟨L, hn, hl⟩ := separator (K t s) (U t r) hd
    exact ⟨L, hn, fun d' h => ⟨s, hz, hl d' h⟩⟩
  rw [sq, sq, ← mul_assoc scale, mul_assoc (Fintype.card F)]
  apply transfer (bad K Z U) row _ _ _ hr
  rintro t ⟨s, hz, r, d, hd⟩
  obtain ⟨L, hn, hl⟩ := separator (K t s) ((U t).flip d) (v := r) hd
  exact ⟨L, hn, fun r' h => ⟨s, hz r', d, hl r' h⟩⟩


/-- Affine change of variables. The vector x = y + a • d remains uniform for
each scalar a, including when d is zero. -/
theorem translate (P : T × D → Prop) (d : D) :
    ∑ y : D, count (fun t : T × F => P (t.1, y + t.2 • d)) =
      Fintype.card F * count P := by
  let shift : D × (T × F) ≃ F × (T × D) :=
    { toFun := fun p => (p.2.2, p.2.1, p.1 + p.2.2 • d)
      invFun := fun p => (p.2.2 - p.1 • d, p.2.1, p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  let f (p : F × (T × D)) : ℕ := if P p.2 then 1 else 0
  have he := Fintype.sum_equiv shift (fun x => f (shift x)) f (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [count_sum]
  simpa [f, shift] using he

/-- A projected fold combines input y with one independently chosen scalar
times direction d. Both coefficients are fixed before the sample tuple. -/
def onLine (r : R) (d y : D) (t : T × F) : Prop :=
  ∃ s, Z t.1 r + U t.1 r y + t.2 • U t.1 r d ∈ K t.1 s ∧ U t.1 r d ∉ K t.1 s

/-- Full event on the same support for all rows and an arbitrary input vector. -/
def onSpace (t : T × D) : Prop :=
  bad (fun a : T × D => K a.1) (fun a => Z a.1 + (U a.1).flip a.2)
    (fun a => U a.1) t

/-- If each sampled line has failure probability at most budget / scale, then
the sampled space has probability at most (q/(q-1))² times that ratio.
Both events average over T, including the sample and reply transcript. -/
theorem sampled_space (scale budget : ℕ)
    (hp : ∀ r d y, scale * count (onLine K Z U r d y) ≤
      budget * (Fintype.card T * Fintype.card F)) :
    scale * (Fintype.card F - 1) ^ 2 * count (onSpace K Z U) ≤
      Fintype.card F ^ 2 * (budget * (Fintype.card T * Fintype.card D)) := by
  let K' (t : T × D) := K t.1
  let Z' (t : T × D) := Z t.1 + (U t.1).flip t.2
  let U' (t : T × D) := U t.1
  apply two_projections K' Z' U' scale _
  intro r d
  have he : (∑ y : D, count (onLine K Z U r d y)) =
      Fintype.card F * count (pairBad K' Z' U' r d) := by
    rw [← translate (F := F) _ d]
    simp [count_sum, onLine, pairBad, K', Z', U', map_add, map_smul, add_assoc]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := F))
  calc
    _ = scale * ∑ y : D, count (onLine K Z U r d y) := by rw [he]; ring
    _ ≤ ∑ _y : D, budget * (Fintype.card T * Fintype.card F) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun y _ => hp r d y)
    _ = _ := by simp [mul_comm, mul_left_comm]

#print axioms escape
#print axioms transfer
#print axioms two_projections
#print axioms sampled_space
end ProximityGap.DeepBatch
