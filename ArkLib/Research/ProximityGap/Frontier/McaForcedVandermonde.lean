/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.DeepListMcaTransfer
import ArkLib.ToMathlib.LinearAlgebra.Submodule.Union

/-! # Simultaneous projection of a family of supported lists

For each external abscissa, safety forces one pair of candidates to coincide
on the whole linear space of deformations. The pair may depend on the
abscissa. This gives a product divisibility test allowing a separate
polynomial annihilator of the forced collisions for each pair.
-/
set_option autoImplicit false
open Polynomial Finset Code
open scoped NNReal ENNReal

namespace ProximityGap.McaForcedVandermonde

variable {F I J M : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [LinearOrder J] [AddCommGroup M] [Module F M]

/-- One orientation for each distinct pair. -/
def edges (L : Finset J) : Finset (J × J) :=
  L.offDiag.filter (fun e => e.1 < e.2)

private theorem edge_mem {L : Finset J} {i j : J} (hi : i ∈ L) (hj : j ∈ L)
    (h : i < j) : (i,j) ∈ edges L :=
  mem_filter.mpr ⟨mem_offDiag.mpr ⟨hi,hj,h.ne⟩,h⟩

private def coincident (f : J → M →ₗ[F] F[X]) (z : F) (e : J × J) : Submodule F M where
  carrier := {u | (f e.1 u).eval z = (f e.2 u).eval z}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change (f e.1 u).eval z = (f e.2 u).eval z at hu
    change (f e.1 v).eval z = (f e.2 v).eval z at hv
    simp only [Set.mem_setOf_eq, map_add, eval_add, hu, hv]
  smul_mem' := by
    intro a u hu
    change (f e.1 u).eval z = (f e.2 u).eval z at hu
    simp only [Set.mem_setOf_eq, map_smul, eval_smul, hu]

open Classical in
/-- Safety implies a single pair vanishes at z for *all* supported lists
in the supplied family, including all their linear combinations. -/
theorem forced_pair (D : I ↪ F) (L : Finset J) (f : J → M →ₗ[F] F[X])
    (y : M → I → F) (δ : ℝ≥0) {k B : ℕ} (hk : 0 < k) (hB : B < L.card)
    (hroom : (edges L).card ≤ Nat.card F)
    (hd : ∀ u, ∀ i ∈ L, (f i u).natDegree ≤ k)
    (ha : ∀ u, ∀ i ∈ L, ∃ S : Finset I,
      (1-δ)*Fintype.card I ≤ (S.card : ℝ≥0) ∧ k < S.card ∧
      ∀ x ∈ S, y u x = (f i u).eval (D x))
    (hsafe : ∀ v w : I → F,
      (univ.filter (mcaEvent (F:=F) (ReedSolomon.code D k : Set (I → F)) δ v w)).card ≤ B)
    (z : F) (hz : ∀ x, D x ≠ z) :
    ∃ e ∈ edges L, ∀ u : M, (f e.1 u).eval z = (f e.2 u).eval z := by
  classical
  by_contra hp
  have hproper : ∀ e ∈ edges L, coincident f z e ≠ ⊤ := by
    intro e he heq
    exact hp ⟨e,he,fun u => (show u ∈ coincident f z e from heq ▸ Submodule.mem_top)⟩
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_card_le
    (edges L) (coincident f z) hproper hroom
  have hin : Set.InjOn (fun i => -((f i u).eval z)) (↑L : Set J) := by
    intro i hi j hj h
    have he : (f i u).eval z = (f j u).eval z := neg_injective h
    rcases lt_trichotomy i j with hlt | hEq | hgt
    · exact (hu (i,j) (edge_mem hi hj hlt) he).elim
    · exact hEq
    · exact (hu (j,i) (edge_mem hj hi hgt) he.symm).elim
  apply hB.not_ge
  refine le_trans ?_ (hsafe (fun x => y u x * (D x-z)⁻¹) (fun x => (D x-z)⁻¹))
  apply card_le_card_of_injOn (fun i => -((f i u).eval z)) _ hin
  intro i hi
  obtain ⟨S,hS,hkS,hagr⟩ := ha u i hi
  exact mem_filter.mpr ⟨mem_univ _,DeepListMcaTransfer.quotient_event D hk z hz
    (y u) (f i u) (hd u i hi) S δ hS hkS hagr⟩

omit [Fintype F] in
private theorem locator_dvd (E : Finset F) (g : F[X])
    (h : ∀ z ∈ E, g.eval z = 0) : (∏ z ∈ E, (X-C z)) ∣ g := by
  induction E using Finset.induction_on generalizing g with
  | empty => simp
  | @insert z E hz ih =>
    rw [prod_insert hz]
    obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr (show IsRoot g z from h z (mem_insert_self ..)))
    rw [hq]
    apply mul_dvd_mul_left
    apply ih
    intro w hw
    have hn : w ≠ z := by rintro rfl; exact hz hw
    have hh := h w (mem_insert_of_mem hw)
    rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hn)

open Classical in
/-- The outside locator divides the product of pair annihilators.
Each annihilator may come from a different deformation, a pairwise gcd,
or the gcd with the finite-field vanishing polynomial. -/
theorem outside_dvd (D : I ↪ F) (L : Finset J) (f : J → M →ₗ[F] F[X])
    (y : M → I → F) (δ : ℝ≥0) {k B : ℕ} (hk : 0 < k) (hB : B < L.card)
    (hroom : (edges L).card ≤ Nat.card F)
    (hd : ∀ u, ∀ i ∈ L, (f i u).natDegree ≤ k)
    (ha : ∀ u, ∀ i ∈ L, ∃ S : Finset I,
      (1-δ)*Fintype.card I ≤ (S.card : ℝ≥0) ∧ k < S.card ∧
      ∀ x ∈ S, y u x = (f i u).eval (D x))
    (hsafe : ∀ v w : I → F,
      (univ.filter (mcaEvent (F:=F) (ReedSolomon.code D k : Set (I → F)) δ v w)).card ≤ B)
    (G : J × J → F[X])
    (hG : ∀ e ∈ edges L, ∀ z : F, (∀ x, D x ≠ z) →
      (∀ u : M, (f e.1 u).eval z = (f e.2 u).eval z) → (G e).eval z = 0) :
    (∏ z ∈ (univ \ univ.map D), (X-C z)) ∣ ∏ e ∈ edges L, G e := by
  classical
  apply locator_dvd
  intro z hz
  have hout : ∀ x, D x ≠ z :=
    fun x hx => (mem_sdiff.mp hz).2 (mem_map.mpr ⟨x,mem_univ _,hx⟩)
  obtain ⟨e,he,hco⟩ := forced_pair D L f y δ hk hB hroom hd ha hsafe z hout
  rw [eval_prod]
  exact Finset.prod_eq_zero he (hG e he z hout hco)

/-- Even ordered unequal pairs fit the 128-bit field budget. -/
theorem edge_room (L : Finset J) (q : ℕ) (hq : q < 2^256)
    (hL : L.card = q / 2^128 + 1) : (edges L).card ≤ q := by
  have hb : q / 2^128 + 1 ≤ 2^128 := by omega
  have h := card_le_card (filter_subset (fun e : J × J => e.1 < e.2) L.offDiag)
  rw [offDiag_card,hL] at h
  refine h.trans ?_
  rw [show (q / 2^128 + 1) * (q / 2^128 + 1) - (q / 2^128 + 1) =
    q / 2^128 * (q / 2^128 + 1) by rw [Nat.add_mul,one_mul,Nat.add_sub_cancel]]
  exact (Nat.mul_le_mul_left _ hb).trans (Nat.div_mul_le_self _ _)

#print axioms forced_pair
#print axioms outside_dvd
#print axioms edge_room
end ProximityGap.McaForcedVandermonde
