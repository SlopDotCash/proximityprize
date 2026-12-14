/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.ToMathlib.LinearAlgebra.Submodule.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Pi

/-! # Short intersections for a syndrome list

A label gives a subspace of syndromes and a linear lift to error vectors on
that subspace. For an MDS parity check, two labels which give different lifts
on a common syndrome have spans summing to the ambient space. This saves the
full redundancy in the bound for the length of an intersection certificate.
-/

namespace ProximityGap.SyndromeDepth

open Module

variable {K V A I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A] {L m e : ℕ}

/-- A list of labels instructs us to intersect the current space with each span. -/
def cut (U : I → Submodule K V) (R : Submodule K V) (s : List I) : Submodule K V :=
  s.foldl (fun Y i => Y ⊓ U i) R

/-- Each extra label strictly decreases the remaining dimension. -/
theorem compress [FiniteDimensional K V] (U : I → Submodule K V) (t : Fin L → I)
    (R : Submodule K V) (hR : (⨅ i, U (t i)) ≤ R) :
    ∃ s : List I, cut U R s = (⨅ i, U (t i)) ∧
      s.length + finrank K ↥(⨅ i, U (t i)) ≤ finrank K R := by
  generalize hn : finrank K R = n
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    by_cases h : ∀ i, R ≤ U (t i)
    · exact ⟨[], le_antisymm (le_iInf h) hR, by
        simpa using (Submodule.finrank_mono hR).trans_eq hn⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hlt : R ⊓ U (t i) < R :=
      lt_of_le_not_ge inf_le_left (fun hle => hi (hle.trans inf_le_right))
    have hd := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨s, hs, hlen⟩ := ih _ (hd.trans_eq hn) _ (le_inf hR (iInf_le _ i)) rfl
    exact ⟨t i :: s, hs, by rw [List.length_cons]; omega⟩

/-- A list of distinct error lifts of one tuple of syndromes. -/
def Realized (U : I → Submodule K V) (E : I → V →ₗ[K] A) (L m : ℕ) : Prop :=
  ∃ (z : Fin m → V) (t : Fin L → I), (∀ i j, z j ∈ U (t i)) ∧
    ∀ i j, i ≠ j → ∃ b, E (t i) (z b) ≠ E (t j) (z b)

/-- At least L inequivalent lifts on a space defined by a short list of cuts.
The bound credits the entire dimension of the final space. -/
def Witness (U : I → Submodule K V) (E : I → V →ₗ[K] A) (L e : ℕ) : Prop :=
  ∃ (s : List I) (X : Submodule K V), cut U ⊤ s = X ∧ X ≠ ⊥ ∧
    s.length + finrank K X + finrank K V ≤ 2 * e + 2 ∧
    ∃ t : Fin L → I, (∀ i, X ≤ U (t i)) ∧
      ∀ i j, i ≠ j → ∃ x ∈ X, E (t i) x ≠ E (t j) x

/-- Start with two different lifts. Their span intersection has dimension at
most twice the support cap minus the dimension of the syndrome space. -/
theorem Realized.witness [FiniteDimensional K V] {U : I → Submodule K V}
    {E : I → V →ₗ[K] A} (h : Realized U E L m) (hL : 2 ≤ L)
    (hd : ∀ i, finrank K (U i) ≤ e)
    (hsum : ∀ i j x, x ∈ U i → x ∈ U j → E i x ≠ E j x → U i ⊔ U j = ⊤) :
    Witness U E L e := by
  obtain ⟨z, t, hz, hne⟩ := h
  let X := ⨅ i, U (t i)
  have hX (i) : X ≤ U (t i) := iInf_le _ i
  have hzX (j) : z j ∈ X := (Submodule.mem_iInf _).mpr fun i => hz i j
  let a : Fin L := ⟨0, by omega⟩
  let b : Fin L := ⟨1, by omega⟩
  obtain ⟨j, hj⟩ := hne a b (by simp [a, b])
  have hX0 : X ≠ ⊥ := by
    intro hbot
    have hj0 : z j = 0 := (Submodule.mem_bot K).mp (hbot ▸ hzX j)
    exact hj (by simp [hj0])
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (U (t a)) (U (t b))
  rw [hsum _ _ _ (hz a j) (hz b j) hj, finrank_top] at hdim
  obtain ⟨s, hcut, hlen⟩ := compress U t _ (le_inf (hX a) (hX b))
  refine ⟨t a :: t b :: s, X, ?_, hX0, ?_, t, hX, ?_⟩
  · simpa only [cut, List.foldl_cons, top_inf_eq] using hcut
  · have ha := hd (t a)
    have hb := hd (t b)
    change s.length + finrank K X ≤ _ at hlen
    rw [List.length_cons, List.length_cons]
    omega
  · intro i i' hii
    obtain ⟨b', hb'⟩ := hne i i' hii
    exact ⟨z b', hzX b', hb'⟩

/-- Simultaneously separate all the labels by a single scalar syndrome. -/
theorem Witness.realized [Finite K] {U : I → Submodule K V}
    {E : I → V →ₗ[K] A} (h : Witness U E L e)
    (hm : 0 < m) (hq : L.choose 2 ≤ Nat.card K) : Realized U E L m := by
  classical
  obtain ⟨_, X, _, _, _, t, hX, hne⟩ := h
  let pairs := (Finset.univ : Finset (Fin L × Fin L)).filter fun p => p.1 < p.2
  let bad (p : Fin L × Fin L) := LinearMap.ker ((E (t p.1) - E (t p.2)).comp X.subtype)
  have hbad (p) (hp : p ∈ pairs) : bad p ≠ ⊤ := by
    obtain ⟨x, hx, hxx⟩ := hne p.1 p.2 (Finset.mem_filter.mp hp).2.ne
    intro htop
    have hmem : (⟨x, hx⟩ : X) ∈ bad p := htop ▸ Submodule.mem_top
    exact hxx (sub_eq_zero.mp (LinearMap.mem_ker.mp hmem))
  have hcard : pairs.card ≤ Nat.card K := by
    simpa [pairs, Fintype.card_product_filter_lt] using hq
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_card_le pairs bad hbad hcard
  have hsep (i j : Fin L) (hij : i < j) : E (t i) x ≠ E (t j) x := by
    intro heq
    exact hx (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      (LinearMap.mem_ker.mpr (sub_eq_zero.mpr heq))
  refine ⟨fun _ => x, t, fun i _ => hX i x.property, fun i j hij => ⟨⟨0, hm⟩, ?_⟩⟩
  exact (lt_or_gt_of_ne hij).elim (hsep i j) fun hji => (hsep j i hji).symm

/-- If each lift is uniquely determined on its allowed support, it suffices to
avoid the coordinate kernels that are proper on the witness space. The chosen
syndrome then realizes every coordinate active anywhere on that space. -/
theorem Witness.realized_of_support [Finite K] {Ω : Type*} {U : I → Submodule K V}
    {E : I → V →ₗ[K] (Ω → K)} (h : Witness U E L e)
    (hm : 0 < m) (hq : L * e ≤ Nat.card K) (S : I → Finset Ω)
    (hcard : ∀ i, (S i).card ≤ e)
    (hsupp : ∀ i x, x ∈ U i → ∀ a, E i x a ≠ 0 → a ∈ S i)
    (huniq : ∀ i j x, x ∈ U i → x ∈ U j →
      (∀ a, E i x a ≠ 0 → a ∈ S j) → E i x = E j x) :
    Realized U E L m := by
  classical
  obtain ⟨_, X, _, _, _, t, hX, hne⟩ := h
  let indices : Finset (Σ _ : Fin L, Ω) := Finset.univ.sigma fun i => S (t i)
  let coord (p : Σ _ : Fin L, Ω) : X →ₗ[K] K :=
    (LinearMap.proj p.2).comp ((E (t p.1)).comp X.subtype)
  let bad (p) := LinearMap.ker (coord p)
  let active := indices.filter fun p => bad p ≠ ⊤
  have hsize : active.card ≤ Nat.card K := by
    calc
      active.card ≤ indices.card := Finset.card_filter_le _ _
      _ = ∑ i : Fin L, (S (t i)).card := Finset.card_sigma _ _
      _ ≤ ∑ _i : Fin L, e := Finset.sum_le_sum fun i _ => hcard (t i)
      _ = L * e := by simp
      _ ≤ Nat.card K := hq
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_card_le active bad
    (fun _ hp => (Finset.mem_filter.mp hp).2) hsize
  refine ⟨fun _ => x, t, fun i _ => hX i x.property, fun i j hij => ⟨⟨0, hm⟩, ?_⟩⟩
  intro heq
  obtain ⟨y, hy, hdiff⟩ := hne i j hij
  apply hdiff
  apply huniq _ _ _ (hX i hy) (hX j hy)
  intro a ha
  have hproper : bad ⟨i, a⟩ ≠ ⊤ := by
    intro htop
    have hmem : (⟨y, hy⟩ : X) ∈ bad ⟨i, a⟩ := htop ▸ Submodule.mem_top
    exact ha (LinearMap.mem_ker.mp hmem)
  have hactive : (⟨i, a⟩ : Σ _ : Fin L, Ω) ∈ active :=
    Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, hsupp _ _ (hX i hy) a ha⟩, hproper⟩
  apply hsupp _ _ (hX j x.property) a
  change E (t i) x = E (t j) x at heq
  rw [← heq]
  exact fun hzero => hx ⟨i, a⟩ hactive (LinearMap.mem_ker.mpr hzero)

#print axioms compress
#print axioms Realized.witness
#print axioms Witness.realized
#print axioms Witness.realized_of_support

end ProximityGap.SyndromeDepth
