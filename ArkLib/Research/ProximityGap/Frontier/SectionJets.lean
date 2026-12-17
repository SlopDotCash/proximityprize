/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SectionPyramid
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Fintype.Prod

/-! # Three local parameters give a cubic Hilbert lower bound

At each target a formal section of a common triple of equations
supplies coefficient maps. Only the coordinate shift identities and
constant terms matter, so this argument works in positive characteristic.
The separators need only separate values, irrespective of jet order.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.SectionHilbert
open Finset Module

variable {K A T : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Coefficient extraction after pullback to a three-variable formal
chart on which x,y,z become the three coordinate functions. -/
structure LocalChart (K : Type*) [Field K] {A : Type*} [CommRing A] [Algebra K A]
    (x y z : A) where
  read : ℕ → ℕ → ℕ → A →ₗ[K] K
  first : ∀ i j k F, read i j k (x*F) = if i = 0 then 0 else read (i-1) j k F
  second : ∀ i j k F, read i j k (y*F) = if j = 0 then 0 else read i (j-1) k F
  third : ∀ i j k F, read i j k (z*F) = if k = 0 then 0 else read i j (k-1) F

private theorem shift (L : ℕ → A →ₗ[K] K) (x : A)
    (hx : ∀ i F, L i (x*F) = if i = 0 then 0 else L (i-1) F) (a i : ℕ) (F : A) :
    L i (x^a*F) = if a ≤ i then L (i-a) F else 0 := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, hx]
    cases i with
    | zero => simp
    | succ i => simp [ih,Nat.succ_sub_succ_eq_sub]

private def size (m : Triple) := m.1+m.2.1+m.2.2

private def liftTerm (x y z : A) (m : Triple) (F : A) :=
  x^m.1 * (y^m.2.1 * (z^m.2.2 * F))

private theorem triangular {x y z : A} (J : LocalChart K x y z) (m n : Triple)
    (h : size m ≤ size n) (F : A) :
    J.read m.1 m.2.1 m.2.2 (liftTerm x y z n F) =
      if m = n then J.read 0 0 0 F else 0 := by
  obtain ⟨i,j,k⟩ := m
  obtain ⟨a,b,c⟩ := n
  change i+j+k ≤ a+b+c at h
  change J.read i j k (x^a * (y^b * (z^c * F))) = _
  rw [shift (fun u => J.read u j k) x (fun u => J.first u j k)]
  rw [shift (fun u => J.read (i-a) u k) y (fun u => J.second (i-a) u k)]
  rw [shift (fun u => J.read (i-a) (j-b) u) z (J.third (i-a) (j-b))]
  by_cases he : (⟨i,j,k⟩ : Triple) = ⟨a,b,c⟩
  · have h1 : i = a := congrArg (fun t : Triple => t.1) he
    have h2 : j = b := congrArg (fun t : Triple => t.2.1) he
    have h3 : k = c := congrArg (fun t : Triple => t.2.2) he
    subst a b c
    simp
  · rw [ite_eq_right he]
    split_ifs <;> try rfl
    exact False.elim (he (by
      have h1 : i = a := by omega
      have h2 : j = b := by omega
      have h3 : k = c := by omega
      subst a b c
      rfl))

private theorem triangularIndependent {I V : Type*} [Fintype I] [AddCommGroup V] [Module K V]
    (v : I → V) (w : I → ℕ) (L : I → V →ₗ[K] K)
    (diag : ∀ i, L i (v i) = 1) (off : ∀ i j, i ≠ j → w i ≤ w j → L i (v j) = 0) :
    LinearIndependent K v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have aux (d : ℕ) : ∀ i, w i = d → c i = 0 := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi
      have e := congrArg (L i) hc
      rw [map_sum, map_zero, sum_eq_single_of_mem i (mem_univ i)] at e
      · simpa [diag] using e
      · intro j _ hji
        by_cases h : w i ≤ w j
        · simp [off i j (Ne.symm hji) h]
        · rw [ih (w j) (by omega) j rfl, zero_smul,map_zero]
  exact fun i => aux (w i) i rfl

private theorem levelPower (V : ℕ → Submodule K A) (d : ℕ) (x : A)
    (hx : ∀ r F, F ∈ V r → x*F ∈ V (d+r)) (a r : ℕ) {F : A} (hf : F ∈ V r) :
    x^a*F ∈ V (d*a+r) := by
  induction a with
  | zero => simpa using hf
  | succ a ih =>
    rw [pow_succ', mul_assoc, Nat.mul_succ, show d*a+d+r = d+(d*a+r) by omega]
    exact hx _ _ ih

/-- A common cost-d triple and fixed separators give all three-dimensional
jets through order r, with no factorial divisions in the field. -/
theorem jetLower [Fintype T] [DecidableEq T] (V : ℕ → Submodule K A)
    (finite : ∀ i, FiniteDimensional K (V i)) (mono : Monotone V)
    (x y z : A) (d L : ℕ)
    (hx : ∀ r F, F ∈ V r → x*F ∈ V (d+r))
    (hy : ∀ r F, F ∈ V r → y*F ∈ V (d+r))
    (hz : ∀ r F, F ∈ V r → z*F ∈ V (d+r))
    (J : T → LocalChart K x y z) (sep : T → A) (hs : ∀ i, sep i ∈ V L)
    (delta : ∀ i j, (J i).read 0 0 0 (sep j) = if i = j then 1 else 0) (r : ℕ) :
    Fintype.card T * r^3 ≤ 6 * finrank K (V (d*r+L)) := by
  classical
  let P := pyramid r (r+1) 1
  let I := T × ↥P
  let W := V (d*r+L)
  have hW : FiniteDimensional K W := finite _
  have mem (i : I) : liftTerm x y z i.2.val (sep i.1) ∈ W := by
    obtain ⟨t,⟨⟨a,b,c⟩,hm⟩⟩ := i
    have h := (mem_pyramid r (r+1) 1 a b c).mp hm
    have hl := levelPower V d x hx a _ (levelPower V d y hy b _ (levelPower V d z hz c _ (hs t)))
    have ht : a+b+c ≤ r := by omega
    exact mono (show d*a+(d*b+(d*c+L)) ≤ d*r+L by
      linarith only [Nat.mul_le_mul_left d ht]) hl
  let v : I → W := fun i => ⟨liftTerm x y z i.2.val (sep i.1),mem i⟩
  let read : I → W →ₗ[K] K := fun i =>
    ((J i.1).read i.2.val.1 i.2.val.2.1 i.2.val.2.2).comp W.subtype
  have ind : LinearIndependent K v := by
    apply triangularIndependent v (fun i => size i.2.val) read
    · intro i
      change (J i.1).read i.2.val.1 i.2.val.2.1 i.2.val.2.2 (liftTerm x y z i.2.val (sep i.1)) = 1
      rw [triangular _ _ _ le_rfl,ite_eq_left rfl,delta,ite_eq_left rfl]
    · intro i j hij h
      change (J i.1).read i.2.val.1 i.2.val.2.1 i.2.val.2.2 (liftTerm x y z j.2.val (sep j.1)) = 0
      rw [triangular _ _ _ h,delta]
      split_ifs with h1 h2
      · exact False.elim (hij (Prod.ext h2 (Subtype.ext h1)))
      all_goals rfl
  have bound := ind.fintype_card_le_finrank
  change Fintype.card (T × ↥P) ≤ finrank K W at bound
  rw [Fintype.card_prod, Fintype.card_coe] at bound
  have poly : r^3 ≤ 6*P.card := by
    have cnt := pyramid_count r (r+1) 1 (by decide) (by omega)
    unfold P
    linarith only [cnt,Nat.zero_le (6*r^2+11*r+6)]
  change _ ≤ 6 * finrank K W
  linarith only [bound,Nat.mul_le_mul_left (Fintype.card T) poly]

#print axioms jetLower
end ProximityGap.SectionHilbert
