/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdTaylorParentBand

/-! # Independent third-contact kernels on jointly capped supports

Unlike a common-parent bound, independent kernel polynomials can use different
parents. Integral coefficient selectors certify independence in every field.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointKernelRank
open MvPolynomial Finset Module ThirdTaylorParent
noncomputable section

/-- Taylor substitution commutes with change of coefficient ring. -/
theorem map_taylor {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (P : MvPolynomial (Fin 4) R) : map f (taylor P) = taylor (map f P) := by
  have h : (map f).comp (taylor (K := R)).toRingHom =
      (taylor (K := K)).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [taylor]
    · intro i
      fin_cases i <;> simp [taylor]
  exact RingHom.congr_fun h P

/-- Kernel polynomials with coefficient selectors save their full number of ranks.
The selectors may be arbitrary linear combinations of source coefficients. -/
theorem rank_of_kernels {F : Type*} [Field F] {r : ℕ}
    (S : Finset Exp) (c : ℕ) (P : Fin r → MvPolynomial (Fin 4) F)
    (select : Fin r → MvPolynomial (Fin 4) F →ₗ[F] F)
    (hS : ∀ i, (P i).support ⊆ S)
    (horder : ∀ i, taylor (P i) ∈ restrictWeightedOrder outputWeight c)
    (hselect : ∀ i j, select i (P j) = if i = j then 1 else 0) :
    finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
      (taylor (K := F)).toLinearMap).domRestrict (restrictSupport F (S : Set Exp)))) + r ≤
      S.card := by
  classical
  let V := restrictSupport F (S : Set Exp)
  let _ : Module.Finite F V := Module.Finite.of_basis (basisRestrictSupport F _)
  let T := ((weightedTruncation outputWeight c).comp
    (taylor (K := F)).toLinearMap).domRestrict V
  let family (i : Fin r) : LinearMap.ker T :=
    ⟨⟨P i, hS i⟩, (weightedTruncation_eq_zero_iff _ _ _).mpr (horder i)⟩
  have hP : LinearIndependent F P := by
    apply linearIndependent_iff'.mpr
    intro s a ha i hi
    have hh := congrArg (select i) ha
    simpa [map_sum, map_smul, hselect, hi] using hh
  have hind : LinearIndependent F family :=
    LinearIndependent.of_comp (V.subtype.comp (LinearMap.ker T).subtype) hP
  have hdim := hind.fintype_card_le_finrank
  have hrank := T.finrank_range_add_finrank_ker
  have hcard : finrank F V = S.card := by
    rw [Module.finrank_eq_card_basis (basisRestrictSupport F _),
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  simp only [Fintype.card_fin] at hdim
  change finrank F (LinearMap.range T) + r ≤ S.card
  omega

/-- A compact integral monomial, with no quotient representation in its data. -/
abbrev Key := ℕ × ℕ × ℕ × ℕ
abbrev Data := List (Key × ℤ)

def encode (e : Key) : Exp := exponent e.1 e.2.1 e.2.2.1 e.2.2.2

theorem encode_injective : Function.Injective encode := by
  intro a b h
  have h0 := congrArg (fun e : Exp => e 0) h
  have h1 := congrArg (fun e : Exp => e 1) h
  have h2 := congrArg (fun e : Exp => e 2) h
  have h3 := congrArg (fun e : Exp => e 3) h
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

/-- Interpret a sparse integer table in any coefficient ring. -/
def decode {F : Type*} [CommRing F] (l : Data) : MvPolynomial (Fin 4) F :=
  (l.map fun p => monomial (encode p.1) (p.2 : F)).sum

/-- Exact integer coefficient reader; repeated keys are allowed. -/
def read (l : Data) (e : Key) : ℤ :=
  (l.map fun p => if p.1 = e then p.2 else 0).sum

theorem decode_coeff {F : Type*} [CommRing F] (l : Data) (e : Key) :
    (decode (F := F) l).coeff (encode e) = (read l e : F) := by
  induction l with
  | nil => simp [decode, read]
  | cons a l ih =>
    simp only [decode, List.map_cons, List.sum_cons,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at *
    rw [ih]
    simp only [coeff_monomial, encode_injective.eq_iff, read, List.map_cons,
      List.sum_cons, Int.cast_add]
    split_ifs <;> simp_all

/-- Reading the identity at selected coefficients certifies independent kernels
in every characteristic. Only the integer tables are evaluated computationally. -/
theorem rank_of_integral_tables {F : Type*} [Field F] {r : ℕ}
    (S : Finset Exp) (c : ℕ) (data : Fin r → Data) (pivot : Fin r → Key)
    (hS : ∀ i, (decode (F := F) (data i)).support ⊆ S)
    (horder : ∀ i, taylor (decode (F := F) (data i)) ∈
      restrictWeightedOrder outputWeight c)
    (hread : ∀ i j, read (data j) (pivot i) = if i = j then 1 else 0) :
    finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
      (taylor (K := F)).toLinearMap).domRestrict (restrictSupport F (S : Set Exp)))) + r ≤
      S.card := by
  apply rank_of_kernels S c (fun i => decode (data i))
    (fun i => lcoeff F (encode (pivot i))) hS horder
  intro i j
  change (decode (F := F) (data j)).coeff (encode (pivot i)) = _
  rw [decode_coeff, hread]
  split_ifs <;> simp

/-- A support enclosure checked on the table remains valid after reduction
in arbitrary characteristic. Zero entries and duplicate terms are harmless. -/
theorem decode_support {F : Type*} [CommRing F] (l : Data) (S : Finset Exp)
    (h : ∀ p ∈ l, encode p.1 ∈ S) : (decode (F := F) l).support ⊆ S := by
  induction l with
  | nil => simp [decode]
  | cons a l ih =>
    intro e he
    simp only [decode, List.map_cons, List.sum_cons] at he
    rcases mem_union.mp (support_add he) with he | he
    · have heq := mem_singleton.mp (support_monomial_subset he)
      exact heq ▸ h a (by simp)
    · exact ih (fun p hp => h p (by simp [hp])) he

#print axioms map_taylor
#print axioms rank_of_kernels
#print axioms decode_coeff
#print axioms rank_of_integral_tables
#print axioms decode_support
end
end ProximityGap.ThirdJointKernelRank
