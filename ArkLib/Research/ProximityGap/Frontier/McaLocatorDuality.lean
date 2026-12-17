/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaUniquePair
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod

/-! # A certificate for failure of a degree split

Separate the vector (0,1) from the joint range of the locator map and
the leading-coefficient functional. A split can be specialized to keep
all the genuine challenges. The numerical consequence is a packing of
disjoint certificates at a maximum of total excess.
-/

set_option autoImplicit false
namespace ProximityGap.McaLocatorDuality
open Finset McaUniquePair

variable {F A B : Type} [Field F] [AddCommGroup A] [Module F A]
  [AddCommGroup B] [Module F B]

/-- An exact alternative. Either the degree test factors through the
locator map or there is a relation pairing to one. -/
theorem alternative (L : A →ₗ[F] B) (T : A →ₗ[F] F) :
    (∃ a, L a = 0 ∧ T a = 1) ↔ ¬ ∃ h : B →ₗ[F] F, ∀ a, h (L a) = T a := by
  constructor
  · rintro ⟨a,ha,ta⟩ ⟨h,hh⟩
    have eq := hh a
    rw [ha, map_zero, ta] at eq
    exact zero_ne_one eq
  intro no
  by_contra fail
  let S := LinearMap.range (L.prod T)
  have outside : ((0,1) : B × F) ∉ S := by
    rintro ⟨a,ha⟩
    exact fail ⟨a,congrArg Prod.fst ha,congrArg Prod.snd ha⟩
  obtain ⟨g,hg,unit⟩ :=
    LinearMap.exists_extend_of_notMem (0 : S →ₗ[F] F) outside 1
  refine no ⟨-(g.comp (LinearMap.inl F B F)), fun a => ?_⟩
  have hz : g (L a,T a) = 0 :=
    LinearMap.ext_iff.mp hg ⟨(L a,T a), ⟨a,rfl⟩⟩
  have eq : (L a,T a) = (L a,0) + T a • ((0,1) : B × F) := by
    ext <;> simp
  rw [eq, map_add, map_smul, unit, smul_eq_mul, mul_one] at hz
  change -g (L a,0) = T a
  linear_combination -hz

/-- The dimension calculation for three consecutive check spaces.
The tuples consist respectively of coefficients, relations, check
ranks and compatible-word dimensions. -/
theorem pairingDimension (a b c r s t i j k x y z n : ℕ)
    (affine : a + c = 2 * b)
    (left : r + i = a) (mid : s + j = b) (right : t + k = c)
    (annLeft : x + i = n) (annMid : y + j = n) (annRight : z + k = n) :
    t + r - 2 * s = x + z - 2 * y ∧ x + z - 2 * y = 2 * j - i - k := by
  omega

variable {I X : Type} [Fintype I] [Fintype F]

/-- One linear combination of the two shorter compatible pairs
preserves all original obstructions simultaneously. -/
theorem specialize (C : Submodule F (X → F)) (u v w z : X → F)
    (S : I → Finset X)
    (bad : ∀ i, ¬ (Joint C u v (S i) ∧ Joint C w z (S i)))
    (room : Fintype.card I < Fintype.card F) :
    ∃ a : F, ∀ i, ¬ Joint C (w + a • u) (z + a • v) (S i) := by
  classical
  by_contra! no
  choose f lost using no
  have inj : Function.Injective f := by
    intro a b eq
    have l := lost b
    rw [← eq] at l
    by_cases h : Joint C u v (S (f a))
    · obtain ⟨p,hp,q,hq,fit⟩ := h
      obtain ⟨r,hr,s,hs,fit'⟩ := lost a
      exfalso
      apply bad (f a)
      refine ⟨⟨p,hp,q,hq,fit⟩, _, C.sub_mem hr (C.smul_mem a hp),
        _, C.sub_mem hs (C.smul_mem a hq), ?_⟩
      intro x hx
      obtain ⟨a₁,a₂⟩ := fit' x hx
      simp only [Pi.add_apply, Pi.smul_apply, (fit x hx).1, (fit x hx).2] at a₁ a₂
      exact ⟨eq_sub_of_add_eq a₁, eq_sub_of_add_eq a₂⟩
    exact onlyOne C u v w z _ h (Subset.refl _) (Subset.refl _) (lost a) l
  exact (not_le_of_gt room) (Fintype.card_le_of_injective _ inj)

/-- The guaranteed number of disjoint certificates even charging
one full half-length of excess for every label removed. -/
theorem bls (W : ℕ)
    (mass : 154095187621958656428822154526901524486 * 16779667 ≤ W) :
    8 * 1073741824 * (1566513223886326870 * (1073741824 + 5) * 536870912) ≤ 3 * W := by
  omega


/-- If deleting j times the size bound still leaves a certificate, one
can choose j+1 of them with pairwise disjoint nonempty supports. -/
theorem pack {J : Type} (good : Finset J → Prop) (b q : ℕ)
    (rich : ∀ D : Finset J, D.card ≤ q * b →
      ∃ S : Finset J, S.Nonempty ∧ S.card ≤ b ∧ good S ∧ Disjoint S D) :
    ∃ P : Finset (Finset J), P.card = q + 1 ∧
      (∀ S ∈ P, S.Nonempty ∧ S.card ≤ b ∧ good S) ∧
      ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint S T := by
  classical
  induction q with
  | zero =>
    obtain ⟨S,ne,cap,g,_⟩ := rich ∅ (by simp)
    refine ⟨{S},card_singleton _,?_,?_⟩
    · simpa using And.intro ne (And.intro cap g)
    simp
  | succ q ih =>
    obtain ⟨P,hp,all,pair⟩ := ih (fun D hd =>
      rich D (hd.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))))
    let D := P.biUnion id
    have small : D.card ≤ (q + 1) * b := by
      calc
        _ ≤ ∑ S ∈ P, S.card := card_biUnion_le (s := P) (t := id)
        _ ≤ ∑ _S ∈ P, b := sum_le_sum fun S hS => (all S hS).2.1
        _ = _ := by rw [sum_const, smul_eq_mul, hp]
    obtain ⟨U,hu,cap,g,dis⟩ := rich D small
    have away (T : Finset J) (hT : T ∈ P) : Disjoint U T :=
      dis.mono_right (fun x hx => mem_biUnion.mpr ⟨T,hT,hx⟩)
    have fresh : U ∉ P := by
      obtain ⟨x,hx⟩ := hu
      exact fun h => disjoint_left.mp (away U h) hx hx
    refine ⟨insert U P, by rw [card_insert_of_notMem fresh,hp],?_,?_⟩
    · intro T ht
      rcases mem_insert.mp ht with rfl | h
      · exact ⟨hu,cap,g⟩
      exact all _ h
    intro S hs T ht ne
    rcases mem_insert.mp hs with rfl | h
    · exact away _ (mem_of_mem_insert_of_ne ht ne.symm)
    rcases mem_insert.mp ht with rfl | h'
    · exact (away S h).symm
    exact pair _ h _ h' ne

end ProximityGap.McaLocatorDuality

#print axioms ProximityGap.McaLocatorDuality.alternative
#print axioms ProximityGap.McaLocatorDuality.pairingDimension
#print axioms ProximityGap.McaLocatorDuality.specialize
#print axioms ProximityGap.McaLocatorDuality.bls
#print axioms ProximityGap.McaLocatorDuality.pack
