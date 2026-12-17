/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TwoAnchorListWitness
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-!
# Moving common zeros to a third fibre

A root of either oriented path tree excludes every other node of that tree.
Consequently a pair of supports sharing any node, and with total size above two,
avoids both roots. This gives a spare fourth-root fibre for the reciprocal-pole
construction. The production census is external; the arithmetic below does not
assert its existence or a Reed–Solomon threshold.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.QuarterFibreReserve
open Finset Polynomial

/-- The root cannot occur in either support when the supports intersect and
root selection forces the corresponding support to be a singleton. -/
theorem roots_avoided {I : Type*} [DecidableEq I] (A B : Finset I) (r : I)
    (hA : r ∈ A → A = {r}) (hB : r ∈ B → B = {r})
    (shared : (A ∩ B).Nonempty) (size : 2 < A.card + B.card) :
    r ∉ A ∧ r ∉ B := by
  obtain ⟨x, hx⟩ := shared
  obtain ⟨ha, hb⟩ := mem_inter.mp hx
  have left : r ∉ A := by
    intro hr
    have ea := hA hr
    have ex : x = r := by simpa [ea] using ha
    have eb := hB (ex ▸ hb)
    simp [ea, eb] at size
  refine ⟨left, ?_⟩
  intro hr
  have eb := hB hr
  have ex : x = r := by simpa [eb] using hb
  exact left (ex ▸ ha)

/-- Counting single occupancies: the difference cost is total size minus
 twice the number of shared nodes. This avoids subtraction in the statement. -/
theorem difference_cost {I : Type*} [DecidableEq I] (A B : Finset I) :
    (A \ B).card + (B \ A).card + 2 * (A ∩ B).card = A.card + B.card := by
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hb
  omega

/-- Every pattern of cost strictly below its support size avoids the roots. -/
theorem cheap_pattern_avoids {I : Type*} [DecidableEq I] (A B : Finset I) (r : I)
    (hA : r ∈ A → A = {r}) (hB : r ∈ B → B = {r})
    (size : 2 < A.card + B.card)
    (cheap : (A \ B).card + (B \ A).card < A.card + B.card) :
    r ∉ A ∧ r ∉ B := by
  apply roots_avoided A B r hA hB ?_ size
  have hc := difference_cost A B
  apply card_pos.mp
  omega

variable {F I J : Type*} [Field F] [Fintype J] [DecidableEq J]

/-- All but one point of the third fibre are common zeros. -/
def vanisher (D : I × J ↪ F) (r : I) (j₀ : J) : F[X] :=
  ∏ j ∈ univ.erase j₀, (X - C (D (r, j)))

/-- The zero set is exactly the reserved fibre minus its distinguished point. -/
theorem vanisher_zero (D : I × J ↪ F) (r : I) (j₀ : J) (x : I × J) :
    (vanisher D r j₀).eval (D x) = 0 ↔ x.1 = r ∧ x.2 ≠ j₀ := by
  rcases x with ⟨i, j⟩
  simp [vanisher, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero,
    D.injective.eq_iff, and_comm]

/-- Its degree is one less than a fibre's cardinality. -/
theorem vanisher_degree (D : I × J ↪ F) (r : I) (j₀ : J) :
    (vanisher D r j₀).natDegree = Fintype.card J - 1 := by
  simp [vanisher]

/-- Moving the zeros leaves every position of either other fibre available. -/
theorem vanisher_nonzero (D : I × J ↪ F) (r : I) (j₀ : J) (a : I)
    (ha : a ≠ r) (j : J) : (vanisher D r j₀).eval (D (a, j)) ≠ 0 := by
  intro h
  exact ha ((vanisher_zero D r j₀ (a, j)).mp h).1

omit [DecidableEq J] in
/-- Independent full-fibre allocations, with the common zeros in a third fibre. -/
theorem full_allocations {A B : Type*} [Fintype A] [Fintype B] (gain : ℕ)
    (ha : Fintype.card A * gain ≤ Fintype.card J)
    (hb : Fintype.card B * gain ≤ Fintype.card J) :
    Nonempty (A × Fin gain ↪ J) ∧ Nonempty (B × Fin gain ↪ J) := by
  constructor <;> apply Function.Embedding.nonempty_of_card_le
  · simpa only [Fintype.card_prod, Fintype.card_fin] using ha
  · simpa only [Fintype.card_prod, Fintype.card_fin] using hb

/-- Exact marginal capacity for fixed positive palette sizes. This concerns
separate uniform allocations, not arbitrary mixed agreements or field collisions. -/
theorem sharp_capacity (K L h g : ℕ) (hk : 0 < K) :
    (K * g ≤ h ∧ L * g ≤ h) ↔ g ≤ h / max K L := by
  have hp : 0 < max K L := lt_of_lt_of_le hk (le_max_left _ _)
  rw [Nat.le_div_iff_mul_le hp]
  rcases le_total K L with h | h
  · rw [max_eq_right h, Nat.mul_comm g L]
    exact ⟨And.right, fun hl => ⟨(Nat.mul_le_mul_right g h).trans hl, hl⟩⟩
  · rw [max_eq_left h, Nat.mul_comm g K]
    exact ⟨And.left, fun hk => ⟨hk, (Nat.mul_le_mul_right g h).trans hk⟩⟩

/-- The degree of the lifted polynomial is still within the original dimension. -/
theorem lifted_degree (D : I × J ↪ F) (r : I) (j₀ : J)
    (Q : F[X]) (b : ℕ) (hq : Q.natDegree < b) :
    ((vanisher D r j₀) * Q.comp (X ^ Fintype.card J)).natDegree <
      b * Fintype.card J := by
  have hp : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
  apply natDegree_mul_le.trans_lt
  rw [vanisher_degree, natDegree_comp, natDegree_X_pow]
  have hh := Nat.mul_le_mul_right (Fintype.card J) (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at hh
  omega

/-- The actual scalar RS list bound supplied by two palettes and a spare fibre.
The finite family and its quotient identities remain explicit hypotheses; this
is the semantic lift, not an assertion of the external production census. -/
theorem third_fibre_list {F I J : Type} [Field F] [Fintype J]
    [Fintype I] [DecidableEq I] [Nonempty J]
    (D : I × J ↪ F) (values : I → F)
    (hpowers : ∀ x, D x ^ Fintype.card J = values x.1)
    (a b r : I) (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r)
    (A B : Finset F) (family : Finset (Finset I))
    (q : Finset I → F[X]) (y : I → F) (degree t gain : ℕ)
    (hq : ∀ S ∈ family, (q S).natDegree < degree)
    (shape : ∀ S ∈ family, S.card = t ∧ Disjoint S {a, b, r})
    (ordinary : ∀ S ∈ family, ∀ i ∉ ({a, b, r} : Finset I),
      ((q S).eval (values i) = y i ↔ i ∈ S))
    (serves : ∀ S ∈ family,
      (q S).eval (values a) ∈ A ∨ (q S).eval (values b) ∈ B)
    (capA : A.card * gain ≤ Fintype.card J)
    (capB : B.card * gain ≤ Fintype.card J) :
    (family.card : ℕ∞) ≤ Code.Lambda
      (ReedSolomon.code D (degree * Fintype.card J) : Set (I × J → F))
      (((Fintype.card (I × J) -
        (t * Fintype.card J + (Fintype.card J - 1) + gain) : ℕ) : ℝ) /
          Fintype.card (I × J)) := by
  classical
  let R : Finset I := {a, b, r}
  let K : I → Finset F := fun i => if i = a then A else if i = b then B else ∅
  have empty : ∀ i ∉ R, K i = ∅ := by
    intro i hi
    have ha : i ≠ a := fun he => hi (by simp [R, he])
    have hb : i ≠ b := fun he => hi (by simp [R, he])
    simp [K, ha, hb]
  have caps (i : I) : (K i).card * gain ≤ Fintype.card J := by
    by_cases ha : i = a
    · simpa [K, ha] using capA
    by_cases hb : i = b
    · simpa [K, ha, hb, Ne.symm hab] using capB
    simp [K, ha, hb]
  have total : (∑ i ∈ R, (K i).card * gain) + (Fintype.card J - 1) ≤
      R.card * Fintype.card J := by
    have he : (∑ i ∈ R, (K i).card * gain) = A.card * gain + B.card * gain := by
      simp [R, K, hab, har, hbr, Ne.symm hab, Ne.symm har, Ne.symm hbr]
    have hr : R.card = 3 := by simp [R, hab, har, hbr]
    rw [he, hr]
    omega
  have supplied : ∀ S ∈ family, ∃ i ∈ R, (q S).eval (values i) ∈ K i := by
    intro S hs
    rcases serves S hs with ha | hb
    · exact ⟨a, by simp [R], by simpa [K] using ha⟩
    · exact ⟨b, by simp [R], by simpa [K, Ne.symm hab] using hb⟩
  exact TwoAnchorListWitness.list_lower_many D values hpowers R K empty family q y
    degree t gain hq shape ordinary supplied caps total

/-- Arithmetic of the external first-prime census; no census hypothesis is hidden. -/
theorem first_arithmetic :
    116468 * 36 ≤ (2 ^ 22 : ℕ) ∧ 116257 * 36 ≤ (2 ^ 22 : ℕ) ∧
    862588390 + 225481056 = (1088069446 : ℕ) ∧
    1088069446 = (2 ^ 30 + 14327622 : ℕ) ∧
    36 * 2 ^ 22 + (2 ^ 22 - 1) + 36 + 918552541 = (2 ^ 30 : ℕ) ∧
    918552541 + 10 = (918552551 : ℕ) := by norm_num

/-- Arithmetic of the external second-prime census. -/
theorem second_arithmetic :
    381152 * 11 ≤ (2 ^ 22 : ℕ) ∧ 380756 * 11 ≤ (2 ^ 22 : ℕ) ∧
    1833953895 + 425852460 = (2259806355 : ℕ) ∧
    2259806355 = (2 ^ 31 + 112322707 : ℕ) ∧
    36 * 2 ^ 22 + (2 ^ 22 - 1) + 11 + 918552566 = (2 ^ 30 : ℕ) ∧
    918552566 + 3 = (918552569 : ℕ) := by norm_num

#print axioms third_fibre_list
#print axioms sharp_capacity
#print axioms roots_avoided
#print axioms difference_cost
#print axioms cheap_pattern_avoids
#print axioms vanisher_zero
#print axioms vanisher_degree
#print axioms vanisher_nonzero
#print axioms full_allocations
#print axioms lifted_degree
#print axioms first_arithmetic
#print axioms second_arithmetic
end ProximityGap.QuarterFibreReserve
