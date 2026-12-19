/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constant-value classes at several serving roots

Two ingredients of the count in `eighth-root-palettes.md` are field-independent.
A reflection orbit of splits acts by one factor per node, including singleton
orbits. If the same finite set of last splits is admissible in two orientations
then it has half-turn symmetry. Neither lemma assumes a list census.
-/

set_option autoImplicit false
namespace ProximityGap.EighthRootPalettes

open Finset

section Field
variable {K : Type*} [Field K] {a z : K}

/-- Ratio of the new locator to the old locator at a serving root. -/
def ratio (a z : K) : K := (a^2 - z⁻¹) / (a-z)

/-- Reflection in multiplicative coordinates. -/
def mate (a z : K) : K := (a*z)⁻¹

theorem mate_mate (ha : a ≠ 0) (hz : z ≠ 0) : mate a (mate a z) = z := by
  unfold mate
  field_simp

theorem ratio_pair (ha : a ≠ 0) (hz : z ≠ 0)
    (hd : a - z ≠ 0) (he : a - mate a z ≠ 0) :
    ratio a z * ratio a (mate a z) = a^2 := by
  unfold ratio
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hd he)]
  unfold mate
  field_simp
  <;> ring

theorem ratio_fixed (hd : a - z ≠ 0) (hf : mate a z = z) :
    ratio a z = a := by
  have hi : z⁻¹ = a*z := by
    simpa only [mate, inv_inv] using congrArg Inv.inv hf.symm
  unfold ratio
  rw [div_eq_iff hd, hi]
  ring

/-- Every reflected pair contributes `a²` and every fixed point contributes `a`.
This excludes a possible sign ambiguity at singleton orbits. -/
theorem ratio_closed (s : Finset K) (ha : a ≠ 0)
    (hz : ∀ z ∈ s, z ≠ 0) (hd : ∀ z ∈ s, a - z ≠ 0)
    (hs : ∀ z ∈ s, mate a z ∈ s) :
    ∏ z ∈ s, ratio a z = a ^ s.card := by
  have h : ∏ z ∈ s, ratio a z / a = 1 := by
    apply prod_involution (fun z _ => mate a z)
    · intro z h
      rw [div_mul_div_comm, ratio_pair ha (hz z h) (hd z h) (hd _ (hs z h)), sq, div_self]
      exact mul_ne_zero ha ha
    · intro z h hn he
      exact hn (by rw [ratio_fixed (hd z h) he, div_self ha])
    · exact hs
    · intro z h
      exact mate_mate ha (hz z h)
  rw [prod_div_distrib, prod_const, div_eq_iff (pow_ne_zero _ ha), one_mul] at h
  exact h

/-- A split modulo its predictable scalar becomes a quotient of two binomials. -/
theorem ratio_normalize (ha : a ≠ 0) (hz : z ≠ 0) (hd : a - z ≠ 0) :
    ratio a z / a = (1 - (a^2*z)⁻¹) / (1 - z/a) := by
  have he : 1 - z/a = (a-z)/a := by field_simp
  rw [he]
  unfold ratio
  field_simp
  <;> ring

/-- Descend a binomial to the next layer in the exponent tree. -/
theorem split_binomial (z : K) : 1 - z^2 = (1-z)*(1- -z) := by ring

/-- Choose the positive representative and store the unit separately. -/
theorem invert_binomial (hz : z ≠ 0) : 1-z = -z*(1-z⁻¹) := by
  field_simp
  <;> ring

/-- Delete every node with a partner in the chosen set. The residual product
determines the entire normalized change of the locator. -/
theorem strip_pairs (s : Finset K) (ha : a ≠ 0)
    (hz : ∀ z ∈ s, z ≠ 0) (hd : ∀ z ∈ s, a - z ≠ 0) [DecidableEq K] :
    (∏ z ∈ s, ratio a z / a) =
      ∏ z ∈ s.filter (fun z => mate a z ∉ s), ratio a z / a := by
  let p := fun z => mate a z ∈ s
  have hc : ∀ z ∈ s.filter p, mate a z ∈ s.filter p := by
    intro z h
    obtain ⟨h₁, h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h₂, by unfold p; rwa [mate_mate ha (hz _ h₁)]⟩
  have he : (∏ z ∈ s.filter p, ratio a z / a) = 1 := by
    rw [prod_div_distrib, prod_const, ratio_closed _ ha
      (fun z h => hz _ (mem_filter.mp h).1) (fun z h => hd _ (mem_filter.mp h).1) hc,
      div_self (pow_ne_zero _ ha)]
  rw [← prod_filter_mul_prod_filter_not s p, he, one_mul]

/-- Two opposite splits reduce to two factors with doubled exponents. -/
theorem antipodes (a z : K) :
    (1-a)/(1-z) * ((1- -a)/(1- -z)) = (1-a^2)/(1-z^2) := by
  rw [div_mul_div_comm, split_binomial a, split_binomial z]

end Field

section Orientation
variable {G : Type*} [AddCommGroup G]

/-- Repeated composition of the two reflections translates a chosen node. -/
theorem translate {S : Set G} {a b : G} (ha : ∀ x ∈ S, a-x ∈ S)
    (hb : ∀ x ∈ S, b-x ∈ S) (n : ℕ) {x : G} (hx : x ∈ S) :
    x + n • (a-b) ∈ S := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    convert ha _ (hb _ ih) using 1
    rw [succ_nsmul]
    abel

/-- Every nontrivial subgroup of the eight rotations contains the half-turn. -/
theorem eight_steps : ∀ a b : ZMod 8, a ≠ b →
    ∃ n : Fin 5, n.val • (a-b) = 4 := by
  decide

/-- In exponent coordinates the map `step` sends one to 32 modulo 256.
A set shared across orientations must survive translation by 128. -/
theorem shared_half_turn (step : ZMod 8 →+ G) {S : Set G} {a b : ZMod 8}
    (hab : a ≠ b) (ha : ∀ x ∈ S, step a - x ∈ S)
    (hb : ∀ x ∈ S, step b - x ∈ S) {x : G} (hx : x ∈ S) :
    x + step 4 ∈ S := by
  obtain ⟨n, hn⟩ := eight_steps a b hab
  rw [← hn, map_nsmul, map_sub]
  exact translate ha hb n hx

/-- It suffices to reflect only those selected nodes without a selected antipode.
If two orientations apply to that residue, there is no residue at all. -/
theorem shared_after_pairs (step : ZMod 8 →+ G) {S : Set G} {a b : ZMod 8}
    (hab : a ≠ b)
    (ha : ∀ x ∈ {y | y ∈ S ∧ y + step 4 ∉ S},
      step a - x ∈ S ∧ step a - x + step 4 ∉ S)
    (hb : ∀ x ∈ {y | y ∈ S ∧ y + step 4 ∉ S},
      step b - x ∈ S ∧ step b - x + step 4 ∉ S) {x : G} (hx : x ∈ S) :
    x + step 4 ∈ S := by
  by_contra hn
  have he := shared_half_turn step (S := {y | y ∈ S ∧ y + step 4 ∉ S})
    hab ha hb (x := x) ⟨hx, hn⟩
  exact hn he.1

end Orientation

#print axioms ratio_normalize
#print axioms split_binomial
#print axioms invert_binomial
#print axioms strip_pairs
#print axioms ratio_closed
#print axioms shared_half_turn
#print axioms antipodes
#print axioms shared_after_pairs

end ProximityGap.EighthRootPalettes
