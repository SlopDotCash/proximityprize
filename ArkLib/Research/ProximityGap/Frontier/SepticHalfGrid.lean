/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SepticHalfSeed
import ArkLib.Research.ProximityGap.Frontier.SmoothDomainMcaEquivalence
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The physical grid, the common roots and the fresh sites of the six-septic construction -/
set_option autoImplicit false
-- The cardinality checks reduce to six sums of sixteen short rows.
set_option maxRecDepth 8192
noncomputable section
namespace ProximityGap.SepticHalf
open ArkLib.ProximityGap.PrizeShapePrimeP30Second (P g prime_P orderOf_g)
open Polynomial Finset
local instance : Fact (Nat.Prime P) := ⟨prime_P⟩

abbrev Site := Σ _ : Fin 16, Fin S

private def index : Site ≃ Fin N :=
  (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

private theorem primitive : IsPrimitiveRoot g N := IsPrimitiveRoot.iff_orderOf.mpr orderOf_g

def grid : Site ↪ F :=
  ⟨fun u => g ^ (index u).val,
   fun x y h => index.injective (Fin.ext (primitive.pow_inj (index x).isLt (index y).isLt h))⟩

theorem card_sites : Fintype.card Site = N :=
  (Fintype.card_congr index).trans (Fintype.card_fin _)

instance smooth : ReedSolomon.Smooth grid where
  H := rootsOfUnity N F
  a := 1
  h_card_pow2 := ⟨30, card_sites⟩
  h_coset := by
    classical
    ext x
    constructor
    · intro hx
      obtain ⟨u, _, rfl⟩ := mem_image.mp hx
      have nz : g ≠ 0 := primitive.ne_zero (by decide)
      let y : Fˣ := Units.mk0 (grid u) (pow_ne_zero _ nz)
      refine ⟨y, (mem_rootsOfUnity _ _).mpr ?_, one_mul _⟩
      apply Units.ext
      change (g ^ (index u).val) ^ N = 1
      rw [← pow_mul, Nat.mul_comm, pow_mul, primitive.pow_eq_one, one_pow]
    · rintro ⟨y, hy, rfl⟩
      have he : (y : F) ^ N = 1 := by
        rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp hy]
        rfl
      obtain ⟨i, hi, e⟩ := primitive.eq_pow_of_pow_eq_one he
      refine mem_image.mpr ⟨index.symm ⟨i, hi⟩, mem_univ _, ?_⟩
      change g ^ (index (index.symm ⟨i, hi⟩)).val = 1 * (y : F)
      rw [index.apply_symm_apply, one_mul]
      exact e

theorem grid_power (u : Site) : (grid u) ^ S = omega16 ^ u.1.val := by
  change (g ^ (u.1.val + 16 * u.2.val)) ^ S = _
  have hr : (g ^ (16 * u.2.val)) ^ S = 1 := by
    have h : 16 * u.2.val * S = N * u.2.val := by
      change 16 * u.2.val * S = (16 * S) * u.2.val
      ac_rfl
    rw [← pow_mul, h, pow_mul, primitive.pow_eq_one, one_pow]
  rw [pow_add, mul_pow, hr, mul_one, ← pow_mul, Nat.mul_comm, pow_mul, generator_power]

def cut (j : Fin 16) : ℕ :=
  if j = 2 ∨ j = 7 then 16777215 else if j = 8 ∨ j = 13 then 16777216 else 0

def dropSite : Site := ⟨2, ⟨16777215, by decide⟩⟩

private def coreCut (i : Fin 6) (j : Fin 16) : ℕ :=
  if j ∈ mask i then cut j + (if i = 4 ∧ j = 2 then 1 else 0) else S

private def freshCut (i : Fin 6) (j : Fin 16) : ℕ :=
  if permitted i j then cut j + (if j = 2 then 1 else 0) else S

private def initial (d : Fin 16 → ℕ) : Finset Site :=
  univ.sigma fun j => univ.filter fun r : Fin S => r.val < d j

private theorem initial_size (d : Fin 16 → ℕ) : (initial d).card =
    ∑ j, min S (d j) := by
  simp only [initial, card_sigma, Fin.card_filter_val_lt]

private theorem mem_initial (d : Fin 16 → ℕ) (x : Site) :
    x ∈ initial d ↔ x.2.val < d x.1 := by
  simp [initial]

def common : Finset Site := initial cut
def core (i : Fin 6) : Finset Site := initial (coreCut i)
def fresh (i : Fin 6) : Finset Site := (initial (freshCut i))ᶜ
def events : Finset (Σ _ : Fin 6, Site) := univ.sigma fresh

theorem counts :
    common.card = S - 2 ∧ events.card = total ∧
      ∀ i, (core i).card = 704643071 + (if i = 2 then 1 else 0) := by
  simp only [common, events, core, fresh, card_sigma, card_compl, card_sites, initial_size]
  decide +kernel

theorem core_cases (i : Fin 6) (x : Site) (hx : x ∈ core i) :
    x ∈ common ∨ x.1 ∉ mask i ∨ (i = 4 ∧ x = dropSite) := by
  rw [core, mem_initial, coreCut] at hx
  by_cases h : x.1 ∈ mask i
  · rw [ite_eq_left h] at hx
    by_cases hs : i = 4 ∧ x.1 = 2
    · rw [ite_eq_left hs] at hx
      by_cases hw : x.2.val < cut x.1
      · exact .inl ((mem_initial _ _).mpr hw)
      right
      right
      refine ⟨hs.1, ?_⟩
      obtain ⟨j, r⟩ := x
      have hj : j = 2 := hs.2
      subst j
      have hr : r.val = cut 2 := by
        change r.val < cut 2 + 1 at hx
        change ¬r.val < cut 2 at hw
        omega
      exact congrArg (fun t : Fin S => (⟨2, t⟩ : Site)) (Fin.ext hr)
    · rw [ite_eq_right hs, add_zero] at hx
      exact .inl ((mem_initial _ _).mpr hx)
  · exact .inr (.inl h)

theorem fresh_cases (i : Fin 6) (x : Site) (hx : x ∈ fresh i) :
    permitted i x.1 ∧ x ∉ common ∧ x ≠ dropSite := by
  rw [fresh, mem_compl, mem_initial, freshCut] at hx
  by_cases h : permitted i x.1
  · rw [ite_eq_left h] at hx
    refine ⟨h, ?_, ?_⟩
    · rw [common, mem_initial]
      omega
    · rintro rfl
      exact hx (by decide)
  · rw [ite_eq_right h] at hx
    exact (hx x.2.isLt).elim

def locator : F[X] := ∏ x ∈ common, (X - C (grid x))

theorem locator_zero (x : Site) : locator.eval (grid x) = 0 ↔ x ∈ common := by
  simp [locator, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, grid.injective.eq_iff]

theorem locator_degree : locator.natDegree ≤ S - 2 := by
  unfold locator
  apply (natDegree_prod_le common (fun x => X - C (grid x))).trans
  simp only [natDegree_X_sub_C, sum_const, nsmul_eq_mul, mul_one, counts.1, Nat.cast_id, le_refl]

#print axioms smooth
#print axioms grid_power
#print axioms counts
#print axioms core_cases
#print axioms fresh_cases

end ProximityGap.SepticHalf
