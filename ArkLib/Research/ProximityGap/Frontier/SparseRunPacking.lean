/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.PlotkinBoundCard
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Localized support packing with sparse defects

After grouping rounded run endpoints, binary agreement supports vary on a
small coordinate set and differ from a common pattern on at most `s` other
sites. Puncturing the latter sites loses at most `2s` pairwise distance.
The binary Plotkin bound then bounds the actual number of supports in a
class. Endpoint counting and the Reed--Solomon application are written in
`multi-run-fibre-safety.md`; the local distance and cardinality theorem and
production arithmetic below are kernel checked.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace ProximityGap.SparseRunPacking

/-- Sparse changes outside the variable coordinates cost at most twice their
per-message budget. The alphabet inside the variable coordinates is binary. -/
theorem localized_plotkin {U V : Type} [Fintype U] [Fintype V]
    {L g s : ℕ} (inside : Fin L → U → Bool) (outside : Fin L → V → Bool)
    (baseline : V → Bool) (hsg : s≤g)
    (hdefect : ∀ i, hammingDist (outside i) baseline ≤ s)
    (hdistance : ∀ i j, i≠j → 2*g ≤
      hammingDist (inside i) (inside j) + hammingDist (outside i) (outside j)) :
    (L : ℝ)*(4*(g-s : ℕ) - Fintype.card U) ≤ 4*(g-s : ℕ) := by
  classical
  by_cases hL : L=0
  · subst L
    simp only [Nat.cast_zero, zero_mul]
    positivity
  have hd : ∀ i j, i≠j → (2*(g-s) : ℕ)≤hammingDist (inside i) (inside j) := by
    intro i j hij
    have ho := hammingDist_triangle_right (outside i) (outside j) baseline
    have hi := hdefect i
    have hj := hdefect j
    have hm := hdistance i j hij
    omega
  have hp := ArkLib.CS25.plotkin_card_le inside (by decide) (2*(g-s))
    (fun i j hij => by exact_mod_cast hd i j hij) (by omega)
  norm_num only [Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at hp
  nlinarith

/-- A convenient integral class cap for endpoint cells of width `w`. -/
theorem localized_cap {U V : Type} [Fintype U] [Fintype V]
    {L g s r w C : ℕ} (inside : Fin L → U → Bool) (outside : Fin L → V → Bool)
    (baseline : V → Bool) (hsg : s<g) (hC : 0<C)
    (hdefect : ∀ i, hammingDist (outside i) baseline ≤ s)
    (hdistance : ∀ i j, i≠j → 2*g ≤
      hammingDist (inside i) (inside j) + hammingDist (outside i) (outside j))
    (hU : Fintype.card U≤2*r*(w-1))
    (hprice : C*r*(w-1)≤2*(g-s)*(C-1)) : L≤C := by
  have hp := localized_plotkin inside outside baseline hsg.le hdefect hdistance
  have hU' : (Fintype.card U : ℝ)≤2*r*(w-1 : ℕ) := by exact_mod_cast hU
  have hprice' : (C : ℝ)*r*(w-1 : ℕ)≤2*(g-s : ℕ)*(C-1 : ℕ) := by
    exact_mod_cast hprice
  rw [Nat.cast_sub (by omega : 1≤C), Nat.cast_one] at hprice'
  have hCp : (0 : ℝ)<C := by exact_mod_cast hC
  have hgap : (0 : ℝ)<(g-s : ℕ) := by exact_mod_cast (show 0<g-s by omega)
  have hcoeff : (0 : ℝ)<4*(g-s : ℕ)-Fintype.card U := by nlinarith
  have hbound : (L : ℝ)≤C := by nlinarith
  exact_mod_cast hbound

/-- Count of rounded endpoint signatures, padded to exactly `2r` endpoints.
The factor two is the value at the cyclic reference site. -/
def signatures (cells runs : ℕ) : ℕ := 2*(cells+2*runs-1).choose (2*runs)

/-- Certified BLS predecessor packages. These are counts for the structured
sublist, not unrestricted prize-safety statements. -/
theorem production_packages :
    20*10*(2200779-1)≤2*(12583044-1000000)*(20-1) ∧
    1073741824≤488*2200779 ∧
    20*signatures 488 10 = 14164902005916790669571168556019602000 ∧
    20*signatures 488 10 < 154095187621958656428822154526901524485 ∧
    17*8*(2937187-1)≤2*(12583044-100000)*(17-1) ∧
    1073741824≤366*2937187 ∧
    268435456*17*signatures 366 8 = 62491304247860788828667370756322099200 ∧
    268435456*17*signatures 366 8 < 154095187621958656428822154526901524485 ∧
    15*7*(2022146-1)≤2*(12583044-5000000)*(15-1) ∧
    1073741824≤531*2022146 ∧
    268435456*15*signatures 531 7 < 154095187621958656428822154526901524485 := by
  simp only [signatures, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem all_scale_budget :
    536870912*17*signatures 366 8 = 124982608495721577657334741512644198400 ∧
    536870912*17*signatures 366 8 < 154095187621958656428822154526901524485 := by
  simp only [signatures, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Arithmetic for the complement of the new class in the earlier actual
near-budget construction. Existence of that construction is written in the
attributed dyadic-norm-carry-fibres note, not proved by this arithmetic lemma. -/
theorem geometry_complement_count :
    151648842985126888711886306397866842677 -
      124982608495721577657334741512644198400 =
      26666234489405311054551564885222644277 ∧
    173*154095187621958656428822154526901524485 <
      1000*26666234489405311054551564885222644277 ∧
    151648842985126888711886306397866842677 <
      154095187621958656428822154526901524485 := by
  decide +kernel

#print axioms geometry_complement_count
#print axioms all_scale_budget
#print axioms localized_plotkin
#print axioms localized_cap
#print axioms production_packages
end ProximityGap.SparseRunPacking
