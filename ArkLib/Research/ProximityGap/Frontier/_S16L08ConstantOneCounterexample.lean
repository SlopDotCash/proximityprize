/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Data.CodingTheory.ProximityGap.DCEnergyCorrection
import ArkLib.Research.ProximityGap.Frontier.REnergyTwoEqAdditiveEnergy

/-!
# A field where the constant-one DC energy bound fails: `μ_32 ⊂ F_449`, depth 2
(swarm 2026-12-16, lane 08)

`DCEnergyBound G r` is `q · E_r(G) - |G|^{2r} ≤ q · (2r-1)‼ · |G|^r`.  For the subgroup
`μ_32 = {x : x^32 = 1}` of `F_449` and `r = 2`:

```text
E_2(μ_32) = 5664,   449 · 5664 - 32^4 = 1494560  >  1379328 = 449 · 3 · 32^2.
```

## What is proved

* `rEnergy_mu32_two` : `rEnergy μ_32 2 = 5664` (the characteristic-zero value is
  `3 · 32^2 - 3 · 32 = 2976`).
* `not_dcEnergyBound_mu32_two` : `¬ DCEnergyBound μ_32 2`, against the in-tree definition.
* `not_forall_depth_dcEnergyBound_mu32` : the all-depth wall `∀ r, DCEnergyBound μ_32 r` fails.

The energy is computed by the kernel: `rEnergy G 2` is the in-tree `additiveEnergy`
(`rEnergy_two_eq_additiveEnergy`), the subgroup is enumerated as the powers of `10`, and the
resulting triple sum over `32^3` index triples is a statement about natural numbers checked by
`decide +kernel`.

## Scope

This is a SMALL-FIELD instance (`θ = log 32 / log 449 ≈ 0.57`).  It refutes the constant-one
bound only as a claim about every prime `p ≡ 1 (mod n)` and every depth.  It says nothing about
the production primes, where depth 2 is covered by `DCEnergyRungTwo` (which needs
`12^{φ(n)} < p^2`; here `12^16 > 449^2`).  A script search found no smaller instance:
`n ≤ 16` has no violation for `p < 4000`, and `449` is the first prime `p ≡ 1 (mod 32)` with one
(`scripts/probes/s16_l08_small_violation.py`).
-/

set_option autoImplicit false

open Finset

namespace ArkLib.ProximityGap.Frontier.S16L08ConstantOneCounterexample

open ArkLib.ProximityGap.SubgroupGaussSumMoment
open ArkLib.ProximityGap.DCEnergyCorrection
open ArkLib.ProximityGap.AdditiveEnergyRepBound (repCount additiveEnergy)

instance fact_prime_449 : Fact (Nat.Prime 449) := ⟨by norm_num⟩

/-- The subgroup `μ_32` of `F_449^×`. -/
def mu32 : Finset (ZMod 449) := Finset.univ.filter fun x => x ^ 32 = 1

/-- `10^i mod 449`. -/
def tab (i : ℕ) : ℕ := 10 ^ i % 449

theorem tab_lt (i : ℕ) : tab i < 449 := Nat.mod_lt _ (by norm_num)

theorem cast_tab (i : ℕ) : ((tab i : ℕ) : ZMod 449) = (10 : ZMod 449) ^ i := by
  unfold tab
  rw [ZMod.natCast_mod]
  push_cast
  rfl

/-- `10` has order `32` modulo `449`: its first `32` powers are distinct. -/
theorem tab_injOn : ∀ i ∈ Finset.range 32, ∀ j ∈ Finset.range 32, tab i = tab j → i = j := by
  decide +kernel

theorem pow_injOn :
    Set.InjOn (fun i : ℕ => (10 : ZMod 449) ^ i) (Finset.range 32 : Finset ℕ) := by
  intro i hi j hj hij
  simp only at hij
  rw [← cast_tab, ← cast_tab, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (tab_lt i), Nat.mod_eq_of_lt (tab_lt j)] at hij
  exact tab_injOn i hi j hj hij

/-- `μ_32` is the set of the first `32` powers of `10`. -/
theorem mu32_eq_image : mu32 = (Finset.range 32).image fun i : ℕ => (10 : ZMod 449) ^ i := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have h32 : (10 : ZMod 449) ^ 32 = 1 := by decide +kernel
    simp only [mu32, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← pow_mul, mul_comm, pow_mul, h32, one_pow]
  · rw [Finset.card_image_of_injOn pow_injOn, Finset.card_range]
    have hsub : mu32.val ≤ Polynomial.nthRoots 32 (1 : ZMod 449) := by
      refine (Multiset.le_iff_subset mu32.nodup).mpr fun x hx => ?_
      have hx' : x ∈ mu32 := hx
      simp only [mu32, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      exact (Polynomial.mem_nthRoots (by norm_num)).mpr hx'
    exact (Multiset.card_le_card hsub).trans (Polynomial.card_nthRoots 32 1)

theorem card_mu32 : mu32.card = 32 := by
  rw [mu32_eq_image, Finset.card_image_of_injOn pow_injOn, Finset.card_range]

/-- Membership of `10^i + 10^j - 10^k` in `μ_32` as a statement about natural numbers. -/
theorem mem_mu32_iff (i j k : ℕ) :
    (10 : ZMod 449) ^ i + (10 : ZMod 449) ^ j - (10 : ZMod 449) ^ k ∈ mu32
      ↔ (tab i + tab j + (449 - tab k)) ^ 32 % 449 = 1 := by
  have hcast : (((tab i + tab j + (449 - tab k) : ℕ)) : ZMod 449)
      = (10 : ZMod 449) ^ i + (10 : ZMod 449) ^ j - (10 : ZMod 449) ^ k := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (tab_lt k).le, cast_tab, cast_tab, cast_tab]
    have h449 : ((449 : ℕ) : ZMod 449) = 0 := ZMod.natCast_self 449
    rw [h449]
    ring
  simp only [mu32, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hcast, ← Nat.cast_pow]
  have h1 : (1 : ZMod 449) = ((1 : ℕ) : ZMod 449) := by simp
  rw [h1, ZMod.natCast_eq_natCast_iff']

/-- The kernel computation: the number of index triples `(i, j, k)` with
`10^i + 10^j - 10^k ∈ μ_32`. -/
theorem triple_count :
    (∑ i ∈ Finset.range 32, ∑ j ∈ Finset.range 32, ∑ k ∈ Finset.range 32,
      if (tab i + tab j + (449 - tab k)) ^ 32 % 449 = 1 then 1 else 0) = 5664 := by
  decide +kernel

/-- `E_2(μ_32) = 5664` in `F_449`. -/
theorem rEnergy_mu32_two : rEnergy mu32 2 = 5664 := by
  rw [rEnergy_two_eq_additiveEnergy]
  unfold additiveEnergy repCount
  rw [← triple_count]
  simp only [Finset.card_filter]
  rw [mu32_eq_image, Finset.sum_image pow_injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_image pow_injOn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_image pow_injOn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mu32_eq_image]
  simp only [mem_mu32_iff]

/-- **The constant-one DC energy bound fails for `μ_32 ⊂ F_449` at depth `2`.** -/
theorem not_dcEnergyBound_mu32_two : ¬ DCEnergyBound mu32 2 := by
  unfold DCEnergyBound
  rw [rEnergy_mu32_two, card_mu32, ZMod.card]
  have hdf : Nat.doubleFactorial (2 * 2 - 1) = 3 := by decide
  rw [hdf]
  norm_num

/-- The all-depth constant-one wall fails for `μ_32 ⊂ F_449`. -/
theorem not_forall_depth_dcEnergyBound_mu32 : ¬ ∀ r : ℕ, DCEnergyBound mu32 r :=
  fun h => not_dcEnergyBound_mu32_two (h 2)

end ArkLib.ProximityGap.Frontier.S16L08ConstantOneCounterexample

section AxiomAudit

open ArkLib.ProximityGap.Frontier.S16L08ConstantOneCounterexample

#print axioms rEnergy_mu32_two
#print axioms not_dcEnergyBound_mu32_two
#print axioms not_forall_depth_dcEnergyBound_mu32

end AxiomAudit
