/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._FS2PatternAnnihilatorResultant
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Swarm 2026-12-16, lane 20: root multiplicity of the pattern resultant

FS2 (`_FS2PatternAnnihilatorResultant.lean`) proves that a prime `p` divides the pattern
resultant `Res(X^m + 1, g)` as soon as `g` and `X^m + 1` have one common root in
characteristic `p`.  This file proves the multiplicity form for split primes:

* `prime_pow_card_dvd_patternResultant` — let `p` be an odd prime, `m = 2^k`, and `x₀ ∈ ZMod p`
  with `x₀^m = -1`.  The roots of `X^m + 1` in `ZMod p` are the `m` odd powers `x₀^(2i+1)`,
  `i < m`.  If `g ∈ ℤ[X]` vanishes at the roots indexed by `T ⊆ range m`, then
  `p ^ |T| ∣ Res(X^m + 1, g)`.

Proof: Hensel lifts `x₀` to `z ∈ ℤ_[p]` with `z^m = -1`; `X^m + 1` splits over `ℤ_[p]` with
roots `z^(2i+1)`; the resultant is the product of the values `g(z^(2i+1))`
(`resultant_eq_prod_eval`), and each value indexed by `T` lies in the maximal ideal.

Why it matters: for a prime family the FS1 ledger counts a pattern once per prime at which it
vanishes at *some* root.  With the multiplicity, the count is per (prime, root) pair, and
since the excess is the same at every primitive root this gains the factor `m = n/2` in the
prime-averaged bound (`_S16L20SharpAveragedLedger.lean`).

Nothing here is a statement about a particular prime field.
Target axiom set: `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ArkLib.ProximityGap.Frontier.S16L20ResultantRootMultiplicity

open ArkLib.ProximityGap.Frontier.FS2PatternAnnihilatorResultant

variable {p : ℕ} [hp : Fact p.Prime]

/-- An element of `ℤ_[p]` with nonzero residue has norm one. -/
theorem norm_eq_one_of_toZMod_ne_zero {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 := by
  by_contra hne
  have hlt : ‖x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one x) hne
  have hmem : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact hlt
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hmem
  exact h hmem

/-- An element of `ℤ_[p]` with zero residue has norm below one. -/
theorem norm_lt_one_of_toZMod_eq_zero {x : ℤ_[p]} (h : PadicInt.toZMod x = 0) : ‖x‖ < 1 := by
  have hmem : x ∈ RingHom.ker (PadicInt.toZMod (p := p)) := RingHom.mem_ker.mpr h
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hmem
  exact hmem

/-- **Hensel lift of a root of `X^(2^k) + 1`.**  For an odd prime `p`, every `x₀ ∈ ZMod p` with
`x₀^(2^k) = -1` is the residue of some `z ∈ ℤ_[p]` with `z^(2^k) = -1`. -/
theorem exists_padicInt_root (k : ℕ) (hp2 : p ≠ 2) (x₀ : ZMod p) (hx₀ : x₀ ^ (2 ^ k) = -1) :
    ∃ z : ℤ_[p], z ^ (2 ^ k) = -1 ∧ PadicInt.toZMod z = x₀ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set m : ℕ := 2 ^ k with hm
  have hm0 : 0 < m := by positivity
  set a : ℤ_[p] := ((x₀.val : ℕ) : ℤ_[p]) with ha
  have hres : PadicInt.toZMod a = x₀ := by
    rw [ha, map_natCast, ZMod.natCast_zmod_val]
  have hx₀0 : x₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm0.ne'] at hx₀
    exact (neg_ne_zero.mpr one_ne_zero) hx₀.symm
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')
  set F : ℤ_[p][X] := X ^ m + 1 with hF
  have hFa : F.aeval a = a ^ m + 1 := by simp [hF]
  have hF'a : F.derivative.aeval a = (m : ℤ_[p]) * a ^ (m - 1) := by
    simp [hF, derivative_X_pow]
  have hnormF : ‖F.aeval a‖ < 1 := by
    apply norm_lt_one_of_toZMod_eq_zero
    rw [hFa, map_add, map_pow, map_one, hres, hx₀]
    ring
  have hnormF' : ‖F.derivative.aeval a‖ = 1 := by
    apply norm_eq_one_of_toZMod_ne_zero
    rw [hF'a, map_mul, map_pow, map_natCast, hres, hm]
    push_cast
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hx₀0)
  have hhens : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hnormF']; simpa using hnormF
  obtain ⟨z, hz, hdist, -, -⟩ := hensels_lemma hhens
  refine ⟨z, ?_, ?_⟩
  · have : z ^ m + 1 = 0 := by simpa [hF] using hz
    exact eq_neg_of_add_eq_zero_left this
  · rw [hnormF'] at hdist
    have hmem : z - a ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
      exact hdist
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
    rw [hmem, hres]

/-- Residue of an integer-polynomial value: `toZMod (g(y)) = g(toZMod y)`. -/
theorem toZMod_aeval (g : ℤ[X]) (y : ℤ_[p]) :
    PadicInt.toZMod (aeval y g) = aeval (PadicInt.toZMod y) g := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

/-- **Root multiplicity of the pattern resultant.**  Let `p` be an odd prime and `x₀ ∈ ZMod p`
with `x₀^(2^k) = -1`.  If `g ∈ ℤ[X]` vanishes at the roots `x₀^(2i+1)`, `i ∈ T ⊆ range (2^k)`,
of `X^(2^k) + 1`, then `p ^ |T|` divides `Res(X^(2^k) + 1, g)`. -/
theorem prime_pow_card_dvd_patternResultant {k : ℕ} (hp2 : p ≠ 2) (g : ℤ[X])
    (x₀ : ZMod p) (hx₀ : x₀ ^ (2 ^ k) = -1) (T : Finset ℕ) (hT : T ⊆ range (2 ^ k))
    (hroot : ∀ i ∈ T, aeval (x₀ ^ (2 * i + 1)) g = 0) :
    (p : ℤ) ^ T.card ∣ patternResultant (2 ^ k) g := by
  classical
  set m : ℕ := 2 ^ k with hm
  have hm0 : 0 < m := by positivity
  obtain ⟨z, hz, hzres⟩ := exists_padicInt_root k hp2 x₀ hx₀
  rw [← hm] at hz
  -- `z` has order `2m = 2^(k+1)`
  have hne1 : ¬ z ^ 2 ^ k = 1 := by
    rw [← hm, hz]
    intro h
    have h2 : (2 : ℤ_[p]) = 0 := by linear_combination -h
    exact two_ne_zero h2
  have hpow1 : z ^ 2 ^ (k + 1) = 1 := by
    rw [pow_succ, pow_mul, ← hm, hz]; norm_num
  have hord : orderOf z = 2 ^ (k + 1) := orderOf_eq_prime_pow hne1 hpow1
  -- the roots
  set w : ℕ → ℤ_[p] := fun i => z ^ (2 * i + 1) with hw
  have hwroot : ∀ i, w i ^ m = -1 := by
    intro i
    rw [hw]
    show (z ^ (2 * i + 1)) ^ m = -1
    rw [← pow_mul, mul_comm, pow_mul, hz]
    exact Odd.neg_one_pow ⟨i, rfl⟩
  have hwinj : Set.InjOn w (range m : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < m := mem_range.mp hi
    have hj' : j < m := mem_range.mp hj
    have hinj := pow_injOn_Iio_orderOf (x := z)
    have h1 : 2 * i + 1 ∈ Set.Iio (orderOf z) := by
      rw [hord, Set.mem_Iio, pow_succ, ← hm]; omega
    have h2 : 2 * j + 1 ∈ Set.Iio (orderOf z) := by
      rw [hord, Set.mem_Iio, pow_succ, ← hm]; omega
    have := hinj h1 h2 hij
    omega
  -- the mapped polynomials
  set φ : ℤ →+* ℤ_[p] := Int.castRingHom ℤ_[p] with hφ
  set fP : ℤ_[p][X] := (fpoly m).map φ with hfP
  set gP : ℤ_[p][X] := g.map φ with hgP
  have hmonic : fP.Monic := (fpoly_monic hm0).map _
  have hfdeg : fP.natDegree = m := by
    rw [hfP, (fpoly_monic hm0).natDegree_map, fpoly_natDegree hm0]
  have hgdeg : gP.natDegree ≤ g.natDegree := Polynomial.natDegree_map_le
  have hfeval : ∀ y : ℤ_[p], fP.eval y = y ^ m + 1 := by
    intro y; simp [hfP, fpoly]
  -- root multiset
  set s : Multiset ℤ_[p] := (range m).val.map w with hs
  have hsnodup : s.Nodup := by
    rw [hs]
    exact Multiset.Nodup.map_on
      (fun i hi j hj hij => hwinj (by simpa using hi) (by simpa using hj) hij)
      (range m).nodup
  have hssub : s ⊆ fP.roots := by
    intro y hy
    rw [hs, Multiset.mem_map] at hy
    obtain ⟨i, -, rfl⟩ := hy
    rw [mem_roots hmonic.ne_zero, IsRoot, hfeval, hwroot i]
    ring
  have hscard : Multiset.card s = m := by
    rw [hs, Multiset.card_map]; simp
  have hroots : s = fP.roots := by
    apply Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hsnodup).mpr hssub)
    rw [hscard, ← hfdeg]
    exact Polynomial.card_roots' fP
  have hsplits : fP.Splits := by
    rw [splits_iff_card_roots, ← hroots, hscard, hfdeg]
  -- the resultant as a product over the roots
  have hcast : resultant fP gP m g.natDegree = ((patternResultant m g : ℤ) : ℤ_[p]) := by
    unfold patternResultant
    rw [hfP, hgP, resultant_map_map]
    simp [hφ]
  have hprod := resultant_eq_prod_eval fP gP g.natDegree hgdeg hsplits
  rw [hfdeg, hmonic.leadingCoeff, one_pow, one_mul, ← hroots, hs, Multiset.map_map] at hprod
  have hprod' : ((patternResultant m g : ℤ) : ℤ_[p]) = ∏ i ∈ range m, aeval (w i) g := by
    rw [← hcast, hprod]
    show ((range m).val.map (gP.eval ∘ w)).prod = ∏ i ∈ range m, aeval (w i) g
    rw [Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl (fun i _ => ?_)
    show gP.eval (w i) = aeval (w i) g
    rw [hgP, hφ, ← algebraMap_int_eq, eval_map, ← aeval_def]
  -- each factor indexed by `T` is divisible by `p`
  have hdiv : ∀ i ∈ T, (p : ℤ_[p]) ∣ aeval (w i) g := by
    intro i hi
    rw [← PadicInt.norm_lt_one_iff_dvd]
    apply norm_lt_one_of_toZMod_eq_zero
    rw [toZMod_aeval, hw]
    show aeval (PadicInt.toZMod (z ^ (2 * i + 1))) g = 0
    rw [map_pow, hzres]
    exact hroot i hi
  have hpowdvd : (p : ℤ_[p]) ^ T.card ∣ ((patternResultant m g : ℤ) : ℤ_[p]) := by
    rw [hprod']
    calc (p : ℤ_[p]) ^ T.card = ∏ _i ∈ T, (p : ℤ_[p]) := by rw [Finset.prod_const]
      _ ∣ ∏ i ∈ T, aeval (w i) g := Finset.prod_dvd_prod_of_dvd _ _ hdiv
      _ ∣ ∏ i ∈ range m, aeval (w i) g := Finset.prod_dvd_prod_of_subset _ _ _ hT
  exact_mod_cast (PadicInt.pow_p_dvd_int_iff T.card (patternResultant m g)).mp hpowdvd

-- Axiom audit (expected: [propext, Classical.choice, Quot.sound], no sorryAx)
#print axioms exists_padicInt_root
#print axioms prime_pow_card_dvd_patternResultant

end ArkLib.ProximityGap.Frontier.S16L20ResultantRootMultiplicity
