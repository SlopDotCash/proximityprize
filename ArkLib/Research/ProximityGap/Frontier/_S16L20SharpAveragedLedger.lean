/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L20ResultantRootMultiplicity
import ArkLib.Research.ProximityGap.Frontier._FS11GenericDepthDecomposition
import ArkLib.Research.ProximityGap.Frontier._FS16SharpResultantEnvelope

/-!
# Swarm 2026-12-16, lane 20: the sharp prime-averaged ledger for the depth-`r` excess

Setting: `n = 2^(k+1)`, `m = 2^k`.  For a prime `p` and `ζ ∈ ZMod p` with `ζ^m = -1`, let
`excAt k r ζ` be the number of pairs of exponent `r`-tuples `(a, b) ∈ [0,n)^r × [0,n)^r` whose
pattern polynomial `patternPolyG m a b` is nonzero in `ℤ[X]` but vanishes at `ζ`.  For a prime
field this is FS11's `wraparoundExcessG`, so the depth-`r` additive energy of `μ_n ⊂ 𝔽_p` is
`trivialCountG m r + excAt k r ζ` (`rEnergy_eq_trivial_add_excAt`).

## Main statement

`sum_excAt_le` — for every finite set `P` of odd primes `p ≥ 2^s`, each with a chosen
`ζ_p ∈ ZMod p`, `ζ_p^m = -1`, and every pair `(c, d)` with `(2r)^c ≤ 2^d`:

    c · s · ∑_{p ∈ P} excAt k r ζ_p  ≤  d · n^r · n^r.

In words: `∑_p E_r(p) · log₂(min P) ≤ n^{2r} · log₂(2r)`.  `badPrime_card_le` is the Markov
form: `c · s · T · #{p ∈ P : T ≤ excAt k r ζ_p} ≤ d · n^{2r}`.

## Relation to the in-tree FS ledger

The tree already has almost-all-primes statements of this kind: FS10
(`_FS10ExactEnergyAlmostAllPrimes.lean`) proves that the depth-3 excess is zero outside at
most `n⁶·((k+4)·n/s)` primes of any finite family of primes `≥ 2^s`, and FS14 is the Markov
ledger at every depth.  This file does not re-derive them; it sharpens the count.

FS14's `badPrime_capG` bounds `∑_p #{patterns vanishing at some root of p}` by
`n^{2r} · (k+1+b) · n / s`.  The statement here is smaller by the factor
`n · (k+1+b) / log₂(2r)` (about `2^33` at `n = 2^30`, `r = 5`), from two inputs:
* the root multiplicity `p^j ∣ Res` (`_S16L20ResultantRootMultiplicity.lean`) together with the
  fact that the excess is the same at every primitive root (`excAt_pow_odd`), which replaces
  "per prime" by "per (prime, root)" and gains `m = n/2`;
* FS16's envelope `|Res| ≤ (2r)^m` in place of FS3's Hadamard height.

## Scope

This is a statement about the *sum over a set of primes*.  It bounds the number of primes in
the set whose excess is large; it says nothing about any particular prime.
Target axiom set: `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Polynomial

namespace ArkLib.ProximityGap.Frontier.S16L20SharpAveragedLedger

open ArkLib.ProximityGap.SubgroupGaussSumMoment
open ArkLib.ProximityGap.Frontier.FS2PatternAnnihilatorResultant
open ArkLib.ProximityGap.Frontier.FS4Depth3PatternDecomposition
open ArkLib.ProximityGap.Frontier.FS11GenericDepthDecomposition
open ArkLib.ProximityGap.Frontier.FS16SharpResultantEnvelope
open ArkLib.ProximityGap.Frontier.S16L20ResultantRootMultiplicity

open scoped Classical

/-! ## The coefficient mass of a pattern polynomial is at most `2r` -/

/-- The coefficient mass as a sum over any index set containing the support. -/
theorem coeffMass_eq_sum_of_support_subset (g : ℤ[X]) {S : Finset ℕ} (hS : g.support ⊆ S) :
    coeffMass g = ∑ i ∈ S, (g.coeff i).natAbs := by
  unfold coeffMass
  refine Finset.sum_subset hS (fun i _ hi => ?_)
  rw [Polynomial.notMem_support_iff.mp hi]
  rfl

theorem coeffMass_add_le (f g : ℤ[X]) : coeffMass (f + g) ≤ coeffMass f + coeffMass g := by
  set S := f.support ∪ g.support ∪ (f + g).support with hS
  rw [coeffMass_eq_sum_of_support_subset (f + g) (S := S) (by rw [hS]; exact subset_union_right),
    coeffMass_eq_sum_of_support_subset f (S := S)
      (by rw [hS]; exact subset_union_left.trans subset_union_left),
    coeffMass_eq_sum_of_support_subset g (S := S)
      (by rw [hS]; exact subset_union_right.trans subset_union_left),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [coeff_add]
  exact Int.natAbs_add_le _ _

theorem coeffMass_neg (f : ℤ[X]) : coeffMass (-f) = coeffMass f := by
  unfold coeffMass
  rw [support_neg]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_neg, Int.natAbs_neg]

theorem coeffMass_sub_le (f g : ℤ[X]) : coeffMass (f - g) ≤ coeffMass f + coeffMass g := by
  rw [sub_eq_add_neg]
  exact (coeffMass_add_le f (-g)).trans (by rw [coeffMass_neg])

theorem coeffMass_zero : coeffMass (0 : ℤ[X]) = 0 := by
  simp [coeffMass]

theorem coeffMass_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    coeffMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffMass (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [coeffMass_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffMass_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeffMass_X_pow (e : ℕ) : coeffMass ((X : ℤ[X]) ^ e) = 1 := by
  rw [coeffMass_eq_sum_of_support_subset (X ^ e) (S := {e})]
  · simp
  · intro i hi
    rw [Polynomial.mem_support_iff, coeff_X_pow] at hi
    by_contra hne
    rw [Finset.mem_singleton] at hne
    exact hi (by simp [hne])

theorem coeffMass_monomF_le (m a : ℕ) : coeffMass (monomF m a) ≤ 1 := by
  unfold monomF
  split_ifs
  · rw [coeffMass_X_pow]
  · rw [coeffMass_neg, coeffMass_X_pow]

/-- **The pattern polynomial has coefficient mass at most `2r`.** -/
theorem coeffMass_patternPolyG_le (m : ℕ) {r : ℕ} (a b : Fin r → ℕ) :
    coeffMass (patternPolyG m a b) ≤ 2 * r := by
  unfold patternPolyG
  have hs : ∀ c : Fin r → ℕ, coeffMass (∑ i, monomF m (c i)) ≤ r := by
    intro c
    calc coeffMass (∑ i, monomF m (c i)) ≤ ∑ i : Fin r, coeffMass (monomF m (c i)) :=
          coeffMass_sum_le _ _
      _ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum (fun i _ => coeffMass_monomF_le m (c i))
      _ = r := by simp
  calc coeffMass ((∑ i, monomF m (a i)) - ∑ i, monomF m (b i))
      ≤ coeffMass (∑ i, monomF m (a i)) + coeffMass (∑ i, monomF m (b i)) := coeffMass_sub_le _ _
    _ ≤ r + r := Nat.add_le_add (hs a) (hs b)
    _ = 2 * r := by ring

/-! ## Per-pattern count of (prime, root) incidences -/

/-- **One polynomial, many primes and roots.**  Let `g ∈ ℤ[X]` have nonzero pattern resultant
`N = Res(X^(2^k)+1, g)` with `|N| ≤ B^(2^k)`.  For a finite set `P` of odd primes `≥ 2^s`, each
with a root `x₀ p` of `X^(2^k)+1` in `ZMod p` and a set `T p ⊆ range (2^k)` of indices `i` at
which `g(x₀ p ^ (2i+1)) = 0`:  `2^(s · ∑_p |T p|) ≤ B^(2^k)`. -/
theorem two_pow_incidences_le {k s B : ℕ} (g : ℤ[X])
    (hN0 : patternResultant (2 ^ k) g ≠ 0)
    (hNB : (patternResultant (2 ^ k) g).natAbs ≤ B ^ (2 ^ k))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 ^ s ≤ p ∧ p ≠ 2)
    (x₀ : (p : ℕ) → ZMod p) (hx₀ : ∀ p ∈ P, x₀ p ^ (2 ^ k) = -1)
    (T : ℕ → Finset ℕ) (hT : ∀ p ∈ P, T p ⊆ range (2 ^ k))
    (hroot : ∀ p ∈ P, ∀ i ∈ T p, aeval (x₀ p ^ (2 * i + 1)) g = 0) :
    2 ^ (s * ∑ p ∈ P, (T p).card) ≤ B ^ (2 ^ k) := by
  set N : ℤ := patternResultant (2 ^ k) g with hN
  -- each prime power divides `N`
  have hdvd : ∀ p ∈ P, ((p : ℤ) ^ (T p).card) ∣ N := by
    intro p hp
    have : Fact p.Prime := ⟨(hP p hp).1⟩
    exact prime_pow_card_dvd_patternResultant (hP p hp).2.2 g (x₀ p) (hx₀ p hp) (T p)
      (hT p hp) (hroot p hp)
  -- distinct primes: pairwise coprime powers
  have hcop : (P : Set ℕ).Pairwise
      (Function.onFun IsCoprime fun p : ℕ => ((p : ℤ) ^ (T p).card)) := by
    intro p hp q hq hpq
    show IsCoprime ((p : ℤ) ^ (T p).card) ((q : ℤ) ^ (T q).card)
    have h := Nat.coprime_pow_primes (T p).card (T q).card (hP p hp).1 (hP q hq).1 hpq
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr h
  have hprod : (∏ p ∈ P, ((p : ℤ) ^ (T p).card)) ∣ N := Finset.prod_dvd_of_coprime hcop hdvd
  have hprodN : (∏ p ∈ P, p ^ (T p).card) ∣ N.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hprod
    have hcast : (∏ p ∈ P, ((p : ℤ) ^ (T p).card)).natAbs = ∏ p ∈ P, p ^ (T p).card := by
      have : (∏ p ∈ P, ((p : ℤ) ^ (T p).card)) = ((∏ p ∈ P, p ^ (T p).card : ℕ) : ℤ) := by
        push_cast; rfl
      rw [this, Int.natAbs_natCast]
    rwa [hcast] at h
  have hNpos : 0 < N.natAbs := Int.natAbs_pos.mpr hN0
  calc 2 ^ (s * ∑ p ∈ P, (T p).card)
      = ∏ p ∈ P, (2 ^ s) ^ (T p).card := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    _ ≤ ∏ p ∈ P, p ^ (T p).card :=
        Finset.prod_le_prod (fun p hp => Nat.pow_le_pow_left (hP p hp).2.1 _)
    _ ≤ N.natAbs := Nat.le_of_dvd hNpos hprodN
    _ ≤ B ^ (2 ^ k) := hNB

/-! ## The excess at a point of `ZMod p`, and its independence of the primitive root -/

/-- The depth-`r` pattern family: pairs of exponent `r`-tuples over `[0, 2·2^k)`. -/
noncomputable def pats (k r : ℕ) : Finset ((Fin r → ℕ) × (Fin r → ℕ)) :=
  expTuples (2 * 2 ^ k) r ×ˢ expTuples (2 * 2 ^ k) r

theorem pats_card (k r : ℕ) : (pats k r).card = (2 * 2 ^ k) ^ r * (2 * 2 ^ k) ^ r := by
  rw [pats, Finset.card_product, expTuples_card]

/-- The depth-`r` excess at a point `x` of a commutative ring: the number of patterns that are
nonzero in `ℤ[X]` and vanish at `x`. -/
noncomputable def excAt (k r : ℕ) {R : Type*} [CommRing R] (x : R) : ℕ :=
  ((pats k r).filter (fun ab =>
    patternPolyG (2 ^ k) ab.1 ab.2 ≠ 0 ∧ aeval x (patternPolyG (2 ^ k) ab.1 ab.2) = 0)).card

section PrimeField

variable {p : ℕ} [hp : Fact p.Prime]

/-- In a prime field the excess is FS11's `wraparoundExcessG`. -/
theorem excAt_eq_wraparoundExcessG (k r : ℕ) (ζ : ZMod p) :
    excAt k r ζ = wraparoundExcessG ζ (2 ^ k) r := by
  unfold excAt wraparoundExcessG pats
  congr!

/-- A root of `X^(2^k) + 1` in an odd prime field is a primitive `2·2^k`-th root of unity. -/
theorem isPrimitiveRoot_of_pow_eq_neg_one {k : ℕ} (hp2 : p ≠ 2) {ζ : ZMod p}
    (hζ : ζ ^ (2 ^ k) = -1) : IsPrimitiveRoot ζ (2 * 2 ^ k) := by
  have hne1 : ¬ ζ ^ 2 ^ k = 1 := by
    rw [hζ]
    intro h
    have h2 : (2 : ZMod p) = 0 := by linear_combination -h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')
  have hpow1 : ζ ^ 2 ^ (k + 1) = 1 := by
    rw [pow_succ, pow_mul, hζ]; norm_num
  have hord : orderOf ζ = 2 ^ (k + 1) := orderOf_eq_prime_pow hne1 hpow1
  have h := IsPrimitiveRoot.orderOf ζ
  rwa [hord, pow_succ, mul_comm] at h

/-- **The energy decomposition at a root of `X^(2^k)+1`** (FS11, restated for `excAt`). -/
theorem rEnergy_eq_trivial_add_excAt {k : ℕ} (hp2 : p ≠ 2) {ζ : ZMod p}
    (hζ : ζ ^ (2 ^ k) = -1) (r : ℕ) :
    rEnergy ((range (2 * 2 ^ k)).image (ζ ^ ·)) r = trivialCountG (2 ^ k) r + excAt k r ζ := by
  rw [excAt_eq_wraparoundExcessG]
  exact rEnergy_eq_trivial_add_excess (by positivity) (isPrimitiveRoot_of_pow_eq_neg_one hp2 hζ) r

/-- The odd powers of a primitive root generate the same set of roots of unity. -/
theorem image_pow_odd_eq {k : ℕ} (hp2 : p ≠ 2) {ζ : ZMod p} (hζ : ζ ^ (2 ^ k) = -1) (i : ℕ) :
    (range (2 * 2 ^ k)).image ((ζ ^ (2 * i + 1)) ^ ·) = (range (2 * 2 ^ k)).image (ζ ^ ·) := by
  have hprim := isPrimitiveRoot_of_pow_eq_neg_one hp2 hζ
  have hcop : (2 * i + 1).Coprime (2 * 2 ^ k) := by
    rw [← pow_succ']
    refine Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ?_)
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hprim' : IsPrimitiveRoot (ζ ^ (2 * i + 1)) (2 * 2 ^ k) := hprim.pow_of_coprime _ hcop
  have hn0 : 0 < 2 * 2 ^ k := by positivity
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨((2 * i + 1) * j) % (2 * 2 ^ k), ?_, ?_⟩
    · exact mem_range.mpr (Nat.mod_lt _ hn0)
    · show ζ ^ (((2 * i + 1) * j) % (2 * 2 ^ k)) = (ζ ^ (2 * i + 1)) ^ j
      rw [← pow_mul]
      conv_rhs => rw [← Nat.div_add_mod ((2 * i + 1) * j) (2 * 2 ^ k)]
      rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
  · rw [Finset.card_image_of_injOn (fun x hx y hy hxy =>
        hprim.pow_inj (mem_range.mp hx) (mem_range.mp hy) hxy),
      Finset.card_image_of_injOn (fun x hx y hy hxy =>
        hprim'.pow_inj (mem_range.mp hx) (mem_range.mp hy) hxy)]

/-- **The excess is the same at every root of `X^(2^k)+1`.** -/
theorem excAt_pow_odd {k : ℕ} (hp2 : p ≠ 2) {ζ : ZMod p} (hζ : ζ ^ (2 ^ k) = -1) (r i : ℕ) :
    excAt k r (ζ ^ (2 * i + 1)) = excAt k r ζ := by
  have hζ' : (ζ ^ (2 * i + 1)) ^ (2 ^ k) = -1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ]
    exact Odd.neg_one_pow ⟨i, rfl⟩
  have h1 := rEnergy_eq_trivial_add_excAt hp2 hζ' r
  have h2 := rEnergy_eq_trivial_add_excAt hp2 hζ r
  rw [image_pow_odd_eq hp2 hζ i] at h1
  omega

end PrimeField

/-! ## The sharp averaged ledger -/

/-- The roots (as indices `i < 2^k`, root `x^(2i+1)`) at which a polynomial vanishes. -/
noncomputable def rootIdx (k : ℕ) {R : Type*} [CommRing R] (x : R) (g : ℤ[X]) : Finset ℕ :=
  (range (2 ^ k)).filter (fun i => aeval (x ^ (2 * i + 1)) g = 0)

theorem rootIdx_subset (k : ℕ) {R : Type*} [CommRing R] (x : R) (g : ℤ[X]) :
    rootIdx k x g ⊆ range (2 ^ k) := Finset.filter_subset _ _

theorem aeval_eq_zero_of_mem_rootIdx {k : ℕ} {R : Type*} [CommRing R] {x : R} {g : ℤ[X]}
    {i : ℕ} (hi : i ∈ rootIdx k x g) : aeval (x ^ (2 * i + 1)) g = 0 :=
  (Finset.mem_filter.mp hi).2

/-- The nonzero patterns. -/
noncomputable def nzPats (k r : ℕ) : Finset ((Fin r → ℕ) × (Fin r → ℕ)) :=
  (pats k r).filter (fun ab => patternPolyG (2 ^ k) ab.1 ab.2 ≠ 0)

theorem nzPats_card_le (k r : ℕ) : (nzPats k r).card ≤ (2 * 2 ^ k) ^ r * (2 * 2 ^ k) ^ r := by
  rw [← pats_card]
  exact Finset.card_filter_le _ _

/-- **Double count.**  Summing the excess over the odd powers `x^(2i+1)`, `i < 2^k`, counts
(pattern, root index) incidences. -/
theorem sum_excAt_pow_odd (k r : ℕ) {R : Type*} [CommRing R] (x : R) :
    ∑ i ∈ range (2 ^ k), excAt k r (x ^ (2 * i + 1))
      = ∑ ab ∈ nzPats k r, (rootIdx k x (patternPolyG (2 ^ k) ab.1 ab.2)).card := by
  calc ∑ i ∈ range (2 ^ k), excAt k r (x ^ (2 * i + 1))
      = ∑ i ∈ range (2 ^ k), ∑ ab ∈ nzPats k r,
          (if aeval (x ^ (2 * i + 1)) (patternPolyG (2 ^ k) ab.1 ab.2) = 0 then 1 else 0) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [excAt, nzPats, ← Finset.filter_filter, Finset.card_filter]
    _ = ∑ ab ∈ nzPats k r, ∑ i ∈ range (2 ^ k),
          (if aeval (x ^ (2 * i + 1)) (patternPolyG (2 ^ k) ab.1 ab.2) = 0 then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ ab ∈ nzPats k r, (rootIdx k x (patternPolyG (2 ^ k) ab.1 ab.2)).card := by
        refine Finset.sum_congr rfl (fun ab _ => ?_)
        rw [rootIdx, Finset.card_filter]

/-- Per-pattern bound: a nonzero pattern polynomial accounts for at most `d·2^k/(c·s)`
(prime, root) incidences over a family of odd primes `≥ 2^s`, whenever `(2r)^c ≤ 2^d`. -/
theorem pattern_incidences_le {k r s c d : ℕ} (hcd : (2 * r) ^ c ≤ 2 ^ d)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 ^ s ≤ p ∧ p ≠ 2)
    (ζ : (p : ℕ) → ZMod p) (hζ : ∀ p ∈ P, ζ p ^ (2 ^ k) = -1)
    {ab : (Fin r → ℕ) × (Fin r → ℕ)} (hab : ab ∈ pats k r)
    (hne : patternPolyG (2 ^ k) ab.1 ab.2 ≠ 0) :
    c * s * ∑ p ∈ P, (rootIdx k (ζ p) (patternPolyG (2 ^ k) ab.1 ab.2)).card ≤ d * 2 ^ k := by
  set g : ℤ[X] := patternPolyG (2 ^ k) ab.1 ab.2 with hg
  rw [pats, Finset.mem_product] at hab
  obtain ⟨ha, hb⟩ := hab
  rw [expTuples, Fintype.mem_piFinset] at ha hb
  have hdeg : g.natDegree < 2 ^ k :=
    patternPolyG_natDegree_lt (by positivity) (fun i => mem_range.mp (ha i))
      (fun i => mem_range.mp (hb i))
  have hN0 : patternResultant (2 ^ k) g ≠ 0 := patternResultant_ne_zero hne hdeg
  have hNB : (patternResultant (2 ^ k) g).natAbs ≤ (2 * r) ^ (2 ^ k) :=
    (patternResultant_natAbs_le_pow hdeg).trans
      (Nat.pow_le_pow_left (coeffMass_patternPolyG_le (2 ^ k) ab.1 ab.2) _)
  have h := two_pow_incidences_le (s := s) (B := 2 * r) g hN0 hNB P hP ζ hζ
    (fun p => rootIdx k (ζ p) g) (fun p _ => rootIdx_subset k (ζ p) g)
    (fun p _ i hi => aeval_eq_zero_of_mem_rootIdx hi)
  set S : ℕ := ∑ p ∈ P, (rootIdx k (ζ p) g).card with hS
  have hpow : 2 ^ (c * s * S) ≤ 2 ^ (d * 2 ^ k) := by
    calc 2 ^ (c * s * S) = (2 ^ (s * S)) ^ c := by rw [← pow_mul]; congr 1; ring
      _ ≤ ((2 * r) ^ (2 ^ k)) ^ c := Nat.pow_le_pow_left h c
      _ = ((2 * r) ^ c) ^ (2 ^ k) := by rw [← pow_mul, ← pow_mul, mul_comm (2 ^ k) c]
      _ ≤ (2 ^ d) ^ (2 ^ k) := Nat.pow_le_pow_left hcd _
      _ = 2 ^ (d * 2 ^ k) := by rw [← pow_mul]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow

/-- **THE SHARP AVERAGED LEDGER.**  Let `n = 2·2^k`.  For every finite set `P` of odd primes
`p ≥ 2^s`, each with a chosen `ζ p ∈ ZMod p`, `(ζ p)^(2^k) = -1`, and every `(c, d)` with
`(2r)^c ≤ 2^d`:

    c · s · ∑_{p ∈ P} excAt k r (ζ p)  ≤  d · n^r · n^r. -/
theorem sum_excAt_le {k r s c d : ℕ} (hcd : (2 * r) ^ c ≤ 2 ^ d)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 ^ s ≤ p ∧ p ≠ 2)
    (ζ : (p : ℕ) → ZMod p) (hζ : ∀ p ∈ P, ζ p ^ (2 ^ k) = -1) :
    c * s * ∑ p ∈ P, excAt k r (ζ p) ≤ d * ((2 * 2 ^ k) ^ r * (2 * 2 ^ k) ^ r) := by
  have hm0 : 0 < 2 ^ k := by positivity
  -- `2^k · excAt` as a double count over (root index, pattern)
  have hcount : ∀ p ∈ P, 2 ^ k * excAt k r (ζ p)
      = ∑ ab ∈ nzPats k r, (rootIdx k (ζ p) (patternPolyG (2 ^ k) ab.1 ab.2)).card := by
    intro p hpP
    have : Fact p.Prime := ⟨(hP p hpP).1⟩
    have hp2 := (hP p hpP).2.2
    rw [← sum_excAt_pow_odd k r (ζ p),
      Finset.sum_congr rfl (fun i _ => excAt_pow_odd hp2 (hζ p hpP) r i),
      Finset.sum_const, card_range, smul_eq_mul]
  have key : 2 ^ k * (c * s * ∑ p ∈ P, excAt k r (ζ p))
      ≤ 2 ^ k * (d * ((2 * 2 ^ k) ^ r * (2 * 2 ^ k) ^ r)) := by
    calc 2 ^ k * (c * s * ∑ p ∈ P, excAt k r (ζ p))
        = c * s * ∑ p ∈ P, 2 ^ k * excAt k r (ζ p) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          ring
      _ = c * s * ∑ p ∈ P, ∑ ab ∈ nzPats k r,
            (rootIdx k (ζ p) (patternPolyG (2 ^ k) ab.1 ab.2)).card := by
          rw [Finset.sum_congr rfl hcount]
      _ = ∑ ab ∈ nzPats k r, c * s * ∑ p ∈ P,
            (rootIdx k (ζ p) (patternPolyG (2 ^ k) ab.1 ab.2)).card := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _ab ∈ nzPats k r, d * 2 ^ k := by
          refine Finset.sum_le_sum (fun ab hab => ?_)
          have hmem := Finset.mem_filter.mp hab
          exact pattern_incidences_le hcd P hP ζ hζ hmem.1 hmem.2
      _ = (nzPats k r).card * (d * 2 ^ k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((2 * 2 ^ k) ^ r * (2 * 2 ^ k) ^ r) * (d * 2 ^ k) :=
          Nat.mul_le_mul_right _ (nzPats_card_le k r)
      _ = 2 ^ k * (d * ((2 * 2 ^ k) ^ r * (2 * 2 ^ k) ^ r)) := by ring
  exact Nat.le_of_mul_le_mul_left key hm0

/-- **The Markov form.**  The primes of the family whose depth-`r` excess reaches `T` satisfy
`c · s · T · #{p ∈ P : T ≤ excAt k r (ζ p)} ≤ d · n^r · n^r`. -/
theorem badPrime_card_le {k r s c d : ℕ} (hcd : (2 * r) ^ c ≤ 2 ^ d)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 ^ s ≤ p ∧ p ≠ 2)
    (ζ : (p : ℕ) → ZMod p) (hζ : ∀ p ∈ P, ζ p ^ (2 ^ k) = -1) (T : ℕ) :
    c * s * (T * (P.filter (fun p => T ≤ excAt k r (ζ p))).card)
      ≤ d * ((2 * 2 ^ k) ^ r * (2 * 2 ^ k) ^ r) := by
  have hsum := sum_excAt_le (r := r) hcd P hP ζ hζ
  have hmarkov : T * (P.filter (fun p => T ≤ excAt k r (ζ p))).card
      ≤ ∑ p ∈ P, excAt k r (ζ p) := by
    calc T * (P.filter (fun p => T ≤ excAt k r (ζ p))).card
        = ∑ _p ∈ P.filter (fun p => T ≤ excAt k r (ζ p)), T := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ P.filter (fun p => T ≤ excAt k r (ζ p)), excAt k r (ζ p) :=
          Finset.sum_le_sum (fun p hp => (Finset.mem_filter.mp hp).2)
      _ ≤ ∑ p ∈ P, excAt k r (ζ p) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact (Nat.mul_le_mul_left _ hmarkov).trans hsum

-- Axiom audit (expected: [propext, Classical.choice, Quot.sound], no sorryAx)
#print axioms coeffMass_patternPolyG_le
#print axioms two_pow_incidences_le
#print axioms excAt_pow_odd
#print axioms rEnergy_eq_trivial_add_excAt
#print axioms sum_excAt_le
#print axioms badPrime_card_le

end ArkLib.ProximityGap.Frontier.S16L20SharpAveragedLedger
