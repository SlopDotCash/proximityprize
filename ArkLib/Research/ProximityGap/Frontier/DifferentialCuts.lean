/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Ring

/-!
# Derivatives detecting non-invariant components

At a component of generic length m, one uses the containment of the m-th
power of its prime in the defining ideal after localization. We allow clearing
a separate denominator outside the prime for each element. The length bound is an input.
An infinite coefficient field allows one simultaneous cut.
-/

namespace ProximityGap.DifferentialCuts

variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
  (D : Derivation k R R)

/-- The leading term survives differentiation of a multiple of a power.
This form allows a multiplier clearing denominators at a prime. -/
theorem iterate_pow_mul (m : ℕ) (y z : R) :
    y ∣ D^[m] (y ^ m * z) - (m.factorial : R) * D y ^ m * z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have step : D (y ^ (m + 1) * z) = y ^ m * (((m : R) + 1) * D y * z + y * D z) := by
      rw [D.leibniz, D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
      ring
    obtain ⟨w, hw⟩ := ih (((m : R) + 1) * D y * z + y * D z)
    refine ⟨w + (m.factorial : R) * D y ^ m * D z, ?_⟩
    rw [Function.iterate_succ_apply, step, sub_eq_iff_eq_add.mp hw, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_succ]
    ring

/-- The m-th derivative of y^m modulo y. -/
theorem iterate_pow (m : ℕ) (y : R) :
    y ∣ D^[m] (y ^ m) - (m.factorial : R) * D y ^ m := by
  simpa using iterate_pow_mul D m y 1

variable {P J : Ideal R} {m : ℕ}

/-- In a Noetherian local ring every strict step of the maximal-ideal
filtration costs at least one unit of quotient length. Nakayama prevents a
stationary step before the filtration reaches zero in the quotient. -/
theorem pow_le_of_length [IsLocalRing R] [IsNoetherianRing R]
    (hlen : Module.length R (R ⧸ J) ≤ m) : IsLocalRing.maximalIdeal R ^ m ≤ J := by
  let M := IsLocalRing.maximalIdeal R
  rw [Module.length_quotient] at hlen
  by_contra h
  have count (n : ℕ) (hn : n ≤ m + 1) : (n : ℕ∞) ≤ Order.coheight (J ⊔ M ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hprev := ih ((Nat.le_succ n).trans hn)
      have hlt : J ⊔ M ^ (n + 1) < J ⊔ M ^ n := by
        refine lt_of_le_not_ge (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ n)) J) ?_
        intro he
        apply h
        refine (Ideal.pow_le_pow_right (Nat.le_of_succ_le_succ hn)).trans ?_
        apply Submodule.le_of_le_smul_of_le_jacobson_bot (M ^ n).fg_of_isNoetherianRing
          (IsLocalRing.maximalIdeal_le_jacobson ⊥)
        rw [Ideal.smul_eq_mul, ← pow_succ' M]
        exact le_sup_right.trans he
      rw [Nat.cast_succ]
      exact (add_le_add_left hprev 1).trans (Order.coheight_add_one_le hlt)
  have bad := (count (m + 1) le_rfl).trans ((Order.coheight_anti le_sup_left).trans hlen)
  exact Nat.not_succ_le_self m (ENat.natCast_le_natCast.mp bad)

/-- Translate a local quotient length bound into the cleared-power condition
used by the derivative cut, without extending the derivation itself. -/
theorem cleared_pow_of_length (A : Type*) [CommRing A] [Algebra R A] [P.IsPrime]
    [IsLocalization.AtPrime A P] [IsLocalRing A] [IsNoetherianRing A]
    (hlen : Module.length A (A ⧸ J.map (algebraMap R A)) ≤ m) :
    ∀ y ∈ P, ∃ z ∉ P, y ^ m * z ∈ J := by
  intro y hy
  have hy' := (IsLocalization.AtPrime.to_map_mem_maximal_iff A P y).mpr hy
  have hmem : algebraMap R A (y ^ m) ∈ J.map (algebraMap R A) := by
    rw [map_pow]
    exact pow_le_of_length hlen (Ideal.pow_mem_pow hy' m)
  obtain ⟨z, hz, hzy⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A J (y ^ m)).mp hmem
  exact ⟨z, hz, by rw [mul_comm]; exact hzy⟩

/-- Detect membership of the first derivative in a prime using one multiple
of the m-th power. Only the residue of the factorial must be nonzero. -/
theorem mem_of_iterate_pow_mul (hP : P.IsPrime) (hf : (m.factorial : R) ∉ P)
    {y z : R} (hy : y ∈ P) (hz : z ∉ P) (h : D^[m] (y ^ m * z) ∈ P) : D y ∈ P := by
  have hd := P.mem_of_dvd (iterate_pow_mul D m y z) hy
  have ht := P.sub_mem h hd
  rw [sub_sub_cancel] at ht
  exact hP.mem_of_pow_mem m ((hP.mem_or_mem ((hP.mem_or_mem ht).resolve_right hz)).resolve_left hf)

/-- A stable thickening forces stability of its underlying prime when the
factorial of the power exponent is invertible. -/
theorem stable_of_pow_le (hP : P.IsPrime) (hf : IsUnit (m.factorial : R))
    (hpow : P ^ m ≤ J) (hle : J ≤ P) (hD : ∀ x ∈ J, D x ∈ J) :
    ∀ y ∈ P, D y ∈ P := by
  intro y hy
  have ha : (m.factorial : R) ∉ P := fun h => hP.ne_top (P.eq_top_of_isUnit_mem h hf)
  apply mem_of_iterate_pow_mul D hP ha hy hP.one_notMem
  rw [mul_one]
  apply hle
  have hit : y ^ m ∈ J := hpow (Ideal.pow_mem_pow hy m)
  have hmap : Set.MapsTo D J J := fun {x} hx => hD x hx
  exact hmap.iterate m hit

private theorem mul_mem_iterates (n : ℕ) (a b : R)
    (hb : ∀ i ≤ n, D^[i] b ∈ P) : D^[n] (a * b) ∈ P := by
  induction n generalizing a b with
  | zero => exact P.mul_mem_left a (hb 0 le_rfl)
  | succ n ih =>
    rw [Function.iterate_succ_apply, D.leibniz, smul_eq_mul, smul_eq_mul, iterate_map_add,
      mul_comm b]
    apply P.add_mem
    · apply ih
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact hb (i + 1) (Nat.succ_le_succ hi)
    · exact ih _ _ (fun i hi => hb i (Nat.le_succ_of_le hi))

/-- Vanishing through order m on the generators propagates to their ideal. -/
theorem iterate_mem_of_mem_span {S : Set R} (hall : ∀ g ∈ S, ∀ i ≤ m, D^[i] g ∈ P)
    {x : R} (hx : x ∈ Ideal.span S) : ∀ i ≤ m, D^[i] x ∈ P := by
  let Q : Ideal R :=
    { carrier := {a | ∀ i ≤ m, D^[i] a ∈ P}
      zero_mem' := fun i _ => by rw [iterate_map_zero]; exact P.zero_mem
      add_mem' := fun {a b} ha hb i hi => by
        rw [iterate_map_add]
        exact P.add_mem (ha i hi) (hb i hi)
      smul_mem' := fun a b hb i hi =>
        mul_mem_iterates D i a b (fun j hj => hb j (hj.trans hi)) }
  have hle : Ideal.span S ≤ Q := Ideal.span_le.mpr (fun {a} ha => hall a ha)
  exact hle hx

/-- A non-invariant component admits a proper cut by a positive derivative
of a defining equation. The power condition is stated after clearing
denominators, so the power only needs to lie in the ideal locally. -/
theorem exists_cut {S : Set R} (hP : P.IsPrime) (hf : (m.factorial : R) ∉ P)
    (hS : S ⊆ P) (hpow : ∀ y ∈ P, ∃ z ∉ P, y ^ m * z ∈ Ideal.span S)
    (hne : ¬ ∀ y ∈ P, D y ∈ P) :
    ∃ g ∈ S, ∃ i : ℕ, 0 < i ∧ i ≤ m ∧ D^[i] g ∉ P := by
  by_contra h
  apply hne
  intro y hy
  obtain ⟨z, hz, hm⟩ := hpow y hy
  apply mem_of_iterate_pow_mul D hP hf hy hz
  refine iterate_mem_of_mem_span D (m := m) ?_ hm m le_rfl
  intro g hg i hi
  cases i with
  | zero => exact hS hg
  | succ j => exact by_contradiction fun hn => h ⟨g, hg, j + 1, Nat.succ_pos j, hi, hn⟩

/-- Over an infinite coefficient field one linear combination of the extra
equation and the candidate derivatives avoids all remaining primes. The
coefficient field need not be the base ring of the derivation. -/
theorem simultaneous_cut (K : Type*) [Field K] [Infinite K] [Algebra K R]
    {ι : Type*} [Finite ι] (p : ι → Ideal R) (S : Set R) (N : R) (B : ℕ)
    (h : ∀ j, N ∉ p j ∨ (¬ ∀ y ∈ p j, D y ∈ p j))
    (hp : ∀ j, (p j).IsPrime) (hs : ∀ j, S ⊆ p j)
    (hb : ∀ j, ∃ n ≤ B, (n.factorial : R) ∉ p j ∧
      ∀ y ∈ p j, ∃ z ∉ p j, y ^ n * z ∈ Ideal.span S) :
    ∃ f ∈ Submodule.span K (insert N {a | ∃ g ∈ S, ∃ i : ℕ, 0 < i ∧ i ≤ B ∧ D^[i] g = a}),
      ∀ j, f ∉ p j := by
  let W := Submodule.span K (insert N {a | ∃ g ∈ S, ∃ i : ℕ, 0 < i ∧ i ≤ B ∧ D^[i] g = a})
  let U (j : ι) := ((p j).restrictScalars K).comap W.subtype
  have proper (j : ι) : U j ≠ ⊤ := by
    intro heq
    have hall (a : R) (ha : a ∈ W) : a ∈ p j := by
      change (⟨a, ha⟩ : W) ∈ U j
      rw [heq]
      exact Submodule.mem_top
    rcases h j with hn | hd
    · exact hn (hall N (Submodule.subset_span (Set.mem_insert N _)))
    obtain ⟨n, hn, hf, hm⟩ := hb j
    obtain ⟨g, hg, i, hi, hi', hc⟩ := exists_cut D (hp j) hf (hs j) hm hd
    exact hc (hall _ (Submodule.subset_span (Or.inr ⟨g, hg, i, hi, hi'.trans hn, rfl⟩)))
  obtain ⟨f, hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U proper
  exact ⟨f, f.property, hf⟩

#print axioms cleared_pow_of_length
#print axioms pow_le_of_length
#print axioms simultaneous_cut
#print axioms iterate_pow
#print axioms stable_of_pow_le
#print axioms exists_cut

end ProximityGap.DifferentialCuts
