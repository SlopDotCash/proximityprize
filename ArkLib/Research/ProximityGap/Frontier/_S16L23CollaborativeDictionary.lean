/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ProjectedMcaSupports
import Mathlib.LinearAlgebra.Lagrange

/-! # Collaborative decoding of interleaved Reed–Solomon codes against the MCA event

Swarm 2026-12-16, lane 23 (suggestion S5 of the no-go map).

`KeySol D d u Λ` is the Welch–Berlekamp / Bleichenbacher–Kiayias–Yung form of the key equation
of one received row `u`: `Λ(αᵢ) uᵢ = N(αᵢ)` at every site, with a numerator of degree `< d`.
The *collaborative* (interleaved) decoder of a pair `(u₀, u₁)` solves the two key equations with
one common `Λ`; the single-row decoder of the fold `u₀ + z u₁` solves one.

What is proved here (all unconditional):

* `explained_iff_keySol`: a row has a codeword of `ReedSolomon.code D k` on `S` iff the locator of
  the complement of `S` solves its key equation with numerator degree `< k + |Sᶜ|`.
* `mcaEvent_iff_fold_not_joint`: the in-tree `mcaEvent` holds at `z` iff some *split* locator
  solves the key equation of the fold but does not solve the stacked two-row system.  The two
  conditions live on the same linear system; they are different conditions on it.
* `keySol_cross`: if `d + e ≤ n` then any two solutions of degree `≤ e` of one key equation
  define the same rational function `N / Λ`.  With `d = k + e` this is `2e ≤ n - k`: the
  guaranteed radius, at which neither decoder can be ambiguous.
* `direction_of_solution`, `solution_of_direction`, `second_solution_ne_zero`: for a burst error
  pair supported on `E`, the stacked system has a solution that is not a multiple of the locator
  of `E` iff the column directions of the error follow a pair of polynomials `(g₀, g₁)` of degree
  `< κ` (where `κ = 2|E| - (n - k)` when the numerator bound is `k + |E|`), i.e. iff
  `e₀ g₁ = e₁ g₀` on `E`.  This is the failure locus of the two-row syndrome decoder.

What is *not* proved: no bound on the number of bad scalars beyond the guaranteed radius, and no
statement about any prize threshold.  Failure-probability bounds of the decoding literature are
averages over the error values and do not appear here.
-/

set_option autoImplicit false

namespace ProximityGap.S16L23Collaborative
open Polynomial Finset
open ProximityGap.ProjectedMcaSupports
open scoped NNReal

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]

/-- The error locator of a set of sites. -/
noncomputable def locator (D : I ↪ F) (E : Finset I) : F[X] := ∏ i ∈ E, (X - C (D i))

omit [Fintype I] [DecidableEq I] in
theorem locator_monic (D : I ↪ F) (E : Finset I) : (locator D E).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (D i)

omit [Fintype I] [DecidableEq I] in
theorem locator_natDegree (D : I ↪ F) (E : Finset I) : (locator D E).natDegree = E.card := by
  unfold locator
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (D i)]
  simp

omit [Fintype I] [DecidableEq I] in
theorem locator_eval (D : I ↪ F) (E : Finset I) (i : I) :
    (locator D E).eval (D i) = 0 ↔ i ∈ E := by
  unfold locator
  rw [eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    have : D i = D j := by simpa [sub_eq_zero] using h
    rwa [D.injective this]
  · intro hi
    exact ⟨i, hi, by simp⟩

omit [Fintype I] [DecidableEq I] in
theorem locator_dvd (D : I ↪ F) (E : Finset I) (N : F[X])
    (h : ∀ i ∈ E, N.eval (D i) = 0) : locator D E ∣ N := by
  unfold locator
  apply Finset.prod_dvd_of_coprime
  · exact (pairwise_coprime_X_sub_C D.injective).set_pairwise _
  · intro i hi
    exact dvd_iff_isRoot.mpr (h i hi)

omit [Fintype I] [DecidableEq I] in
theorem degree_locator_mul_lt (D : I ↪ F) (E : Finset I) (p : F[X]) (m : ℕ) :
    (locator D E * p).degree < ((E.card + m : ℕ) : WithBot ℕ) ↔ p.degree < (m : WithBot ℕ) := by
  by_cases hp : p = 0
  · simp [hp]
  · have hL := (locator_monic D E).ne_zero
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hL hp), natDegree_mul hL hp, locator_natDegree,
      ← natDegree_lt_iff_degree_lt hp]
    omega

/-- `Λ` solves the key equation of the row `u` with a numerator of degree below `d`. -/
def KeySol (D : I ↪ F) (d : ℕ) (u : I → F) (Λ : F[X]) : Prop :=
  ∃ N : F[X], N.degree < (d : WithBot ℕ) ∧ ∀ i, Λ.eval (D i) * u i = N.eval (D i)

omit [Fintype I] [DecidableEq I] in
theorem KeySol.add {D : I ↪ F} {d : ℕ} {u u' : I → F} {Λ : F[X]}
    (h : KeySol D d u Λ) (h' : KeySol D d u' Λ) : KeySol D d (u + u') Λ := by
  obtain ⟨N, hN, hu⟩ := h
  obtain ⟨N', hN', hu'⟩ := h'
  refine ⟨N + N', (degree_add_le _ _).trans_lt (max_lt hN hN'), fun i => ?_⟩
  simp only [Pi.add_apply, eval_add, mul_add, hu i, hu' i]

omit [Fintype I] [DecidableEq I] in
theorem KeySol.smul {D : I ↪ F} {d : ℕ} {u : I → F} {Λ : F[X]} (c : F)
    (h : KeySol D d u Λ) : KeySol D d (c • u) Λ := by
  obtain ⟨N, hN, hu⟩ := h
  refine ⟨c • N, (degree_smul_le c N).trans_lt hN, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, eval_smul, ← hu i]
  ring

omit [Fintype I] [DecidableEq I] in
/-- The stacked two-row system and the system "fold plus direction row" have the same
solutions, for every scalar. -/
theorem joint_iff_fold_and_direction (D : I ↪ F) (d : ℕ) (u0 u1 : I → F) (Λ : F[X]) (z : F) :
    (KeySol D d u0 Λ ∧ KeySol D d u1 Λ) ↔
      (KeySol D d (u0 + z • u1) Λ ∧ KeySol D d u1 Λ) := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0.add (h1.smul z), h1⟩
  · rintro ⟨hf, h1⟩
    have hu : u0 = (u0 + z • u1) + (-z) • u1 := by
      ext i
      simp
    refine ⟨?_, h1⟩
    rw [hu]
    exact hf.add (h1.smul (-z))

/-- A row has a codeword on `S` iff the locator of the complement solves its key equation. -/
theorem explained_iff_keySol (D : I ↪ F) (k : ℕ) (S : Finset I) (u : I → F) :
    u ∈ explained (ReedSolomon.code D k) S ↔ KeySol D (k + Sᶜ.card) u (locator D Sᶜ) := by
  constructor
  · rintro ⟨c, hc, hcu⟩
    obtain ⟨p, hp, hpe⟩ := ReedSolomon.mem_code_iff_eval.mp hc
    refine ⟨locator D Sᶜ * p, ?_, fun i => ?_⟩
    · rw [add_comm k, degree_locator_mul_lt]
      exact hp
    · rw [eval_mul]
      by_cases hi : i ∈ S
      · rw [hpe i, hcu i hi]
      · rw [(locator_eval D Sᶜ i).mpr (mem_compl.mpr hi), zero_mul, zero_mul]
  · rintro ⟨N, hN, hu⟩
    have hdvd : locator D Sᶜ ∣ N := locator_dvd D Sᶜ N fun i hi => by
      rw [← hu i, (locator_eval D Sᶜ i).mpr hi, zero_mul]
    obtain ⟨p, rfl⟩ := hdvd
    rw [add_comm k, degree_locator_mul_lt] at hN
    refine ⟨fun i => p.eval (D i),
      ReedSolomon.mem_code_iff_eval.mpr ⟨p, hN, fun _ => rfl⟩, fun i hi => ?_⟩
    have hne : (locator D Sᶜ).eval (D i) ≠ 0 := fun h0 =>
      (mem_compl.mp ((locator_eval D Sᶜ i).mp h0)) hi
    have h := hu i
    rw [eval_mul] at h
    exact (mul_left_cancel₀ hne h).symm

/-- **The dictionary.** A scalar is MCA-bad iff a split locator solves the key equation of the
fold and does not solve the stacked (collaborative) pair of key equations. -/
theorem mcaEvent_iff_fold_not_joint (D : I ↪ F) (k : ℕ) (δ : ℝ≥0) (u0 u1 : I → F) (z : F) :
    mcaEvent (F := F) (ReedSolomon.code D k : Set (I → F)) δ u0 u1 z ↔
      ∃ S : Finset I, (1 - δ) * (Fintype.card I : ℝ≥0) ≤ (S.card : ℝ≥0) ∧
        KeySol D (k + Sᶜ.card) (u0 + z • u1) (locator D Sᶜ) ∧
        ¬ (KeySol D (k + Sᶜ.card) u0 (locator D Sᶜ) ∧
            KeySol D (k + Sᶜ.card) u1 (locator D Sᶜ)) := by
  rw [← hit_iff]
  constructor
  · rintro ⟨⟨S, hS⟩, hf, hb⟩
    refine ⟨S, hS, (explained_iff_keySol D k S _).mp hf, fun h => hb ?_⟩
    exact (explained_iff_keySol D k S _).mpr h.2
  · rintro ⟨S, hS, hf, hb⟩
    refine ⟨⟨S, hS⟩, (explained_iff_keySol D k S _).mpr hf, fun h => hb ?_⟩
    exact (joint_iff_fold_and_direction D _ u0 u1 _ z).mpr
      ⟨hf, (explained_iff_keySol D k S _).mp h⟩

private theorem degree_mul_lt_add (A B : F[X]) (d e : ℕ) (hA : A.degree < (d : WithBot ℕ))
    (hB : B.degree ≤ (e : WithBot ℕ)) : (A * B).degree < ((d + e : ℕ) : WithBot ℕ) := by
  by_cases hA0 : A = 0
  · simp [hA0]
  by_cases hB0 : B = 0
  · simp [hB0]
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hA0 hB0), natDegree_mul hA0 hB0]
  have h1 := (natDegree_lt_iff_degree_lt hA0).mpr hA
  have h2 := natDegree_le_of_degree_le hB
  omega

omit [DecidableEq I] in
/-- **Guaranteed radius.** If numerator bound plus locator bound does not exceed the length,
two solutions of one key equation define the same rational function. -/
theorem keySol_cross (D : I ↪ F) (d e : ℕ) (u : I → F) (Λ Λ' N N' : F[X])
    (hΛ : Λ.degree ≤ (e : WithBot ℕ)) (hΛ' : Λ'.degree ≤ (e : WithBot ℕ))
    (hN : N.degree < (d : WithBot ℕ)) (hN' : N'.degree < (d : WithBot ℕ))
    (hde : d + e ≤ Fintype.card I)
    (h : ∀ i, Λ.eval (D i) * u i = N.eval (D i))
    (h' : ∀ i, Λ'.eval (D i) * u i = N'.eval (D i)) :
    N * Λ' = N' * Λ := by
  have hdeg : (N * Λ' - N' * Λ).degree < ((Finset.univ : Finset I).card : WithBot ℕ) := by
    refine lt_of_lt_of_le ((degree_sub_le _ _).trans_lt (max_lt
      (degree_mul_lt_add N Λ' d e hN hΛ') (degree_mul_lt_add N' Λ d e hN' hΛ))) ?_
    rw [Finset.card_univ]
    exact_mod_cast hde
  have hz : ∀ i ∈ (Finset.univ : Finset I), (N * Λ' - N' * Λ).eval (D i) = 0 := by
    intro i _
    simp only [eval_sub, eval_mul, ← h i, ← h' i]
    ring
  exact sub_eq_zero.mp
    (eq_zero_of_degree_lt_of_eval_index_eq_zero _ D.injective.injOn hdeg hz)

/-- **Failure locus, necessity.** A common solution of the two key equations of a burst error
pair supported on `E` forces the column directions to follow two polynomials of degree `< κ`. -/
theorem direction_of_solution (D : I ↪ F) (E : Finset I) (κ : ℕ) (e0 e1 : I → F)
    (h0 : ∀ i, i ∉ E → e0 i = 0) (h1 : ∀ i, i ∉ E → e1 i = 0) (Λ' : F[X])
    (hs0 : KeySol D (Eᶜ.card + κ) e0 Λ') (hs1 : KeySol D (Eᶜ.card + κ) e1 Λ') :
    ∃ g0 g1 : F[X], g0.degree < (κ : WithBot ℕ) ∧ g1.degree < (κ : WithBot ℕ) ∧
      (∀ i, Λ'.eval (D i) * e0 i = (locator D Eᶜ).eval (D i) * g0.eval (D i)) ∧
      (∀ i, Λ'.eval (D i) * e1 i = (locator D Eᶜ).eval (D i) * g1.eval (D i)) ∧
      ∀ i ∈ E, e0 i * g1.eval (D i) = e1 i * g0.eval (D i) := by
  obtain ⟨N0, hN0, hu0⟩ := hs0
  obtain ⟨N1, hN1, hu1⟩ := hs1
  have hd0 : locator D Eᶜ ∣ N0 := locator_dvd D Eᶜ N0 fun i hi => by
    rw [← hu0 i, h0 i (mem_compl.mp hi), mul_zero]
  have hd1 : locator D Eᶜ ∣ N1 := locator_dvd D Eᶜ N1 fun i hi => by
    rw [← hu1 i, h1 i (mem_compl.mp hi), mul_zero]
  obtain ⟨g0, rfl⟩ := hd0
  obtain ⟨g1, rfl⟩ := hd1
  rw [degree_locator_mul_lt] at hN0 hN1
  have e0' : ∀ i, Λ'.eval (D i) * e0 i = (locator D Eᶜ).eval (D i) * g0.eval (D i) :=
    fun i => by rw [hu0 i, eval_mul]
  have e1' : ∀ i, Λ'.eval (D i) * e1 i = (locator D Eᶜ).eval (D i) * g1.eval (D i) :=
    fun i => by rw [hu1 i, eval_mul]
  refine ⟨g0, g1, hN0, hN1, e0', e1', fun i hi => ?_⟩
  have hne : (locator D Eᶜ).eval (D i) ≠ 0 := fun hz =>
    (mem_compl.mp ((locator_eval D Eᶜ i).mp hz)) hi
  apply mul_left_cancel₀ hne
  calc (locator D Eᶜ).eval (D i) * (e0 i * g1.eval (D i))
      = e0 i * ((locator D Eᶜ).eval (D i) * g1.eval (D i)) := by ring
    _ = e0 i * (Λ'.eval (D i) * e1 i) := by rw [e1' i]
    _ = e1 i * (Λ'.eval (D i) * e0 i) := by ring
    _ = e1 i * ((locator D Eᶜ).eval (D i) * g0.eval (D i)) := by rw [e0' i]
    _ = (locator D Eᶜ).eval (D i) * (e1 i * g0.eval (D i)) := by ring

/-- **Failure locus, sufficiency.** If the column directions of a burst error pair on `E` follow
two polynomials of degree `< κ`, the stacked system has a solution of degree `< |E|`, which is
therefore not a multiple of the locator of `E` unless it is zero. -/
theorem solution_of_direction (D : I ↪ F) (E : Finset I) (κ : ℕ) (e0 e1 : I → F)
    (h0 : ∀ i, i ∉ E → e0 i = 0) (h1 : ∀ i, i ∉ E → e1 i = 0)
    (hcol : ∀ i ∈ E, e0 i ≠ 0 ∨ e1 i ≠ 0)
    (g0 g1 : F[X]) (hg0 : g0.degree < (κ : WithBot ℕ)) (hg1 : g1.degree < (κ : WithBot ℕ))
    (hdir : ∀ i ∈ E, e0 i * g1.eval (D i) = e1 i * g0.eval (D i)) :
    ∃ Λ' : F[X], Λ'.degree < (E.card : WithBot ℕ) ∧
      KeySol D (Eᶜ.card + κ) e0 Λ' ∧ KeySol D (Eᶜ.card + κ) e1 Λ' ∧
      (∀ i ∈ E, Λ'.eval (D i) * e0 i = (locator D Eᶜ).eval (D i) * g0.eval (D i)) ∧
      (∀ i ∈ E, Λ'.eval (D i) * e1 i = (locator D Eᶜ).eval (D i) * g1.eval (D i)) := by
  classical
  let ℓ : I → F := fun i =>
    if e0 i ≠ 0 then (locator D Eᶜ).eval (D i) * g0.eval (D i) / e0 i
    else (locator D Eᶜ).eval (D i) * g1.eval (D i) / e1 i
  let Λ' := Lagrange.interpolate E D ℓ
  have hev : ∀ i ∈ E, Λ'.eval (D i) = ℓ i := fun i hi =>
    Lagrange.eval_interpolate_at_node ℓ D.injective.injOn hi
  have k0 : ∀ i ∈ E, Λ'.eval (D i) * e0 i = (locator D Eᶜ).eval (D i) * g0.eval (D i) := by
    intro i hi
    rw [hev i hi]
    by_cases he : e0 i ≠ 0
    · have hℓ : ℓ i = (locator D Eᶜ).eval (D i) * g0.eval (D i) / e0 i := by simp [ℓ, he]
      rw [hℓ]
      field_simp
    · have he0 : e0 i = 0 := not_not.mp he
      have he1 : e1 i ≠ 0 := (hcol i hi).resolve_left he
      have hg : g0.eval (D i) = 0 := by
        have := hdir i hi
        rw [he0, zero_mul] at this
        exact (mul_eq_zero.mp this.symm).resolve_left he1
      rw [he0, hg, mul_zero, mul_zero]
  have k1 : ∀ i ∈ E, Λ'.eval (D i) * e1 i = (locator D Eᶜ).eval (D i) * g1.eval (D i) := by
    intro i hi
    rw [hev i hi]
    by_cases he : e0 i ≠ 0
    · have hℓ : ℓ i = (locator D Eᶜ).eval (D i) * g0.eval (D i) / e0 i := by simp [ℓ, he]
      have hd := hdir i hi
      rw [hℓ]
      field_simp
      linear_combination (-(locator D Eᶜ).eval (D i)) * hd
    · have he0 : e0 i = 0 := not_not.mp he
      have he1 : e1 i ≠ 0 := (hcol i hi).resolve_left he
      have hℓ : ℓ i = (locator D Eᶜ).eval (D i) * g1.eval (D i) / e1 i := by simp [ℓ, he0]
      rw [hℓ]
      field_simp
  refine ⟨Λ', Lagrange.degree_interpolate_lt ℓ D.injective.injOn, ?_, ?_, k0, k1⟩
  · refine ⟨locator D Eᶜ * g0, (degree_locator_mul_lt D Eᶜ g0 κ).mpr hg0, fun i => ?_⟩
    rw [eval_mul]
    by_cases hi : i ∈ E
    · exact k0 i hi
    · rw [h0 i hi, mul_zero, (locator_eval D Eᶜ i).mpr (mem_compl.mpr hi), zero_mul]
  · refine ⟨locator D Eᶜ * g1, (degree_locator_mul_lt D Eᶜ g1 κ).mpr hg1, fun i => ?_⟩
    rw [eval_mul]
    by_cases hi : i ∈ E
    · exact k1 i hi
    · rw [h1 i hi, mul_zero, (locator_eval D Eᶜ i).mpr (mem_compl.mpr hi), zero_mul]

/-- The solution produced by `solution_of_direction` is non-zero as soon as one of the two
direction polynomials is non-zero at a site of `E`; having degree `< |E|`, it is then a solution
of the stacked system that is not a multiple of the locator of `E`. -/
theorem second_solution_ne_zero (D : I ↪ F) (E : Finset I) (e0 e1 : I → F) (g0 g1 Λ' : F[X])
    (k0 : ∀ i ∈ E, Λ'.eval (D i) * e0 i = (locator D Eᶜ).eval (D i) * g0.eval (D i))
    (k1 : ∀ i ∈ E, Λ'.eval (D i) * e1 i = (locator D Eᶜ).eval (D i) * g1.eval (D i))
    (hdeg : Λ'.degree < (E.card : WithBot ℕ))
    (hg : ∃ i ∈ E, g0.eval (D i) ≠ 0 ∨ g1.eval (D i) ≠ 0) :
    Λ' ≠ 0 ∧ ¬ locator D E ∣ Λ' := by
  obtain ⟨i, hi, hgi⟩ := hg
  have hne : (locator D Eᶜ).eval (D i) ≠ 0 := fun hz =>
    (mem_compl.mp ((locator_eval D Eᶜ i).mp hz)) hi
  have hΛ : Λ'.eval (D i) ≠ 0 := by
    intro hz
    rcases hgi with h | h
    · have := k0 i hi
      rw [hz, zero_mul] at this
      exact (mul_ne_zero hne h) this.symm
    · have := k1 i hi
      rw [hz, zero_mul] at this
      exact (mul_ne_zero hne h) this.symm
  have hΛ0 : Λ' ≠ 0 := fun h => hΛ (by rw [h, eval_zero])
  refine ⟨hΛ0, fun hdvd => ?_⟩
  have hle := natDegree_le_of_dvd hdvd hΛ0
  rw [locator_natDegree] at hle
  have hlt := (natDegree_lt_iff_degree_lt hΛ0).mpr hdeg
  omega

#print axioms explained_iff_keySol
#print axioms mcaEvent_iff_fold_not_joint
#print axioms keySol_cross
#print axioms direction_of_solution
#print axioms solution_of_direction
#print axioms second_solution_ne_zero

end ProximityGap.S16L23Collaborative
