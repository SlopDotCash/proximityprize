/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CoarseJetDegree
import ArkLib.Research.ProximityGap.Frontier.ContactDivision
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Primary contact division from a factored equation

We recover each local order from the polynomial coefficients of the forward
chart. The chart is injective on its finite range of jet slots. Along a
qualifying trajectory we can also certify nonvanishing directly, without
a slot restriction. Coarse degree additivity supplies both support bounds.
-/

noncomputable section
namespace ProximityGap.PrimaryDivision
open MvPolynomial Finset MixedJetDescent ContactDivision SaturatedContact

section Chart
variable {R : Type*} [CommRing R] {K : Type*} [Field K]

private def undo (φ : MvPolynomial ℕ R →+* K) (t y : R) : ℕ → K
  | 0 => (φ (X 0) - φ (C y)) / φ (C t)
  | i + 1 => (φ (X (i + 1)) - undo φ t y i) / φ (C t)

private theorem recover (φ : MvPolynomial ℕ R →+* K) {t y : R} (ht : φ (C t) ≠ 0)
    {d : ℕ} {Q : MvPolynomial ℕ R} (slots : ∀ i ∈ Q.vars, i ≤ d) :
    eval₂Hom (φ.comp C) (undo φ t y) (chart d t y Q) = φ Q := by
  let ψ := eval₂Hom (φ.comp C) (undo φ t y)
  have e : eval₂Hom (φ.comp C) (fun i => φ (X i)) = φ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  have c : ψ.comp C = φ.comp C := by ext z; simp [ψ]
  change ψ (eval₂Hom C (slot d t y) Q) = _
  rw [map_eval₂Hom, c]
  conv_rhs => rw [← e]
  refine eval₂Hom_congr' rfl ?_ rfl
  intro i hi _
  have le := slots i hi
  cases i with
  | zero => simp [ψ, slot, undo, mul_div_cancel₀ _ ht]
  | succ j =>
    have lt : j < d := le
    simp [ψ, slot, lt, undo, mul_div_cancel₀ _ ht]

/-- The triangular substitution loses no information on polynomials using
only slots zero through d. It sets higher slots to zero. -/
theorem chart_injOn [IsDomain R] (d : ℕ) {t : R} (ht : t ≠ 0) (y : R) :
    Set.InjOn (chart d t y) {Q | ∀ i ∈ Q.vars, i ≤ d} := by
  let φ := algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R))
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  have hn : φ (C t) ≠ 0 := by
    rw [map_ne_zero_iff _ inj]
    exact C_ne_zero.mpr ht
  intro P hp Q hq eq
  apply inj
  rw [← recover φ (y := y) hn hp, ← recover φ (y := y) hn hq, eq]

end Chart

variable {F : Type*} [Field F] {x : F}
local notation "Eqn" => MvPolynomial ℕ (Polynomial F)
local notation "T" x:max => (Polynomial.X - Polynomial.C x)

/-- A single nonzero coefficient bounds the order of divisibility by the
local parameter. In particular the actual order always has a residual factor
which is not divisible by that parameter. -/
theorem exact_order (x : F) {U : Eqn} (nz : U ≠ 0) :
    ExactOrder (C (T x)) U (multiplicity (C (T x)) U) := by
  obtain ⟨b, hb⟩ := support_nonempty.mpr nz
  have nonzero := mem_support_iff.mp hb
  have finite : FiniteMultiplicity (C (T x)) U := by
    refine ⟨(U.coeff b).rootMultiplicity x, ?_⟩
    rw [← map_pow, C_dvd_iff_dvd_coeff]
    intro h
    exact (Nat.not_succ_le_self _) ((Polynomial.le_rootMultiplicity_iff nonzero).mpr (h b))
  exact finite.exists_eq_pow_mul_and_not_dvd

variable {d D m h L : ℕ} {E : Finset F} {p : Polynomial F} {y : F → F}

/-- Exact order for a nonzero factor supported on the active slots, even at
a site where no trajectory is specified. -/
theorem factor_order (x z : F) {H : Eqn} (nz : H ≠ 0)
    (slots : ∀ i ∈ H.vars, i ≤ d) :
    let U := chart d (T x) (Polynomial.C z) H
    ExactOrder (C (T x)) U (multiplicity (C (T x)) U) := by
  apply exact_order
  intro he
  apply nz
  apply chart_injOn d (Polynomial.X_sub_C_ne_zero x) (Polynomial.C z) slots
    (show ∀ i ∈ (0 : Eqn).vars, i ≤ d by simp)
  rw [he, map_zero]

/-- At a hit we need no support restriction. If the chart vanished, its
evaluation and its final partial would both vanish by the chain rule. -/
theorem regular_chart_ne {H : Eqn} (agree : p.eval x = y x)
    (regular : eval (jets d p) H = 0 → partials d p H d ≠ 0) :
    chart d (T x) (Polynomial.C (y x)) H ≠ 0 := by
  intro hz
  have all (n : ℕ) := specialize (H := H) (d := d) (m := n) agree (by rw [hz]; exact dvd_zero _)
  have ev : eval (jets d p) H = 0 := by
    by_contra ne
    exact (Nat.not_succ_le_self _) ((Polynomial.le_rootMultiplicity_iff ne).mpr
      (all ((eval (jets d p) H).rootMultiplicity x + 1)).1)
  have := (all ((partials d p H d).rootMultiplicity x + 2)).2.bound (regular ev)
  omega

/-- The fixed factored primary equation gives all mixed vanishing on each
qualifying trajectory. There are no local-order or reduced-support inputs. -/
theorem primary {ι : Type*} (s : Finset ι) (H : ι → Eqn) (e : ι → ℕ) (R : Eqn)
    (support : Below D L ((∏ i ∈ s, H i ^ e i) * R))
    (contact : ∀ x ∈ E, C ((T x) ^ m) ∣ chart d (T x) (Polynomial.C (y x))
      ((∏ i ∈ s, H i ^ e i) * R))
    (cutoff : L + h * (E.card - D) ≤ m * E.card)
    (agrees : ∀ x ∈ E, p.eval x = y x) (hp : p.natDegree ≤ D)
    (solved : ∀ i ∈ s, eval (jets d p) (H i) = 0 → partials d p (H i) d ≠ 0 ∧
      LinearMap.ker (variation (partials d p (H i)) d (D + 1)) ≠ ⊥)
    (l : List ℕ) (valid : Valid d l) (len : l.length ≤ h) :
    eval (jets d p) (mixed l R) = 0 := by
  have nz (i) (hi : i ∈ s) : H i ≠ 0 := by
    intro z
    have hn := (solved i hi (by rw [z, map_zero])).1
    simp [partials, z] at hn
  obtain ⟨reduced, factors⟩ := CoarseJetDegree.quotient_product e nz support
  let G := fun i x => multiplicity (C (T x))
    (chart d (T x) (Polynomial.C (y x)) (H i))
  refine simultaneous s H e (fun i => CoarseJetDegree.degree D (H i)) G R
    reduced factors ?_ contact cutoff agrees hp solved l valid len
  intro i hi x hx
  exact exact_order x (regular_chart_ne (agrees x hx) (fun eq => (solved i hi eq).1))

/-- Finite-jet version with the original coefficient cutoff and backward
Taylor contact. After division the translated support over any allowed
coefficient field begins in total degree at least h+1. -/
theorem translated {ι K : Type*} [Field K] (θ : Polynomial F →+* K)
    (s : Finset ι) (H : ι → Eqn) (e : ι → ℕ)
    (Q R : MvPolynomial (Fin (d + 1)) (Polynomial F))
    (factorization : rename Fin.val Q = (∏ i ∈ s, H i ^ e i) * rename Fin.val R)
    (support : ∀ b ∈ Q.support, (Q.coeff b).natDegree + (∑ i, b i) * D < L)
    (contact : ∀ x ∈ E, C ((T x) ^ m) ∣ taylorChart d (T x) (Polynomial.C (y x))
      (rename Fin.val Q))
    (cutoff : L + h * (E.card - D) ≤ m * E.card)
    (agrees : ∀ x ∈ E, p.eval x = y x) (hp : p.natDegree ≤ D)
    (solved : ∀ i ∈ s, eval (jets d p) (H i) = 0 → partials d p (H i) d ≠ 0 ∧
      LinearMap.ker (variation (partials d p (H i)) d (D + 1)) ≠ ⊥)
    (char : ∀ t : ℕ, 0 < t → t ≤ h → (t : K) ≠ 0) :
    ∀ b ∈ (bind₁ (fun i => X i + C (jetPoint d θ p i)) (MvPolynomial.map θ R)).support,
      h + 1 ≤ ∑ i, b i := by
  have sup := Below.of_support support
  rw [factorization] at sup contact
  have mixed_zero := primary s H e (rename Fin.val R) sup
    (fun x hx => contact_of_taylor (contact x hx)) cutoff agrees hp solved
  intro b hb
  by_contra! low
  have hz := translate_coeff_vanish θ (jets d p) R char mixed_zero b (by omega)
  have eq : jetPoint d θ p = fun i : Fin (d + 1) => θ (jets d p i.val) := by
    funext i
    simp [jetPoint, jets, Nat.le_of_lt_succ i.isLt]
  rw [eq] at hb
  exact mem_support_iff.mp hb hz

#print axioms chart_injOn
#print axioms factor_order
#print axioms primary
#print axioms translated
end ProximityGap.PrimaryDivision
