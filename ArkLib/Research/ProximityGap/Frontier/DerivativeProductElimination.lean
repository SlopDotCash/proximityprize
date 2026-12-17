/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.DerivativeProductFlow
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exact elimination on the regular two-product graph

Clear denominators in polynomial graph equations without assuming the graph
ideal is prime before the separant is inverted. The resulting saturation test
has an explicit exponent, valid over any coefficient domain.
-/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.DerivativeProductElimination
open MvPolynomial Finset

variable {R T σ : Type*} [CommRing R] [CommRing T] [Fintype σ]

/-- A polynomial numerator after multiplying by a common denominator to power d. -/
def cleared (s : R) (a : σ → R) (P : MvPolynomial σ R) (d : ℕ) : R :=
  ∑ e ∈ P.support, P.coeff e * s ^ (d - ∑ j, e j) * ∏ j, a j ^ e j

/-- Denominator clearing is a ring identity, even when s is a zero divisor.
The sole degree condition is on the actual support. -/
theorem clear_identity (φ : R →+* T) (s : R) (a : σ → R) (b : σ → T)
    (hb : ∀ j, φ s * b j = φ (a j)) (P : MvPolynomial σ R) (d : ℕ)
    (hd : ∀ e ∈ P.support, ∑ j, e j ≤ d) :
    (φ s) ^ d * eval₂ φ b P = φ (cleared s a P d) := by
  classical
  rw [eval₂_eq', cleared, map_sum, mul_sum]
  apply sum_congr rfl
  intro e he
  have hp : ∏ j, φ (a j) ^ e j = (φ s) ^ (∑ j, e j) * ∏ j, b j ^ e j := by
    simp only [← hb, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  simp only [map_mul, map_pow, map_prod]
  rw [hp, show (φ s) ^ d = (φ s) ^ (d - ∑ j, e j) * (φ s) ^ (∑ j, e j) by
    rw [← pow_add, Nat.sub_add_cancel (hd e he)]]
  ring

/-- If the variables satisfy the cleared graph equations modulo I, the same
identity holds modulo I for every polynomial. -/
theorem clear_mod_ideal (I : Ideal (MvPolynomial σ R)) (s : R) (a : σ → R)
    (h : ∀ j, C s * X j - C (a j) ∈ I)
    (P : MvPolynomial σ R) (d : ℕ) (hd : ∀ e ∈ P.support, ∑ j, e j ≤ d) :
    C s ^ d * P - C (cleared s a P d) ∈ I := by
  let q := Ideal.Quotient.mk I
  let φ := q.comp C
  have hb (j : σ) : φ s * q (X j) = φ (a j) := by
    apply sub_eq_zero.mp
    simpa [φ, q, map_sub, map_mul] using (Ideal.Quotient.eq_zero_iff_mem.mpr (h j))
  have hv : eval₂Hom φ (fun j => q (X j)) = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ]
    · intro j
      simp
  have eq := clear_identity φ s a (fun j => q (X j)) hb P d hd
  change φ s ^ d * (eval₂Hom φ (fun j => q (X j))) P = _ at eq
  rw [hv] at eq
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (C s ^ d * P - C (cleared s a P d)) = 0
  simpa [map_sub, map_mul, map_pow, φ] using sub_eq_zero.mpr eq

/-- Three actual graph equations: S R+N, B−R F, C−R K. -/
def equation (s n f k : R) : Fin 3 → MvPolynomial (Fin 3) R
  | 0 => C n + C s * X 0
  | 1 => X 1 - X 0 * C f
  | 2 => X 2 - X 0 * C k

def graphIdeal (s n f k : R) : Ideal (MvPolynomial (Fin 3) R) :=
  Ideal.span (Set.range (equation s n f k))

def numerators (n f k : R) : Fin 3 → R
  | 0 => -n
  | 1 => -n * f
  | 2 => -n * k

/-- The product equations require no division by F or K. -/
theorem cleared_variables (s n f k : R) (j : Fin 3) :
    C s * X j - C (numerators n f k j) ∈ graphIdeal s n f k := by
  have h (i : Fin 3) : equation s n f k i ∈ graphIdeal s n f k :=
    Ideal.subset_span (Set.mem_range_self i)
  fin_cases j
  · simpa [equation, numerators, sub_eq_add_neg, add_comm] using h 0
  · convert (graphIdeal s n f k).add_mem
      ((graphIdeal s n f k).mul_mem_left (C s) (h 1))
      ((graphIdeal s n f k).mul_mem_left (C f) (h 0)) using 1
    simp [equation, numerators]
    ring
  · convert (graphIdeal s n f k).add_mem
      ((graphIdeal s n f k).mul_mem_left (C s) (h 2))
      ((graphIdeal s n f k).mul_mem_left (C k) (h 0)) using 1
    simp [equation, numerators]
    ring

theorem graph_clear (s n f k : R) (P : MvPolynomial (Fin 3) R) (d : ℕ)
    (hd : ∀ e ∈ P.support, ∑ j, e j ≤ d) :
    C s ^ d * P - C (cleared s (numerators n f k) P d) ∈ graphIdeal s n f k :=
  clear_mod_ideal _ s _ (cleared_variables s n f k) P d hd

section Regular
variable {K : Type*} [Field K]

/-- Evaluation on the graph over a field containing the coefficient ring. -/
def regularEval (φ : R →+* K) (s n f k : R) : MvPolynomial (Fin 3) R →+* K :=
  eval₂Hom φ (fun j => φ (numerators n f k j) / φ s)

@[simp] lemma regularEval_C (φ : R →+* K) (s n f k r : R) :
    regularEval φ s n f k (C r) = φ r := by simp [regularEval]

lemma regularEval_equation (φ : R →+* K) (s n f k : R) (hs : φ s ≠ 0) (j : Fin 3) :
    regularEval φ s n f k (equation s n f k j) = 0 := by
  fin_cases j <;> simp [regularEval, equation, numerators] <;> field_simp <;> ring

lemma graphIdeal_le_ker (φ : R →+* K) (s n f k : R) (hs : φ s ≠ 0) :
    graphIdeal s n f k ≤ RingHom.ker (regularEval φ s n f k) := by
  rw [graphIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact regularEval_equation φ s n f k hs j

/-- Exact regular-graph test, with a prescribed denominator bound. -/
theorem regular_zero_iff_cleared (φ : R →+* K) (hinj : Function.Injective φ)
    (s n f k : R) (hs : φ s ≠ 0) (P : MvPolynomial (Fin 3) R) (d : ℕ)
    (hd : ∀ e ∈ P.support, ∑ j, e j ≤ d) :
    regularEval φ s n f k P = 0 ↔ cleared s (numerators n f k) P d = 0 := by
  have eq := clear_identity φ s (numerators n f k)
    (fun j => φ (numerators n f k j) / φ s)
    (fun j => by rw [mul_div_cancel₀ _ hs]) P d hd
  change φ s ^ d * regularEval φ s n f k P = _ at eq
  constructor
  · intro hz
    apply hinj
    simpa [hz] using eq.symm
  · intro hz
    rw [hz, map_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero d hs)

/-- A zero terminal test admits a graph-ideal certificate after exactly d
powers of the separant; no unspecified saturation exponent is needed. -/
theorem regular_zero_iff_mem (φ : R →+* K) (hinj : Function.Injective φ)
    (s n f k : R) (hs : φ s ≠ 0) (P : MvPolynomial (Fin 3) R) (d : ℕ)
    (hd : ∀ e ∈ P.support, ∑ j, e j ≤ d) :
    regularEval φ s n f k P = 0 ↔ C s ^ d * P ∈ graphIdeal s n f k := by
  constructor
  · intro hz
    have h := graph_clear s n f k P d hd
    rw [(regular_zero_iff_cleared φ hinj s n f k hs P d hd).mp hz, map_zero, sub_zero] at h
    exact h
  · intro h
    have eq := graphIdeal_le_ker φ s n f k hs h
    change regularEval φ s n f k (C s ^ d * P) = 0 at eq
    rw [map_mul, map_pow, regularEval_C] at eq
    change φ s ^ d * regularEval φ s n f k P = 0 at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero d hs)

/-- The graph ideal's separant saturation is exactly the evaluation kernel. -/
theorem saturation_iff (φ : R →+* K) (hinj : Function.Injective φ)
    (s n f k : R) (hs : φ s ≠ 0) (P : MvPolynomial (Fin 3) R) :
    (∃ d : ℕ, C s ^ d * P ∈ graphIdeal s n f k) ↔ regularEval φ s n f k P = 0 := by
  constructor
  · rintro ⟨d, hd⟩
    have eq := graphIdeal_le_ker φ s n f k hs hd
    change regularEval φ s n f k (C s ^ d * P) = 0 at eq
    rw [map_mul, map_pow, regularEval_C] at eq
    change φ s ^ d * regularEval φ s n f k P = 0 at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero d hs)
  · intro hz
    refine ⟨P.totalDegree, (regular_zero_iff_mem φ hinj s n f k hs P _ ?_).mp hz⟩
    intro e he
    simpa [Finsupp.sum_fintype] using le_totalDegree he

/-- The saturated graph is prime, even if the unlocalized graph has boundary components. -/
theorem regular_prime (φ : R →+* K) (s n f k : R) :
    (RingHom.ker (regularEval φ s n f k)).IsPrime := RingHom.ker_isPrime _

/-- Passing to the graph loses no nonzero base equation. -/
theorem base_faithful (φ : R →+* K) (hinj : Function.Injective φ)
    (s n f k : R) (hs : φ s ≠ 0) (r : R) :
    (∃ d : ℕ, C s ^ d * C r ∈ graphIdeal s n f k) ↔ r = 0 := by
  rw [saturation_iff φ hinj s n f k hs]
  rw [regularEval_C]
  exact map_eq_zero_iff φ hinj

end Regular

/-- Unconditional specialization to the fraction field of an arbitrary domain.
This is the exact componentwise regular-chart saturation, not an assumed
geometric input. -/
theorem fraction_saturation [IsDomain R] (s n f k : R) (hs : s ≠ 0)
    (P : MvPolynomial (Fin 3) R) :
    (∃ d : ℕ, C s ^ d * P ∈ graphIdeal s n f k) ↔
      regularEval (algebraMap R (FractionRing R)) s n f k P = 0 := by
  apply saturation_iff _ (IsFractionRing.injective R (FractionRing R))
  exact fun h => hs ((IsFractionRing.injective R (FractionRing R)) (h.trans (map_zero _).symm))

/-- Partial denominator clearing: coordinates of weight zero remain unchanged. -/
def weightedClear (φ : R →+* T) (s : T) (a : σ → T) (w : σ → ℕ)
    (P : MvPolynomial σ R) (d : ℕ) : T :=
  ∑ e ∈ P.support, φ (P.coeff e) * s ^ (d - ∑ j, w j * e j) * ∏ j, a j ^ e j

/-- Clearing only the selected coordinates preserves the smaller auxiliary degree. -/
theorem weighted_identity (φ : R →+* T) (s : T) (a b : σ → T) (w : σ → ℕ)
    (hb : ∀ j, s ^ w j * b j = a j) (P : MvPolynomial σ R) (d : ℕ)
    (hd : ∀ e ∈ P.support, ∑ j, w j * e j ≤ d) :
    s ^ d * eval₂ φ b P = weightedClear φ s a w P d := by
  classical
  rw [eval₂_eq', weightedClear, mul_sum]
  apply sum_congr rfl
  intro e he
  have hp : ∏ j, a j ^ e j = s ^ (∑ j, w j * e j) * ∏ j, b j ^ e j := by
    simp only [← hb, mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum]
  rw [hp, show s ^ d = s ^ (d - ∑ j, w j * e j) * s ^ (∑ j, w j * e j) by
    rw [← pow_add, Nat.sub_add_cancel (hd e he)]]
  ring

lemma map_weightedClear {U : Type*} [CommRing U] (ψ : T →+* U)
    (φ : R →+* T) (s : T) (a : σ → T) (w : σ → ℕ) (P : MvPolynomial σ R) (d : ℕ) :
    ψ (weightedClear φ s a w P d) =
      weightedClear (ψ.comp φ) (ψ s) (fun j => ψ (a j)) w P d := by
  simp [weightedClear]

namespace Actual
open DerivativeProductFlow
variable {F : Type*} [CommRing F]

/-- Ordinary auxiliary degree, rather than the sharper mixed weight (3,1,2). -/
def auxiliary (i : Fin 9) : ℕ := if i = 5 ∨ i = 6 ∨ i = 7 then 1 else 0

/-- The actual numerator has ordinary auxiliary degree at most i+1. -/
theorem ordinary_aux_degree {M : Poly F} (hm : Bounded M 0) (i : ℕ) :
    Grade auxiliary (iterated M i) (i + 1) := by
  have hmono : weightedTotalDegree auxiliary M ≤ weightedTotalDegree weight M := by
    unfold weightedTotalDegree
    exact Finset.sup_mono_fun fun e _ => Finsupp.sum_le_sum fun j _ =>
      Nat.mul_le_mul_left (e j) (by fin_cases j <;> decide)
  have g : GradeSystem auxiliary 0 1 0 1 1 1 := by
    constructor <;> decide
  simpa [Nat.add_comm] using grade_iterated g (hmono.trans hm) i

/-- Substitute the cleared fourth jet and its two derivative products. -/
def replacements (M : Poly F) (j : Fin 9) : Poly F :=
  if j = 5 then -numerator M else
  if j = 6 then -numerator M * second M else
  if j = 7 then -numerator M * third M else X j

/-- A base polynomial representing S^d P on the graph. -/
def normal (M P : Poly F) (d : ℕ) : Poly F :=
  weightedClear C (sep M) (replacements M) auxiliary P d

lemma quotient_variables (M : Poly F) (j : Fin 9) :
    let q := Ideal.Quotient.mk (DerivativeProductFlow.graphIdeal M)
    q (sep M) ^ auxiliary j * q (X j) = q (replacements M j) := by
  let q := Ideal.Quotient.mk (DerivativeProductFlow.graphIdeal M)
  have h0 : q (numerator M) + q (sep M) * q (X 5) = 0 := by
    have h : graph0 M ∈ DerivativeProductFlow.graphIdeal M := Ideal.subset_span (by simp)
    simpa [q, graph0] using Ideal.Quotient.eq_zero_iff_mem.mpr h
  have h1 : q (X 6) - q (X 5) * q (second M) = 0 := by
    have h : graph1 M ∈ DerivativeProductFlow.graphIdeal M := Ideal.subset_span (by simp)
    simpa [q, graph1] using Ideal.Quotient.eq_zero_iff_mem.mpr h
  have h2 : q (X 7) - q (X 5) * q (third M) = 0 := by
    have h : graph2 M ∈ DerivativeProductFlow.graphIdeal M := Ideal.subset_span (by simp)
    simpa [q, graph2] using Ideal.Quotient.eq_zero_iff_mem.mpr h
  change q (sep M) ^ auxiliary j * q (X j) = q (replacements M j)
  fin_cases j <;> norm_num [auxiliary, replacements]
  · linear_combination h0
  · linear_combination q (second M) * h0 + q (sep M) * h1
  · linear_combination q (third M) * h0 + q (sep M) * h2

/-- An explicit congruence in the *original* nine-variable graph ideal. -/
theorem normal_congruence (M P : Poly F) (d : ℕ)
    (hd : ∀ e ∈ P.support, ∑ j, auxiliary j * e j ≤ d) :
    sep M ^ d * P - normal M P d ∈ DerivativeProductFlow.graphIdeal M := by
  let q := Ideal.Quotient.mk (DerivativeProductFlow.graphIdeal M)
  have hv : eval₂Hom (q.comp C) (fun j => q (X j)) = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro j
      simp
  have eq := weighted_identity (q.comp C) (q (sep M))
    (fun j => q (replacements M j)) (fun j => q (X j)) auxiliary
    (quotient_variables M) P d hd
  rw [← map_weightedClear q] at eq
  change q (sep M) ^ d * (eval₂Hom (q.comp C) (fun j => q (X j))) P = _ at eq
  rw [hv] at eq
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (sep M ^ d * P - normal M P d) = 0
  simpa only [map_sub, map_mul, map_pow, normal] using sub_eq_zero.mpr eq

/-- Actual iterated derivative numerators need only i+1 additional denominator powers. -/
theorem iterated_normal_congruence {M : Poly F} (hm : Bounded M 0) (i : ℕ) :
    sep M ^ (i + 1) * iterated M i - normal M (iterated M i) (i + 1) ∈
      DerivativeProductFlow.graphIdeal M := by
  apply normal_congruence
  intro e he
  have h := (show weightedTotalDegree auxiliary (iterated M i) ≤ i + 1 from
    ordinary_aux_degree hm i)
  have hle : Finsupp.weight auxiliary e ≤ i + 1 := (Finset.le_sup he).trans h
  simpa [Finsupp.weight_eq_sum, mul_comm] using hle

/-- Every coefficient left by elimination is independent of all three auxiliary coordinates. -/
theorem normal_base {M : Poly F} (hm : Bounded M 0) (P : Poly F) (d : ℕ) :
    Bounded (normal M P d) 0 := by
  classical
  let A := weightedDegreeZeroSubalgebra (R := F) weight
  have mem {Q : Poly F} (h : Bounded Q 0) : Q ∈ A :=
    mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr h
  have hs : sep M ∈ A := mem (bound_partial hm 4)
  have hr (j : Fin 9) : replacements M j ∈ A := by
    have hn := bound_neg (bound_baseD hm)
    have hf := bound_partial (bound_partial hm 4) 4
    have hk := bound_partial hf 4
    by_cases h5 : j = 5
    · subst j
      exact mem (by simpa [replacements, numerator] using hn)
    by_cases h6 : j = 6
    · subst j
      exact mem (by simpa [replacements, numerator, second, sep] using bound_mul hn hf)
    by_cases h7 : j = 7
    · subst j
      exact mem (by simpa [replacements, numerator, third, second, sep] using bound_mul hn hk)
    have hj : weight j = 0 := by simp [weight, h5, h6, h7]
    exact mem (by simpa [replacements, h5, h6, h7, hj] using bound_X (F := F) j)
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  change normal M P d ∈ A
  unfold normal weightedClear
  apply A.sum_mem
  intro e _
  exact A.mul_mem (A.mul_mem (mem (bound_C _)) (A.pow_mem hs _))
    (A.prod_mem fun j _ => A.pow_mem (hr j) _)

/-- Evaluation kills the entire graph ideal on every actual solution. -/
theorem solution_kills_graph {U : Type*} [CommRing U] [Algebra F U]
    {M : Poly F} {D : Derivation F U U} {q : Fin 9 → U}
    (hm : Bounded M 0) (h : Solution M D q) :
    DerivativeProductFlow.graphIdeal M ≤ RingHom.ker (aeval q) := by
  rw [DerivativeProductFlow.graphIdeal, Ideal.span_le]
  intro P hp
  rcases hp with rfl | rfl | rfl
  · change aeval q (graph0 M) = 0
    simpa [graph0] using solution_graph0 h hm
  · change aeval q (graph1 M) = 0
    simp [graph1, h.productB]
  · change aeval q (graph2 M) = 0
    simp [graph2, h.productC]

/-- The base normal form represents the i-th derivative of the fourth jet with
exact common denominator S^(2*i+1). This identity also holds at S=0. -/
theorem normal_derivative {U : Type*} [CommRing U] [Algebra F U]
    {M : Poly F} {D : Derivation F U U} {q : Fin 9 → U}
    (hm : Bounded M 0) (h : Solution M D q) (i : ℕ) :
    aeval q (normal M (iterated M i) (i + 1)) =
      aeval q (sep M) ^ (2 * i + 1) * D^[i] (q 5) := by
  have eq := solution_kills_graph hm h (iterated_normal_congruence hm i)
  change aeval q (sep M ^ (i + 1) * iterated M i - normal M (iterated M i) (i + 1)) = 0 at eq
  rw [map_sub, map_mul, map_pow, eval_iterated h hm] at eq
  rw [← mul_assoc, ← pow_add, show i + 1 + i = 2 * i + 1 by omega] at eq
  exact (sub_eq_zero.mp eq).symm

end Actual

section UnitChart
omit [Fintype σ] in
/-- Polynomial substitution modulo an ideal generated by prescribed variable values. -/
theorem eval_remainder (I : Ideal (MvPolynomial σ R)) (a : σ → R)
    (h : ∀ j, X j - C (a j) ∈ I) (P : MvPolynomial σ R) :
    P - C (eval a P) ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hp hq =>
    simpa only [eval_add, map_add, add_sub_add_comm] using I.add_mem hp hq
  | mul_X P j hp =>
    convert I.add_mem (I.mul_mem_left (X j) hp) (I.mul_mem_left (C (eval a P)) (h j)) using 1
    simp only [eval_X, map_mul]
    ring

/-- Evaluation when S has already been inverted in the base coordinate ring. -/
def unitEval (s : Rˣ) (n f k : R) : MvPolynomial (Fin 3) R →ₐ[R] R :=
  aeval (fun j => (↑s⁻¹ : R) * numerators n f k j)

theorem unit_kernel (s : Rˣ) (n f k : R) :
    graphIdeal (s : R) n f k = RingHom.ker (unitEval s n f k) := by
  have hvar (j : Fin 3) :
      X j - C ((↑s⁻¹ : R) * numerators n f k j) ∈ graphIdeal (s : R) n f k := by
    have h := (graphIdeal (s : R) n f k).mul_mem_left (C (↑s⁻¹ : R))
      (cleared_variables (s : R) n f k j)
    have eq : C (↑s⁻¹ : R) * (C (s : R) * X j - C (numerators n f k j)) =
        X j - C ((↑s⁻¹ : R) * numerators n f k j) := by
      rw [mul_sub, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul, map_mul]
    rwa [eq] at h
  apply le_antisymm
  · rw [graphIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change unitEval s n f k (equation (s : R) n f k j) = 0
    fin_cases j <;> simp [unitEval, equation, numerators, ← mul_assoc]
  · intro P hp
    have hr := eval_remainder _ _ hvar P
    change eval (fun j => (↑s⁻¹ : R) * numerators n f k j) P = 0 at hp
    simpa [hp] using hr

/-- The regular graph's coordinate ring is exactly the base ring, including
nilpotents. Consequently neither derivative product changes components. -/
def unitGraphEquiv (s : Rˣ) (n f k : R) :
    (MvPolynomial (Fin 3) R ⧸ graphIdeal (s : R) n f k) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R (unit_kernel s n f k)).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := unitEval s n f k)
      (g := C) (fun r => by simp [unitEval]))

end UnitChart

#print axioms weighted_identity
#print axioms Actual.ordinary_aux_degree
#print axioms Actual.normal_congruence
#print axioms Actual.iterated_normal_congruence
#print axioms Actual.normal_base
#print axioms Actual.normal_derivative
#print axioms eval_remainder
#print axioms unit_kernel
#print axioms unitGraphEquiv
#print axioms clear_identity
#print axioms clear_mod_ideal
#print axioms cleared_variables
#print axioms graph_clear
#print axioms regular_zero_iff_cleared
#print axioms regular_zero_iff_mem
#print axioms saturation_iff
#print axioms regular_prime
#print axioms base_faithful
#print axioms fraction_saturation
end ProximityGap.DerivativeProductElimination
