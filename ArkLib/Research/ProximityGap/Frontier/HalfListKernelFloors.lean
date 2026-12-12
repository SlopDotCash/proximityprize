/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PrimeHDQuotientContact
import ArkLib.Research.ProximityGap.Frontier.InterleavedListProjection
import ArkLib.Research.ProximityGap.Frontier.InterleavedListJohnsonRank
import ArkLib.Data.Polynomial.Differential.RegularIteration
import ArkLib.Data.Polynomial.Differential.DerivativeDescent
import ArkLib.ToMathlib.MvPolynomial.UnivariateSpecialization
import ArkLib.Data.MvPolynomial.WeightedDegree.Products
import ArkLib.ToMathlib.LinearAlgebra.FiniteDimensional

/-!
# Rate-1/2 list floors: the kernel-checked part of the hidden-derivative chain

The written rate-1/2 benchmark floors (`319,373,769` at the first named prime and `321,048,806`
at the second) start with a first-order hidden-derivative interpolation and then bound, for each
irreducible factor of the interpolant, the number of list words on that factor. This module
proves every step of that chain except the group bound for *heavy* factors, at the production
parameters, and states the remaining step as one explicit hypothesis.

1. **Primary interpolation from the exact local rank** (`exists_primary`, `primary_vanishes`):
   if `n * exactRankD1 m s w D < exactDimD1 w D s`, a nonzero `Q` of weighted degree below `D`
   (weights `1, w, w - 1` on `X, Y₀, Y₁`) and derivative degree at most `s` vanishes at every
   polynomial `P` with `deg P ≤ w` and at least `D / m` agreements. Every field, no
   characteristic hypothesis. The three production surpluses are checked by `decide`.
2. **Factor bookkeeping** (`card_le_of_factor_bounds`): a list of solutions of `Q` is covered
   by the solution sets of its irreducible factors; derivative-free factors contribute at most
   their `Y₀`-degree (`card_solutions_le_of_derivativeFree`).
3. **Light factors** (`light_card_le`): for a nonzero equation `g` with
   `wdeg g - (w - 1) + c ≤ t`, at most `v (v + 1) n / (2 c) + deg_{Y₀} g` list words solve `g`
   (`v` its derivative degree). Two solutions through a received point with the same slope and a
   nonzero separant coincide (fixed-jet uniqueness, characteristic `0` or above `w`), so each
   site carries at most `v` regular solutions; the irregular ones solve the separant.
4. **The reduction** (`list_card_le_of_heavyGroupBound`): if every *heavy* irreducible factor
   (`wdeg g - (w - 1) + c > t`) of positive derivative degree carries at most `L` list words, the
   whole list has at most `2 ⌊(D - 1)/w⌋ + s ((s + 1) n / (2 c) + 1 + L)` words.
5. **Production** (`first_prime_floor_of_heavyGroupBound`, `second_prime_floor_of_heavyGroupBound`):
   at both named primes the floor `319,373,769` (the written first-prime floor) follows, for every
   injective length-`2³⁰` domain and every interleaving width, from `HeavyGroupBound` with
   `c = 1024` and the group sizes `355,816,774` (budget `2³⁰`) and `713,730,715` (budget `2³¹`).
   The written secondary interpolation (`half-list-cubic-primary.md`) bounds every such group by
   `600,000` over the algebraic closure, hence by `1,800,000` over the base field. The
   second-prime primary of the written `321,048,806` chain is `second_prime_primary`; that chain
   continues with a Darboux argument that is not of per-factor form.

`HeavyGroupBound` is a hypothesis, not a theorem: the floors in (5) are CONDITIONAL on it. The
unconditional statements are (1)–(4) and the production primaries `first_prime_primary` and
`second_prime_primary`. Light factors are those with weighted degree at most `t + w - 1 - c`,
about `1.2026 n` here; the heavy factors are the ones the written secondary interpolation and
site-cost rows treat beyond the reach of unique continuation.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.HalfListKernelFloors

-- Keep univariate notation distinct from CompPoly’s scoped multivariate notation.
local notation:9000 R "[X]" => Polynomial R

open Polynomial MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Code
open ArkLib.ProximityGap.Frontier.PrimeHDQuotientContact

variable {F : Type*} [Field F]

/-! ### Primary interpolation from the exact local rank -/


/-- A primary interpolant from the exact local rank. -/
theorem exists_primary {F ι : Type*} [Field F] [Fintype ι] {w D s m : ℕ} (hw : 2 ≤ w)
    (centers received : ι → F)
    (hsurplus : Fintype.card ι * exactRankD1 m s w D < exactDimD1 w D s) :
    ∃ Q : DifferentialPolynomial F 1, Q ≠ 0 ∧ Q ∈ primeFirstOrderSpace F w D s ∧
      ∀ i, SatisfiesLocalConstraints m (centers i) (received i) Q := by
  classical
  let Φ : primeFirstOrderSpace F w D s →ₗ[F] (ι → LocalPolynomial F 1) := LinearMap.pi fun i =>
    (localConstraintAt (R := F) (d := 1) m (centers i) (received i)).domRestrict
      (primeFirstOrderSpace F w D s)
  have hrank : Module.finrank F (LinearMap.range Φ) ≤ Fintype.card ι * exactRankD1 m s w D := by
    refine (LinearMap.finrank_range_pi_le_sum _).trans (le_of_eq ?_)
    simp only [finrank_range_localConstraintAt_primeFirstOrderSpace hw, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  obtain ⟨Q, hQ0, hQ⟩ := LinearMap.exists_ne_zero_map_eq_zero_of_finrank_range_lt (f := Φ)
    (by rw [finrank_primeFirstOrderSpace]; exact hrank.trans_lt hsurplus)
  exact ⟨Q.1, fun h => hQ0 (Subtype.ext h), Q.2, fun i => congrFun hQ i⟩

/-- A primary interpolant vanishes on every polynomial with enough agreements. -/
theorem primary_vanishes {F ι : Type*} [Field F] {w D s m : ℕ} (hw : 2 ≤ w)
    (centers received : ι → F) (hcenters : Function.Injective centers)
    {Q : DifferentialPolynomial F 1} (hQ : Q ∈ primeFirstOrderSpace F w D s)
    (hcon : ∀ i, SatisfiesLocalConstraints m (centers i) (received i) Q)
    (P : F[X]) (hP : P.natDegree ≤ w) (H : Finset ι)
    (hH : ∀ i ∈ H, P.eval (centers i) = received i) (hcard : D ≤ m * H.card) :
    differentialSpecialization Q P = 0 := by
  classical
  by_cases hQ0 : Q = 0
  · subst hQ0
    rw [← differentialSpecializationHom_apply, map_zero]
  have hprod_dvd : (∏ i ∈ H, (Polynomial.X - Polynomial.C (centers i)) ^ m) ∣
      differentialSpecialization Q P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr fun h => hij (hcenters h)).isUnit).pow_left.pow_right
    · intro i hi
      exact X_sub_C_pow_dvd_differentialSpecialization_of_contact Q P (centers i) (received i)
        (hH i hi) (hcon i)
  by_contra hne
  have hdeg_lt := natDegree_differentialSpecialization_lt hw hQ hQ0 hP
  have hprod_deg : (∏ i ∈ H, (Polynomial.X - Polynomial.C (centers i)) ^ m).natDegree =
      m * H.card := by
    rw [Polynomial.natDegree_prod _ _
      (fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (centers i)))]
    simp [Polynomial.natDegree_pow, mul_comm]
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hne
  omega






/-! ### Derivative-free factors -/

/-- Send `X ↦ C X`, `Y₀ ↦ X`, `Y₁ ↦ 0`: a derivative-free equation as a polynomial in `Y₀`. -/
noncomputable def toY0 : DifferentialPolynomial F 1 →ₐ[F] Polynomial (Polynomial F) :=
  MvPolynomial.aeval fun v : JetVariable 1 => match v with
    | none => Polynomial.C Polynomial.X
    | some j => if j = 0 then Polynomial.X else 0

/-- The variables of a derivative-free equation avoid `Y₁`. -/
theorem not_mem_vars_of_degreeOf_eq_zero {g : DifferentialPolynomial F 1}
    (hg : g.degreeOf (some 1) = 0) : (some 1 : JetVariable 1) ∉ g.vars := by
  intro hmem
  obtain ⟨u, hu, hui⟩ := (MvPolynomial.mem_vars_iff_mem_support (some 1)).mp hmem
  have hle := MvPolynomial.le_degreeOf_of_mem_support (some 1) hu
  have hpos : 0 < u (some 1) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hui)
  omega

theorem toY0_eval {g : DifferentialPolynomial F 1} (hg : g.degreeOf (some 1) = 0) (P : F[X]) :
    (toY0 g).eval P = differentialSpecialization g P := by
  have h := MvPolynomial.hom_congr_vars
    (f₁ := (Polynomial.evalRingHom P).comp (toY0 (F := F)).toRingHom)
    (f₂ := (differentialSpecializationHom (d := 1) P).toRingHom) (p₁ := g) (p₂ := g)
    (by ext a; simp [toY0, differentialSpecializationHom])
    (by
      intro i hi _
      rcases i with _ | j
      · simp [toY0, differentialSpecializationHom]
      · fin_cases j
        · simp [toY0, differentialSpecializationHom, Polynomial.hasseDeriv_zero]
        · exact absurd hi (not_mem_vars_of_degreeOf_eq_zero hg))
    rfl
  exact h

/-- Inverse direction on derivative-free equations. -/
noncomputable def fromY0 : Polynomial (Polynomial F) →+* DifferentialPolynomial F 1 :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X none))
    (MvPolynomial.X (some 0))

theorem fromY0_toY0 {g : DifferentialPolynomial F 1} (hg : g.degreeOf (some 1) = 0) :
    fromY0 (toY0 g) = g := by
  have h := MvPolynomial.hom_congr_vars
    (f₁ := (fromY0 (F := F)).comp (toY0 (F := F)).toRingHom)
    (f₂ := RingHom.id _) (p₁ := g) (p₂ := g)
    (by ext a; simp [toY0, fromY0])
    (by
      intro i hi _
      rcases i with _ | j
      · simp [toY0, fromY0]
      · fin_cases j
        · simp [toY0, fromY0]
        · exact absurd hi (not_mem_vars_of_degreeOf_eq_zero hg))
    rfl
  simpa using h

theorem toY0_monomial (u : JetVariable 1 →₀ ℕ) (c : F) :
    toY0 (MvPolynomial.monomial u c : DifferentialPolynomial F 1) =
      Polynomial.C (Polynomial.C c * Polynomial.X ^ (u none)) *
        (Polynomial.X ^ (u (some 0)) * (0 : Polynomial (Polynomial F)) ^ (u (some 1))) := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod,
    Fintype.prod_option, Fin.prod_univ_two]
  simp only [map_pow, toY0, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
    Polynomial.algebraMap_eq, one_ne_zero, ite_false, ite_true, Polynomial.C_mul]
  ring

theorem natDegree_toY0_monomial_le (u : JetVariable 1 →₀ ℕ) (c : F) :
    (toY0 (MvPolynomial.monomial u c : DifferentialPolynomial F 1)).natDegree ≤ u (some 0) := by
  rw [toY0_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (Polynomial.X ^ (u (some 0)) : Polynomial (Polynomial F)).natDegree ≤ u (some 0) :=
    Polynomial.natDegree_X_pow_le _
  have h2 : ((0 : Polynomial (Polynomial F)) ^ (u (some 1))).natDegree = 0 := by
    rcases Nat.eq_zero_or_pos (u (some 1)) with h | h
    · simp [h]
    · simp [zero_pow (Nat.pos_iff_ne_zero.mp h)]
  omega

theorem natDegree_toY0_le (g : DifferentialPolynomial F 1) :
    (toY0 g).natDegree ≤ g.degreeOf (some 0) := by
  have hsum : toY0 g = ∑ u ∈ g.support, toY0 (MvPolynomial.monomial u (g.coeff u)) := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    rw [map_sum]
  rw [hsum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
  exact (natDegree_toY0_monomial_le u (g.coeff u)).trans
    (MvPolynomial.le_degreeOf_of_mem_support _ hu)

/-- A nonzero derivative-free equation has at most `deg_{Y₀}` polynomial solutions. -/
theorem card_solutions_le_of_derivativeFree {g : DifferentialPolynomial F 1} (hg0 : g ≠ 0)
    (hg : g.degreeOf (some 1) = 0) (S : Finset F[X])
    (hS : ∀ P ∈ S, differentialSpecialization g P = 0) : S.card ≤ g.degreeOf (some 0) := by
  classical
  have hne : toY0 g ≠ 0 := by
    intro h0
    apply hg0
    rw [← fromY0_toY0 hg, h0, map_zero]
  have hsub : S ⊆ (toY0 g).roots.toFinset := by
    intro P hP
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, toY0_eval hg]
    exact hS P hP
  calc S.card ≤ (toY0 g).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (toY0 g).roots.card := Multiset.toFinset_card_le _
    _ ≤ (toY0 g).natDegree := Polynomial.card_roots' _
    _ ≤ g.degreeOf (some 0) := natDegree_toY0_le g



/-! ### Irreducible factors -/

/-- `degreeOf` is additive along a multiset product of nonzero polynomials. -/
theorem degreeOf_multiset_prod (i : JetVariable 1) (s : Multiset (DifferentialPolynomial F 1))
    (hs : ∀ g ∈ s, g ≠ 0) : s.prod.degreeOf i = (s.map fun g => g.degreeOf i).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ g ∈ s, g ≠ 0 := fun g hg => hs g (Multiset.mem_cons_of_mem hg)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => hs' 0 h rfl
    rw [MvPolynomial.degreeOf_mul_eq ha hprod, ih hs']

/-- Associated nonzero polynomials have the same partial degrees. -/
theorem degreeOf_eq_of_associated (i : JetVariable 1) {a b : DifferentialPolynomial F 1}
    (h : Associated a b) (ha : a ≠ 0) : a.degreeOf i = b.degreeOf i := by
  obtain ⟨u, rfl⟩ := h
  have hu0 : (u : DifferentialPolynomial F 1).degreeOf i = 0 := by
    have h1 := MvPolynomial.degreeOf_mul_eq (n := i) u.ne_zero (u⁻¹).ne_zero
    rw [Units.mul_inv, MvPolynomial.degreeOf_one] at h1
    omega
  rw [MvPolynomial.degreeOf_mul_eq ha u.ne_zero, hu0, add_zero]

/-- The partial degrees of a nonzero polynomial are the sums over its irreducible factors. -/
theorem degreeOf_eq_sum_factors (i : JetVariable 1) {Q : DifferentialPolynomial F 1}
    (hQ : Q ≠ 0) :
    Q.degreeOf i = ((UniqueFactorizationMonoid.factors Q).map fun g => g.degreeOf i).sum := by
  have hne : ∀ g ∈ UniqueFactorizationMonoid.factors Q, g ≠ 0 := fun g hg =>
    (UniqueFactorizationMonoid.irreducible_of_factor g hg).ne_zero
  have hprod : (UniqueFactorizationMonoid.factors Q).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h => hne 0 h rfl
  rw [← degreeOf_eq_of_associated i (UniqueFactorizationMonoid.factors_prod hQ) hprod,
    degreeOf_multiset_prod i _ hne]

/-- A vanishing specialization is witnessed by one irreducible factor. -/
theorem exists_factor_of_specialization_eq_zero {Q : DifferentialPolynomial F 1} (hQ : Q ≠ 0)
    {P : F[X]} (hP : differentialSpecialization Q P = 0) :
    ∃ g ∈ UniqueFactorizationMonoid.factors Q, differentialSpecialization g P = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQ
  have h1 : differentialSpecializationHom P ((UniqueFactorizationMonoid.factors Q).prod *
      (u : DifferentialPolynomial F 1)) = 0 := by
    rw [hu]; exact hP
  rw [map_mul, map_multiset_prod] at h1
  have hu' : differentialSpecializationHom P (u : DifferentialPolynomial F 1) ≠ 0 :=
    (u.isUnit.map (differentialSpecializationHom P)).ne_zero
  have h2 := (mul_eq_zero.mp h1).resolve_right hu'
  rw [Multiset.prod_eq_zero_iff] at h2
  obtain ⟨g, hg, hg0⟩ := Multiset.mem_map.mp h2
  exact ⟨g, hg, hg0⟩

/-- A sum over the distinct factors is at most the sum with multiplicity. -/
theorem sum_toFinset_le_sum_map (s : Multiset (DifferentialPolynomial F 1))
    (f : DifferentialPolynomial F 1 → ℕ) [DecidableEq (DifferentialPolynomial F 1)] :
    ∑ g ∈ s.toFinset, f g ≤ (s.map f).sum := by
  rw [Finset.sum_multiset_map_count]
  refine Finset.sum_le_sum fun g hg => ?_
  have hc : 1 ≤ s.count g := Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hg)
  simpa using Nat.mul_le_mul_right (f g) hc

/-! ### Light factors by unique continuation -/

/-- The point assignment `X ↦ x`, `Y₀ ↦ y`, `Y₁ ↦ z`. -/
def pointAssign (x y z : F) : JetVariable 1 → F
  | none => x
  | some j => if j = 0 then y else z

theorem pointAssign_update (x y z : F) :
    pointAssign x y z = Function.update (pointAssign x y 0) (some 1) z := by
  funext v
  rcases v with _ | j
  · simp [pointAssign]
  · fin_cases j <;> simp [pointAssign]

/-- At an agreement point the jet evaluation is evaluation at the point assignment with the
derivative value as slope. -/
theorem jetEvaluation_eq_eval_pointAssign (Q : DifferentialPolynomial F 1) (P : F[X]) {x y : F}
    (hP : P.eval x = y) :
    jetEvaluation Q x (polynomialJet x P) =
      MvPolynomial.eval (pointAssign x y ((Polynomial.hasseDeriv 1 P).eval x)) Q := by
  unfold jetEvaluation
  refine congrArg (fun a => MvPolynomial.eval a Q) ?_
  funext v
  rcases v with _ | j
  · simp [pointAssign]
  · fin_cases j
    · simp [pointAssign, polynomialJet, Polynomial.hasseJet_apply, Polynomial.hasseDeriv_zero, hP]
    · simp [pointAssign, polynomialJet, Polynomial.hasseJet_apply]

/-- **Slopes at one regular site.** The solutions through `(x, y)` whose separant does not vanish
at `x` have distinct slopes, all roots of the nonzero restriction of `g` to the vertical line. -/
theorem card_le_jetDegree_of_regular_site (g : DifferentialPolynomial F 1) {w : ℕ}
    (hchar : ∀ k : ℕ, 2 ≤ k → k ≤ w → (k : F) ≠ 0) (x y : F) (T : Finset F[X])
    (hT : ∀ P ∈ T, P.natDegree ≤ w ∧ P.eval x = y ∧ differentialSpecialization g P = 0 ∧
      (differentialSpecialization (separant g 1) P).eval x ≠ 0) :
    T.card ≤ jetDegree g 1 := by
  classical
  rcases T.eq_empty_or_nonempty with hT0 | ⟨P₀, hP₀⟩
  · simp [hT0]
  let slope : F[X] → F := fun P => (Polynomial.hasseDeriv 1 P).eval x
  let φ := g.univariateSpecialization (some 1) (pointAssign x y 0)
  have heval (P : F[X]) (hP : P ∈ T) (Q : DifferentialPolynomial F 1) :
      MvPolynomial.eval (pointAssign x y (slope P)) Q =
        (differentialSpecialization Q P).eval x := by
    rw [eval_differentialSpecialization, jetEvaluation_eq_eval_pointAssign Q P (hT P hP).2.1]
  have hφ : φ ≠ 0 := by
    have hne := (hT P₀ hP₀).2.2.2
    rw [← heval P₀ hP₀] at hne
    have h := MvPolynomial.univariateSpecialization_ne_zero_of_eval_pderiv_ne_zero
      (p := g) (i := some 1) (x := pointAssign x y (slope P₀)) (by simpa [separant] using hne)
    simpa [φ, pointAssign_update x y (slope P₀)] using h
  have hroot (P : F[X]) (hP : P ∈ T) : slope P ∈ φ.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hφ, Polynomial.IsRoot,
      MvPolynomial.eval_univariateSpecialization, ← pointAssign_update, heval P hP,
      (hT P hP).2.2.1, Polynomial.eval_zero]
  have hinj : Set.InjOn slope (T : Set F[X]) := by
    intro P hP P' hP' hs
    have hPT := hT P hP
    have hP'T := hT P' hP'
    apply eq_of_polynomialJet_eq_of_isLeftRegular g x (D := w)
      ((Polynomial.degree_le_natDegree).trans (by exact_mod_cast hPT.1))
      ((Polynomial.degree_le_natDegree).trans (by exact_mod_cast hP'T.1))
      (hPT.2.2.1.trans hP'T.2.2.1.symm)
    · funext j
      fin_cases j
      · simp [polynomialJet, Polynomial.hasseJet_apply, Polynomial.hasseDeriv_zero, hPT.2.1,
          hP'T.2.1]
      · simpa [polynomialJet, Polynomial.hasseJet_apply, slope] using hs
    · intro k hk hkw
      refine (IsRegular.of_ne_zero (mul_ne_zero ?_ ?_)).left
      · rw [Nat.choose_one_right]
        exact_mod_cast hchar (k + 1) (by omega) hkw
      · rw [← eval_differentialSpecialization]
        simpa using hPT.2.2.2
  calc T.card ≤ φ.roots.toFinset.card :=
        Finset.card_le_card_of_injOn slope (fun P hP => hroot P hP) hinj
    _ ≤ φ.roots.card := Multiset.toFinset_card_le _
    _ ≤ φ.natDegree := Polynomial.card_roots' _
    _ ≤ g.degreeOf (some 1) := MvPolynomial.natDegree_univariateSpecialization_le _ _ _
    _ = jetDegree g 1 := rfl



open Classical in
/-- Agreement indices of a polynomial with the received word. -/
noncomputable def agreeSet {n : ℕ} (domain : Fin n ↪ F) (received : Fin n → F) (P : F[X]) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => P.eval (domain i) = received i

open Classical in
/-- **Regular count.** Solutions whose separant specialization is nonzero have at least `c`
regular agreements each, and each site carries at most `deg_{Y₁} g` of them. -/
theorem regular_card_mul_le {n w t c : ℕ} (domain : Fin n ↪ F) (received : Fin n → F)
    (g : DifferentialPolynomial F 1)
    (hchar : ∀ k : ℕ, 2 ≤ k → k ≤ w → (k : F) ≠ 0)
    (hc : differentialWeightedDegree w g - (w - 1) + c ≤ t)
    (R : Finset F[X])
    (hR : ∀ P ∈ R, P.natDegree ≤ w ∧ t ≤ (agreeSet domain received P).card ∧
      differentialSpecialization g P = 0 ∧ differentialSpecialization (separant g 1) P ≠ 0) :
    R.card * c ≤ jetDegree g 1 * n := by
  let σ := separant g 1
  let Reg : F[X] → Finset (Fin n) := fun P => (agreeSet domain received P).filter fun i =>
    (differentialSpecialization σ P).eval (domain i) ≠ 0
  have hReg (P : F[X]) (hP : P ∈ R) : c ≤ (Reg P).card := by
    obtain ⟨hdeg, hagree, -, hσ⟩ := hR P hP
    let Z := (agreeSet domain received P).filter fun i =>
      (differentialSpecialization σ P).eval (domain i) = 0
    have hZ : Z.card ≤ differentialWeightedDegree w g - (w - 1) := by
      have hsub : ∀ i ∈ Z, domain i ∈ (differentialSpecialization σ P).roots.toFinset := by
        intro i hi
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hσ, Polynomial.IsRoot]
        exact (Finset.mem_filter.mp hi).2
      calc Z.card ≤ (differentialSpecialization σ P).roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun i => domain i) hsub domain.injective.injOn
        _ ≤ (differentialSpecialization σ P).roots.card := Multiset.toFinset_card_le _
        _ ≤ (differentialSpecialization σ P).natDegree := Polynomial.card_roots' _
        _ ≤ differentialWeightedDegree w g - (w - (1 : Fin 2).val) :=
            natDegree_differentialSpecialization_separant_le_sub g 1 P hdeg
        _ = differentialWeightedDegree w g - (w - 1) := rfl
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := agreeSet domain received P)
      (fun i => (differentialSpecialization σ P).eval (domain i) = 0)
    have hRegEq : (Reg P).card = ((agreeSet domain received P).filter fun i =>
        ¬ (differentialSpecialization σ P).eval (domain i) = 0).card := rfl
    have hZEq : Z.card = ((agreeSet domain received P).filter fun i =>
        (differentialSpecialization σ P).eval (domain i) = 0).card := rfl
    omega
  have hdc : ∑ P ∈ R, (Reg P).card = ∑ i : Fin n, (R.filter fun P => i ∈ Reg P).card := by
    have h1 : ∀ P ∈ R, (Reg P).card = ∑ i : Fin n, if i ∈ Reg P then 1 else 0 := by
      intro P _
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  have hsite (i : Fin n) : (R.filter fun P => i ∈ Reg P).card ≤ jetDegree g 1 := by
    apply card_le_jetDegree_of_regular_site g hchar (domain i) (received i)
    intro P hP
    obtain ⟨hPR, hi⟩ := Finset.mem_filter.mp hP
    obtain ⟨hdeg, -, hsol, -⟩ := hR P hPR
    obtain ⟨hia, hreg⟩ := Finset.mem_filter.mp hi
    exact ⟨hdeg, (Finset.mem_filter.mp hia).2, hsol, hreg⟩
  calc R.card * c = ∑ _P ∈ R, c := by simp
    _ ≤ ∑ P ∈ R, (Reg P).card := Finset.sum_le_sum fun P hP => hReg P hP
    _ = ∑ i : Fin n, (R.filter fun P => i ∈ Reg P).card := hdc
    _ ≤ ∑ _i : Fin n, jetDegree g 1 := Finset.sum_le_sum fun i _ => hsite i
    _ = jetDegree g 1 * n := by simp [mul_comm]

open Classical in
/-- **Light factors.** A nonzero first-order equation of weighted degree at most
`t + w - 1 - c` has at most `v (v + 1) n / (2 c) + deg_{Y₀}` solutions with `t` agreements, where `v` bounds its
derivative degree. The proof descends along separants: at each stage the solutions with a
nonzero separant are counted by the regular count, and the others solve the separant. -/
theorem light_card_le {n w t : ℕ} (domain : Fin n ↪ F) (received : Fin n → F)
    (hchar : ∀ k : ℕ, 2 ≤ k → k ≤ w → (k : F) ≠ 0) :
    ∀ (v : ℕ) (g : DifferentialPolynomial F 1), g ≠ 0 → jetDegree g 1 ≤ v →
      (∀ k : ℕ, 1 ≤ k → k ≤ v → (k : F) ≠ 0) →
      ∀ c : ℕ, differentialWeightedDegree w g - (w - 1) + c ≤ t →
      ∀ S : Finset F[X], (∀ P ∈ S, P.natDegree ≤ w ∧ t ≤ (agreeSet domain received P).card ∧
        differentialSpecialization g P = 0) →
      2 * (S.card * c) ≤ v * (v + 1) * n + 2 * (jetDegree g 0 * c) := by
  intro v
  induction v with
  | zero =>
    intro g hg0 hv _ c _ S hS
    have h1 : g.degreeOf (some 1) = 0 := Nat.le_zero.mp hv
    have hcard := card_solutions_le_of_derivativeFree hg0 h1 S fun P hP => (hS P hP).2.2
    have : S.card * c ≤ jetDegree g 0 * c := Nat.mul_le_mul_right c hcard
    simp only [zero_mul, zero_add]
    omega
  | succ v ih =>
    intro g hg0 hv hcharv c hc S hS
    by_cases hv0 : jetDegree g 1 = 0
    · have hcard := card_solutions_le_of_derivativeFree hg0 hv0 S fun P hP => (hS P hP).2.2
      have : S.card * c ≤ jetDegree g 0 * c := Nat.mul_le_mul_right c hcard
      calc 2 * (S.card * c) ≤ 2 * (jetDegree g 0 * c) := Nat.mul_le_mul_left 2 this
        _ ≤ _ := Nat.le_add_left _ _
    let σ := separant g 1
    have hcast : (jetDegree g 1 : F) ≠ 0 := hcharv _ (Nat.one_le_iff_ne_zero.mpr hv0) hv
    have hσ0 : σ ≠ 0 := separant_ne_zero g 1 hcast
    have hσ1 : jetDegree σ 1 ≤ v := (jetDegree_separant_le_sub_one g 1).trans (by omega)
    have hσY0 : jetDegree σ 0 ≤ jetDegree g 0 := jetDegree_separant_le g 1 0
    have hσw : differentialWeightedDegree w σ ≤ differentialWeightedDegree w g :=
      MvPolynomial.weightedTotalDegree_pderiv_le _ _ _
    let R := S.filter fun P => differentialSpecialization σ P ≠ 0
    let E := S.filter fun P => ¬ differentialSpecialization σ P ≠ 0
    have hsplit : R.card + E.card = S.card := Finset.card_filter_add_card_filter_not _
    have hR : R.card * c ≤ jetDegree g 1 * n :=
      regular_card_mul_le domain received g hchar hc R fun P hP => by
        obtain ⟨hPS, hne⟩ := Finset.mem_filter.mp hP
        exact ⟨(hS P hPS).1, (hS P hPS).2.1, (hS P hPS).2.2, hne⟩
    have hE := ih σ hσ0 hσ1 (fun k hk hkv => hcharv k hk (by omega)) c (by omega) E
      fun P hP => by
        obtain ⟨hPS, hz⟩ := Finset.mem_filter.mp hP
        exact ⟨(hS P hPS).1, (hS P hPS).2.1, not_not.mp hz⟩
    have hgv : jetDegree g 1 * n ≤ (v + 1) * n := Nat.mul_le_mul_right n hv
    have hY0 : jetDegree σ 0 * c ≤ jetDegree g 0 * c := Nat.mul_le_mul_right c hσY0
    have hexp : (v + 1) * (v + 1 + 1) * n = v * (v + 1) * n + 2 * ((v + 1) * n) := by ring
    rw [← hsplit, hexp, add_mul, mul_add]
    linarith


/-! ### Factor bookkeeping with per-factor charges -/

open Classical in
/-- **Covering by factors with per-factor charges.** If each irreducible factor `g` of positive
derivative degree carries at most `deg_{Y₁} g * K + deg_{Y₀} g + L` of the solutions, the whole
solution list has at most `2 deg_{Y₀} Q + deg_{Y₁} Q * (K + L)` members. -/
theorem card_le_of_factor_bounds {Q : DifferentialPolynomial F 1} (hQ : Q ≠ 0)
    (S : Finset F[X]) (hS : ∀ P ∈ S, differentialSpecialization Q P = 0) (K L : ℕ)
    (hgroup : ∀ g ∈ UniqueFactorizationMonoid.factors Q, 0 < g.degreeOf (some 1) →
      (S.filter fun P => differentialSpecialization g P = 0).card ≤
        g.degreeOf (some 1) * K + g.degreeOf (some 0) + L) :
    S.card ≤ 2 * Q.degreeOf (some 0) + Q.degreeOf (some 1) * (K + L) := by
  classical
  let fs := UniqueFactorizationMonoid.factors Q
  let T := fs.toFinset
  let grp : DifferentialPolynomial F 1 → Finset F[X] := fun g =>
    S.filter fun P => differentialSpecialization g P = 0
  have hcover : S ⊆ T.biUnion grp := by
    intro P hP
    obtain ⟨g, hg, hg0⟩ := exists_factor_of_specialization_eq_zero hQ (hS P hP)
    exact Finset.mem_biUnion.mpr ⟨g, Multiset.mem_toFinset.mpr hg,
      Finset.mem_filter.mpr ⟨hP, hg0⟩⟩
  have hne : ∀ g ∈ fs, g ≠ 0 := fun g hg =>
    (UniqueFactorizationMonoid.irreducible_of_factor g hg).ne_zero
  have hsplit := Finset.sum_filter_add_sum_filter_not T
    (fun g => g.degreeOf (some 1) = 0) (fun g => (grp g).card)
  have hY0 : ∑ g ∈ T, g.degreeOf (some 0) ≤ Q.degreeOf (some 0) :=
    (sum_toFinset_le_sum_map fs _).trans (degreeOf_eq_sum_factors (some 0) hQ).ge
  have hY1 : ∑ g ∈ T, g.degreeOf (some 1) ≤ Q.degreeOf (some 1) :=
    (sum_toFinset_le_sum_map fs _).trans (degreeOf_eq_sum_factors (some 1) hQ).ge
  have hfree : ∑ g ∈ T.filter (fun g => g.degreeOf (some 1) = 0), (grp g).card ≤
      Q.degreeOf (some 0) := by
    calc ∑ g ∈ T.filter (fun g => g.degreeOf (some 1) = 0), (grp g).card
        ≤ ∑ g ∈ T.filter (fun g => g.degreeOf (some 1) = 0), g.degreeOf (some 0) := by
          refine Finset.sum_le_sum fun g hg => ?_
          obtain ⟨hgT, hg1⟩ := Finset.mem_filter.mp hg
          exact card_solutions_le_of_derivativeFree (hne g (Multiset.mem_toFinset.mp hgT)) hg1
            (grp g) fun P hP => (Finset.mem_filter.mp hP).2
      _ ≤ ∑ g ∈ T, g.degreeOf (some 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
      _ ≤ Q.degreeOf (some 0) := hY0
  let Tp := T.filter fun g => ¬ g.degreeOf (some 1) = 0
  have hcount : Tp.card ≤ Q.degreeOf (some 1) := by
    calc Tp.card = ∑ g ∈ Tp, 1 := by simp
      _ ≤ ∑ g ∈ Tp, g.degreeOf (some 1) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have := (Finset.mem_filter.mp hg).2
          omega
      _ ≤ ∑ g ∈ T, g.degreeOf (some 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
      _ ≤ Q.degreeOf (some 1) := hY1
  have hv : ∑ g ∈ Tp, g.degreeOf (some 1) ≤ Q.degreeOf (some 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)).trans hY1
  have hb : ∑ g ∈ Tp, g.degreeOf (some 0) ≤ Q.degreeOf (some 0) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)).trans hY0
  have hpos : ∑ g ∈ Tp, (grp g).card ≤
      Q.degreeOf (some 0) + Q.degreeOf (some 1) * (K + L) := by
    calc ∑ g ∈ Tp, (grp g).card
        ≤ ∑ g ∈ Tp, (g.degreeOf (some 1) * K + g.degreeOf (some 0) + L) := by
          refine Finset.sum_le_sum fun g hg => ?_
          obtain ⟨hgT, hg1⟩ := Finset.mem_filter.mp hg
          exact hgroup g (Multiset.mem_toFinset.mp hgT) (Nat.pos_of_ne_zero hg1)
      _ = (∑ g ∈ Tp, g.degreeOf (some 1)) * K + ∑ g ∈ Tp, g.degreeOf (some 0) + Tp.card * L := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul]
          simp
      _ ≤ Q.degreeOf (some 1) * K + Q.degreeOf (some 0) + Q.degreeOf (some 1) * L := by
          gcongr
      _ = Q.degreeOf (some 0) + Q.degreeOf (some 1) * (K + L) := by ring
  calc S.card ≤ (T.biUnion grp).card := Finset.card_le_card hcover
    _ ≤ ∑ g ∈ T, (grp g).card := Finset.card_biUnion_le
    _ = _ := hsplit.symm
    _ ≤ Q.degreeOf (some 0) + (Q.degreeOf (some 0) + Q.degreeOf (some 1) * (K + L)) :=
        Nat.add_le_add hfree hpos
    _ = 2 * Q.degreeOf (some 0) + Q.degreeOf (some 1) * (K + L) := by ring

/-- A divisor of a member of the interpolation space lies in the space. -/
theorem mem_primeFirstOrderSpace_of_dvd {w D s : ℕ} (hw : 2 ≤ w) {Q g : DifferentialPolynomial F 1}
    (hQ : Q ∈ primeFirstOrderSpace F w D s) (hQ0 : Q ≠ 0) (hg : g ∣ Q) :
    g ∈ primeFirstOrderSpace F w D s := by
  have hQs := (mem_primeFirstOrderSpace_iff hw).mp hQ
  obtain ⟨u0, hu0⟩ := MvPolynomial.support_nonempty.mpr hQ0
  have hDpos : 0 < D := (Nat.zero_le _).trans_lt (hQs u0 hu0).2
  have hQw : MvPolynomial.weightedTotalDegree (differentialWeight w) Q < D := by
    unfold MvPolynomial.weightedTotalDegree
    rw [Finset.sup_lt_iff hDpos]
    exact fun u hu => (hQs u hu).2
  have hQd : Q.degreeOf (some 1) ≤ s :=
    MvPolynomial.degreeOf_le_iff.mpr fun u hu => (hQs u hu).1
  obtain ⟨c, rfl⟩ := hg
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hQ0
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hQ0
  have hgw := MvPolynomial.weightedTotalDegree_le_of_dvd (differentialWeight w) (dvd_mul_right g c)
    hQ0
  rw [MvPolynomial.degreeOf_mul_eq hg0 hc0] at hQd
  rw [mem_primeFirstOrderSpace_iff hw]
  intro u hu
  have hu1 := MvPolynomial.le_degreeOf_of_mem_support (some 1) hu
  have hu2 : u.weight (differentialWeight w) ≤
      MvPolynomial.weightedTotalDegree (differentialWeight w) g :=
    Finset.le_sup (f := fun v => v.weight (differentialWeight w)) hu
  exact ⟨by omega, by omega⟩

/-- The `Y₀`-degree of a member of the interpolation space is at most `⌊(D - 1) / w⌋`. -/
theorem degreeOf_some_zero_le {w D s : ℕ} (hw : 2 ≤ w) {Q : DifferentialPolynomial F 1}
    (hQ : Q ∈ primeFirstOrderSpace F w D s) : Q.degreeOf (some 0) ≤ (D - 1) / w := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro u hu
  have h := ((mem_primeFirstOrderSpace_iff hw).mp hQ u hu).2
  rw [weight_differentialWeight_d1] at h
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h2 : w * u (some 0) < D :=
    lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) h
  rw [mul_comm]
  exact Nat.le_sub_one_of_lt h2

/-- The derivative degree of a member of the interpolation space is at most `s`. -/
theorem degreeOf_some_one_le {w D s : ℕ} (hw : 2 ≤ w) {Q : DifferentialPolynomial F 1}
    (hQ : Q ∈ primeFirstOrderSpace F w D s) : Q.degreeOf (some 1) ≤ s :=
  MvPolynomial.degreeOf_le_iff.mpr fun u hu => ((mem_primeFirstOrderSpace_iff hw).mp hQ u hu).1

/-! ### The reduction to heavy factors -/

open Classical in
/-- **The remaining hypothesis.** Every irreducible equation of the interpolation space with
positive derivative degree that is not light (`wdeg g - (w - 1) + c > t`) carries at most `L`
polynomials of degree at most `w` with at least `t` agreements. The written secondary
interpolation and site-cost rows prove such bounds (over the algebraic closure, which implies the
statement over the base field with `L` multiplied by at most the derivative degree). -/
def HeavyGroupBound {n : ℕ} (domain : Fin n ↪ F) (received : Fin n → F)
    (w D s t c L : ℕ) : Prop :=
  ∀ g : DifferentialPolynomial F 1, Irreducible g → g ∈ primeFirstOrderSpace F w D s →
    0 < jetDegree g 1 → t < differentialWeightedDegree w g - (w - 1) + c →
    ∀ S : Finset F[X], (∀ P ∈ S, P.natDegree ≤ w ∧ t ≤ (agreeSet domain received P).card ∧
      differentialSpecialization g P = 0) → S.card ≤ L

open Classical in
/-- **Reduction of the rate-1/2 chain to heavy factors.** With a primary surplus, light-factor
counting and the heavy-factor group bound, every list of polynomials of degree at most `w` with
at least `t` agreements has at most `2 ⌊(D - 1)/w⌋ + s ((s + 1) n / (2 c) + 1 + L)` members. -/
theorem list_card_le_of_heavyGroupBound {n w D s m t c L : ℕ} (hw : 2 ≤ w) (hc : 0 < c)
    (domain : Fin n ↪ F) (received : Fin n → F)
    (hchar : ∀ k : ℕ, 1 ≤ k → k ≤ max w s → (k : F) ≠ 0)
    (hsurplus : n * exactRankD1 m s w D < exactDimD1 w D s) (hD : D ≤ m * t)
    (hheavy : HeavyGroupBound domain received w D s t c L)
    (S : Finset F[X])
    (hS : ∀ P ∈ S, P.natDegree ≤ w ∧ t ≤ (agreeSet domain received P).card) :
    S.card ≤ 2 * ((D - 1) / w) + s * ((s + 1) * n / (2 * c) + 1 + L) := by
  obtain ⟨Q, hQ0, hQ, hcon⟩ := exists_primary (ι := Fin n) hw (fun i => domain i) received
    (by simpa using hsurplus)
  have hSQ : ∀ P ∈ S, differentialSpecialization Q P = 0 := by
    intro P hP
    refine primary_vanishes hw (fun i => domain i) received domain.injective hQ hcon P (hS P hP).1
      (agreeSet domain received P) (fun i hi => (Finset.mem_filter.mp hi).2) ?_
    exact hD.trans (Nat.mul_le_mul_left m (hS P hP).2)
  let K := (s + 1) * n / (2 * c) + 1
  have hcharw : ∀ k : ℕ, 2 ≤ k → k ≤ w → (k : F) ≠ 0 := fun k hk hkw =>
    hchar k (by omega) (le_max_of_le_left hkw)
  have hK : (s + 1) * n < K * (2 * c) := by
    have := Nat.lt_div_mul_add (a := (s + 1) * n) (show 0 < 2 * c by omega)
    simp only [K]
    nlinarith
  have hbound := card_le_of_factor_bounds hQ0 S hSQ K L ?_
  · have h0 := degreeOf_some_zero_le hw hQ
    have h1 := degreeOf_some_one_le hw hQ
    calc S.card ≤ 2 * Q.degreeOf (some 0) + Q.degreeOf (some 1) * (K + L) := hbound
      _ ≤ 2 * ((D - 1) / w) + s * (K + L) := by gcongr
  · intro g hg hg1
    have hgirr := UniqueFactorizationMonoid.irreducible_of_factor g hg
    have hgD : g ∈ primeFirstOrderSpace F w D s :=
      mem_primeFirstOrderSpace_of_dvd hw hQ hQ0 (UniqueFactorizationMonoid.dvd_of_mem_factors hg)
    have hgs : g.degreeOf (some 1) ≤ s := degreeOf_some_one_le hw hgD
    let G := S.filter fun P => differentialSpecialization g P = 0
    have hG : ∀ P ∈ G, P.natDegree ≤ w ∧ t ≤ (agreeSet domain received P).card ∧
        differentialSpecialization g P = 0 := by
      intro P hP
      obtain ⟨hPS, hz⟩ := Finset.mem_filter.mp hP
      exact ⟨(hS P hPS).1, (hS P hPS).2, hz⟩
    by_cases hlight : differentialWeightedDegree w g - (w - 1) + c ≤ t
    · have hL := light_card_le domain received hcharw (g.degreeOf (some 1)) g hgirr.ne_zero le_rfl
        (fun k hk hkv => hchar k hk (le_max_of_le_right (hkv.trans hgs))) c hlight G hG
      change 2 * (G.card * c) ≤ g.degreeOf (some 1) * (g.degreeOf (some 1) + 1) * n +
        2 * (g.degreeOf (some 0) * c) at hL
      have hv1 : g.degreeOf (some 1) * (g.degreeOf (some 1) + 1) * n ≤
          g.degreeOf (some 1) * ((s + 1) * n) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n (by omega))
      have hv2 : g.degreeOf (some 1) * ((s + 1) * n) ≤ g.degreeOf (some 1) * (K * (2 * c)) :=
        Nat.mul_le_mul_left _ hK.le
      have hmain : G.card * (2 * c) ≤ (g.degreeOf (some 1) * K + g.degreeOf (some 0)) * (2 * c) := by
        nlinarith
      have := Nat.le_of_mul_le_mul_right hmain (by omega)
      change G.card ≤ _
      omega
    · have := hheavy g hgirr hgD hg1 (by omega) G hG
      change G.card ≤ _
      omega

/-! ### From polynomial lists to list sizes -/

/-- Every listed codeword of a Reed-Solomon code is the evaluation of a polynomial of degree at
most `k - 1` with at least `n - e` agreements. A polynomial bound on such lists bounds `Lambda`. -/
theorem lambda_le_of_poly_bound {n k e B : ℕ} (hk : 0 < k) (domain : Fin n ↪ F)
    (hpoly : ∀ (received : Fin n → F) (S : Finset F[X]),
      (∀ P ∈ S, P.natDegree ≤ k - 1 ∧ n - e ≤ (agreeSet domain received P).card) → S.card ≤ B) :
    Lambda (ReedSolomon.code domain k : Set (Fin n → F)) ((e : ℝ) / n) ≤ (B : ℕ∞) := by
  classical
  apply Lambda_le_of_forall_finset_card_le
  intro y T hT
  have hpoly_of (c : Fin n → F) (hc : c ∈ T) :
      ∃ P : F[X], P.degree < k ∧ ∀ i, P.eval (domain i) = c i :=
    ReedSolomon.mem_code_iff_eval.mp (mem_closeCodewordsRel_iff.mp (hT c hc)).1
  choose! toP htoP using hpoly_of
  have hinj : Set.InjOn toP (T : Set (Fin n → F)) := by
    intro c hc c' hc' h
    funext i
    rw [← (htoP c hc).2 i, ← (htoP c' hc').2 i, h]
  have himg := hpoly y (T.image toP) (by
    intro P hP
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hdeg, heval⟩ := htoP c hc
    refine ⟨?_, ?_⟩
    · by_cases h0 : toP c = 0
      · rw [h0]; simp
      · have := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg
        omega
    · rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · simp [hn0]
      have hd := (mem_closeCodewordsRel_iff.mp (hT c hc)).2
      have hn : (0 : ℝ) < n := by exact_mod_cast hnpos
      rw [relHammingDist_coe, Fintype.card_fin, div_le_div_iff_of_pos_right hn] at hd
      have hdist : hammingDist y c ≤ e := by exact_mod_cast hd
      have hsum := agree_add_hammingDist (u := c) (v := y)
      rw [Fintype.card_fin, hammingDist_comm] at hsum
      have hag : (agreeSet domain y (toP c)).card = agree c y := by
        unfold agreeSet agree
        congr 1
        ext i
        simp [Finset.mem_filter, heval i]
      omega)
  rwa [Finset.card_image_of_injOn hinj] at himg

/-- An interleaving of width zero has lists of size at most one. -/
theorem atErrors_width_zero (domain : Fin 1073741824 ↪ F) {k e B : ℕ} (hB : 1 ≤ B) :
    _root_.ProximityGap.InterleavedListJohnsonRank.AtErrors domain 0 k e B := by
  unfold _root_.ProximityGap.InterleavedListJohnsonRank.AtErrors
  refine le_trans ?_ (by exact_mod_cast hB : ((1 : ℕ) : ℕ∞) ≤ (B : ℕ∞))
  apply Lambda_le_of_forall_finset_card_le
  intro f T _
  exact Finset.card_le_one.mpr fun a _ b _ => funext fun i => funext fun j => Fin.elim0 j

/-- A prime above `w` makes every positive integer up to `w` a unit. -/
theorem natCast_ne_zero_of_lt_prime {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

/-! ### Production parameters at length `2³⁰` and rate `1/2` -/

/-- Primary surplus for the first-prime chain (order `15`, derivative degree `3`, agreement
`754,368,056`, that is `319,373,768` errors). -/
theorem first_chain_surplus :
    1073741824 * exactRankD1 15 3 536870911 (15 * 754368056) <
      exactDimD1 536870911 (15 * 754368056) 3 := by decide

/-- Primary surplus for the second-prime chain (order `16`, derivative degree `4`, agreement
`752,693,019`, that is `321,048,805` errors). -/
theorem second_chain_surplus :
    1073741824 * exactRankD1 16 4 536870911 (16 * 752693019) <
      exactDimD1 536870911 (16 * 752693019) 4 := by decide

open Classical in
/-- **Production primary, first chain** (every field, every injective domain, every received word):
one nonzero equation of derivative degree at most `3` and weighted degree below `15 t` is solved
by every polynomial of degree below `2²⁹` with at least `t = 754,368,056` agreements. This is
`319,373,768` errors, `4,882,069` beyond the Johnson count. -/
theorem first_prime_primary (domain : Fin 1073741824 ↪ F) (received : Fin 1073741824 → F) :
    ∃ Q : DifferentialPolynomial F 1, Q ≠ 0 ∧
      Q ∈ primeFirstOrderSpace F 536870911 (15 * 754368056) 3 ∧
      ∀ P : F[X], P.natDegree ≤ 536870911 →
        754368056 ≤ (agreeSet domain received P).card → differentialSpecialization Q P = 0 := by
  obtain ⟨Q, hQ0, hQ, hcon⟩ := exists_primary (ι := Fin 1073741824) (w := 536870911)
    (D := 15 * 754368056) (s := 3) (m := 15) (by decide)
    (fun i => domain i) received (by rw [Fintype.card_fin]; exact first_chain_surplus)
  exact ⟨Q, hQ0, hQ, fun P hP hag => primary_vanishes (w := 536870911) (D := 15 * 754368056)
    (s := 3) (m := 15) (by decide) (fun i => domain i) received
    domain.injective hQ hcon P hP (agreeSet domain received P)
    (fun i hi => (Finset.mem_filter.mp hi).2) (by omega)⟩

open Classical in
/-- **Production primary, second chain**: derivative degree at most `4`, weighted degree below
`16 t`, agreement `t = 752,693,019` (`321,048,805` errors). -/
theorem second_prime_primary (domain : Fin 1073741824 ↪ F) (received : Fin 1073741824 → F) :
    ∃ Q : DifferentialPolynomial F 1, Q ≠ 0 ∧
      Q ∈ primeFirstOrderSpace F 536870911 (16 * 752693019) 4 ∧
      ∀ P : F[X], P.natDegree ≤ 536870911 →
        752693019 ≤ (agreeSet domain received P).card → differentialSpecialization Q P = 0 := by
  obtain ⟨Q, hQ0, hQ, hcon⟩ := exists_primary (ι := Fin 1073741824) (w := 536870911)
    (D := 16 * 752693019) (s := 4) (m := 16) (by decide)
    (fun i => domain i) received (by rw [Fintype.card_fin]; exact second_chain_surplus)
  exact ⟨Q, hQ0, hQ, fun P hP hag => primary_vanishes (w := 536870911) (D := 16 * 752693019)
    (s := 4) (m := 16) (by decide) (fun i => domain i) received
    domain.injective hQ hcon P hP (agreeSet domain received P)
    (fun i hi => (Finset.mem_filter.mp hi).2) (by omega)⟩

local instance : Fact (Nat.Prime ArkLib.ProximityGap.PrizeShapePrimeP30.P) :=
  ⟨ArkLib.ProximityGap.PrizeShapePrimeP30.prime_P⟩
local instance : Fact (Nat.Prime ArkLib.ProximityGap.PrizeShapePrimeP30Second.P) :=
  ⟨ArkLib.ProximityGap.PrizeShapePrimeP30Second.prime_P⟩

/-- Interleaved lists at a named prime follow from the scalar polynomial-list bound. -/
theorem atErrors_of_poly_bound {p : ℕ} [Fact p.Prime] (hp : p < 2 ^ 256)
    (domain : Fin 1073741824 ↪ ZMod p) {k e : ℕ} (hk : 0 < k) (hB : 1 ≤ p / 2 ^ 128)
    (hpoly : ∀ (received : Fin 1073741824 → ZMod p) (S : Finset (ZMod p)[X]),
      (∀ P ∈ S, P.natDegree ≤ k - 1 ∧ 1073741824 - e ≤ (agreeSet domain received P).card) →
        S.card ≤ p / 2 ^ 128) (arity : ℕ) :
    _root_.ProximityGap.InterleavedListJohnsonRank.AtErrors domain arity k e (p / 2 ^ 128) := by
  have hscalar := lambda_le_of_poly_bound hk domain hpoly
  simp only [Nat.cast_ofNat] at hscalar
  rcases Nat.eq_zero_or_pos arity with h0 | hpos
  · subst h0
    exact atErrors_width_zero domain hB
  · unfold _root_.ProximityGap.InterleavedListJohnsonRank.AtErrors
    have : Nonempty (Fin arity) := ⟨⟨0, hpos⟩⟩
    have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
    have hiff := _root_.ProximityGap.InterleavedListProjection.prize_list_budget_iff (κ := Fin arity)
      (ReedSolomon.code domain k) ((e : ℝ) / 1073741824) (by rw [hcard]; exact hp)
    rw [hcard] at hiff
    exact hiff.mpr hscalar

open Classical in
/-- **CONDITIONAL first-prime floor `319,373,769`.** If every heavy factor carries at most
`355,816,774` list words (for every received word), then at the first named prime every closed
ball of radius `319,373,768 / 2³⁰` around any center contains at most `2³⁰ = ⌊P₁/2¹²⁸⌋` words of
every interleaving of the half-rate code on every injective length-`2³⁰` domain. -/
theorem first_prime_floor_of_heavyGroupBound
    (domain : Fin 1073741824 ↪ ZMod ArkLib.ProximityGap.PrizeShapePrimeP30.P)
    (hheavy : ∀ received, HeavyGroupBound domain received 536870911 (15 * 754368056) 3
      754368056 1024 355816774) (arity : ℕ) :
    _root_.ProximityGap.InterleavedListJohnsonRank.AtErrors domain arity 536870912 319373768
      (ArkLib.ProximityGap.PrizeShapePrimeP30.P / 2 ^ 128) := by
  have hP : ArkLib.ProximityGap.PrizeShapePrimeP30.P / 2 ^ 128 = 1073741824 := by decide
  refine atErrors_of_poly_bound (k := 536870912) (e := 319373768) (by decide) domain (by decide)
    (by rw [hP]; decide) ?_ arity
  intro received S hS
  have hchar : ∀ k : ℕ, 1 ≤ k → k ≤ max 536870911 3 →
      (k : ZMod ArkLib.ProximityGap.PrizeShapePrimeP30.P) ≠ 0 := fun k hk hkw =>
    natCast_ne_zero_of_lt_prime hk (lt_of_le_of_lt hkw (by decide))
  have h := list_card_le_of_heavyGroupBound (n := 1073741824) (w := 536870911)
    (D := 15 * 754368056) (s := 3) (m := 15) (t := 754368056) (c := 1024) (L := 355816774)
    (by decide) (by decide) domain received hchar first_chain_surplus le_rfl (hheavy received) S
    (fun P hP => ⟨(hS P hP).1, by have := (hS P hP).2; omega⟩)
  rw [hP]
  have hnum : 2 * ((15 * 754368056 - 1) / 536870911) +
      3 * ((3 + 1) * 1073741824 / (2 * 1024) + 1 + 355816774) ≤ 1073741824 := by decide
  omega

open Classical in
/-- **CONDITIONAL second-prime floor `319,373,769`.** The first-prime chain also applies at the
second named prime, whose budget is `2³¹`. If every heavy factor carries at most `713,730,715`
list words (for every received word), every closed ball of radius `319,373,768 / 2³⁰` contains at
most `2³¹ = ⌊P₂/2¹²⁸⌋` words of every interleaving, on every injective length-`2³⁰` domain. (The
written second-prime floor `321,048,806` uses a different, non-per-factor Darboux argument and is
not covered by this reduction.) -/
theorem second_prime_floor_of_heavyGroupBound
    (domain : Fin 1073741824 ↪ ZMod ArkLib.ProximityGap.PrizeShapePrimeP30Second.P)
    (hheavy : ∀ received, HeavyGroupBound domain received 536870911 (15 * 754368056) 3
      754368056 1024 713730715) (arity : ℕ) :
    _root_.ProximityGap.InterleavedListJohnsonRank.AtErrors domain arity 536870912 319373768
      (ArkLib.ProximityGap.PrizeShapePrimeP30Second.P / 2 ^ 128) := by
  have hP : ArkLib.ProximityGap.PrizeShapePrimeP30Second.P / 2 ^ 128 = 2147483648 := by decide
  refine atErrors_of_poly_bound (k := 536870912) (e := 319373768) (by decide) domain (by decide)
    (by rw [hP]; decide) ?_ arity
  intro received S hS
  have hchar : ∀ k : ℕ, 1 ≤ k → k ≤ max 536870911 3 →
      (k : ZMod ArkLib.ProximityGap.PrizeShapePrimeP30Second.P) ≠ 0 := fun k hk hkw =>
    natCast_ne_zero_of_lt_prime hk (lt_of_le_of_lt hkw (by decide))
  have h := list_card_le_of_heavyGroupBound (n := 1073741824) (w := 536870911)
    (D := 15 * 754368056) (s := 3) (m := 15) (t := 754368056) (c := 1024) (L := 713730715)
    (by decide) (by decide) domain received hchar first_chain_surplus le_rfl (hheavy received) S
    (fun P hP => ⟨(hS P hP).1, by have := (hS P hP).2; omega⟩)
  rw [hP]
  have hnum : 2 * ((15 * 754368056 - 1) / 536870911) +
      3 * ((3 + 1) * 1073741824 / (2 * 1024) + 1 + 713730715) ≤ 2147483648 := by decide
  omega

end ArkLib.ProximityGap.Frontier.HalfListKernelFloors

#print axioms ArkLib.ProximityGap.Frontier.HalfListKernelFloors.list_card_le_of_heavyGroupBound
#print axioms ArkLib.ProximityGap.Frontier.HalfListKernelFloors.light_card_le
#print axioms ArkLib.ProximityGap.Frontier.HalfListKernelFloors.first_prime_primary
#print axioms ArkLib.ProximityGap.Frontier.HalfListKernelFloors.second_prime_primary
#print axioms ArkLib.ProximityGap.Frontier.HalfListKernelFloors.first_prime_floor_of_heavyGroupBound
#print axioms ArkLib.ProximityGap.Frontier.HalfListKernelFloors.second_prime_floor_of_heavyGroupBound
