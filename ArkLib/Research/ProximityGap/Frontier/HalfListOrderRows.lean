/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.HalfListSecondaryStep
import ArkLib.Research.ProximityGap.Frontier.HalfListContactBudget
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev

/-!
# Rate-1/2 list floors: the site-cost rows of the secondary step

Input (b) of `half-list-kernel-floors.md` names three site-cost rows for the exact contact orders
`o_i` of an irreducible first-order equation `g` at the received points. The weighted row is
`HalfListContactBudget.group_contact_budget`. This module proves the other two and combines the
three.

* **Occupancy second moment** (`sum_occupancy_sq_le`, `sum_occupancy_sq_le'`). For a finite family
  `G` of polynomials of degree at most `w` and `n` distinct sites, the site occupancies
  `occ_i = #{P ∈ G : P(x_i) = y_i}` satisfy
  `∑_i occ_i² ≤ |G| (|G| - 1) w + ∑_{P ∈ G} #agreements(P) ≤ |G|² w + |G| n`:
  two distinct polynomials of degree at most `w` agree on at most `w` sites.
* **Pointwise order row** (`contactOrderAt_le_of_not_dvd`, `contactOrderAt_le_of_irreducible`).
  If `X - x` does not divide `g`, the contact order of `g` at `(x, y)` is at most
  `deg_{Y₀} g + deg_{Y₁} g`. An irreducible equation of positive derivative degree is never
  divisible by `X - x`, so the bound holds at every point.
* **Mean-order combination** (`sum_mul_sum_le_of_bounded`, `mean_contactOrder_le`). For a family
  `G` of solutions of `g` of degree at most `w` with at least `t` agreements each and nonzero
  separant specialization,
  `|G| t ∑_i (o_i - 1) ≤ n |G| (wdeg g - (w - 1)) + (K/2) n √(n (|G|² w + |G| n) - (|G| t)²)`
  with `K = deg_{Y₀} g + deg_{Y₁} g - 1`.

Nothing here proves `HalfListKernelFloors.HeavyGroupBound`. The combination bounds the mean of
the contact orders; the surplus hypothesis of
`HalfListSecondaryStep.group_card_le_of_secondary_surplus` is a sum of a function of the
individual orders that is not concave, so a further argument is needed to pass from the mean to
the surplus.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.HalfListOrderRows

local notation:9000 R "[X]" => Polynomial R

open Polynomial

section Occupancy

variable {F ι : Type*} [Field F] [Fintype ι]

open Classical in
/-- Two distinct polynomials of degree at most `w` take a common prescribed value on at most `w`
of the distinct sites. -/
theorem card_common_agreements_le (centers received : ι → F)
    (hcenters : Function.Injective centers) {w : ℕ} {P P' : F[X]} (hP : P.natDegree ≤ w)
    (hP' : P'.natDegree ≤ w) (hne : P ≠ P') :
    (Finset.univ.filter fun i => P.eval (centers i) = received i ∧
      P'.eval (centers i) = received i).card ≤ w := by
  have hsub : P - P' ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - P').natDegree ≤ w :=
    (Polynomial.natDegree_sub_le P P').trans (max_le hP hP')
  calc (Finset.univ.filter fun i => P.eval (centers i) = received i ∧
        P'.eval (centers i) = received i).card
      ≤ (P - P').roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn centers (fun i hi => ?_) (hcenters.injOn)
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_coe, Multiset.mem_toFinset]
        rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, h1, h2, sub_self]
    _ ≤ Multiset.card (P - P').roots := Multiset.toFinset_card_le _
    _ ≤ (P - P').natDegree := Polynomial.card_roots' _
    _ ≤ w := hdeg

open Classical in
/-- **Occupancy second moment.** -/
theorem sum_occupancy_sq_le (centers received : ι → F) (hcenters : Function.Injective centers)
    {w : ℕ} (G : Finset F[X]) (hG : ∀ P ∈ G, P.natDegree ≤ w) :
    ∑ i, (G.filter fun P => P.eval (centers i) = received i).card ^ 2 ≤
      G.card * (G.card - 1) * w +
        ∑ P ∈ G, (Finset.univ.filter fun i => P.eval (centers i) = received i).card := by
  have hsq : ∀ i, (G.filter fun P => P.eval (centers i) = received i).card ^ 2 =
      ∑ P ∈ G, ∑ P' ∈ G, if P.eval (centers i) = received i ∧ P'.eval (centers i) = received i
        then 1 else 0 := by
    intro i
    rw [sq, Finset.card_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun P' _ => ?_
    by_cases h1 : P.eval (centers i) = received i <;>
      by_cases h2 : P'.eval (centers i) = received i <;> simp [h1, h2]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∀ P ∈ G, ∑ i, ∑ P' ∈ G,
      (if P.eval (centers i) = received i ∧ P'.eval (centers i) = received i then 1 else 0) ≤
      (G.card - 1) * w +
        (Finset.univ.filter fun i => P.eval (centers i) = received i).card := by
    intro P hP
    rw [Finset.sum_comm]
    rw [← Finset.sum_erase_add _ _ hP]
    refine Nat.add_le_add ?_ ?_
    · calc ∑ P' ∈ G.erase P, ∑ i,
            (if P.eval (centers i) = received i ∧ P'.eval (centers i) = received i then 1 else 0)
          ≤ ∑ _P' ∈ G.erase P, w := by
            refine Finset.sum_le_sum fun P' hP' => ?_
            rw [← Finset.card_filter]
            exact card_common_agreements_le centers received hcenters (hG P hP)
              (hG P' (Finset.mem_of_mem_erase hP')) (Finset.ne_of_mem_erase hP').symm
        _ = (G.card - 1) * w := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hP, smul_eq_mul]
    · rw [← Finset.card_filter]
      refine Finset.card_le_card fun i hi => ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
  calc ∑ P ∈ G, ∑ i, ∑ P' ∈ G,
        (if P.eval (centers i) = received i ∧ P'.eval (centers i) = received i then 1 else 0)
      ≤ ∑ P ∈ G, ((G.card - 1) * w +
          (Finset.univ.filter fun i => P.eval (centers i) = received i).card) :=
        Finset.sum_le_sum hinner
    _ = G.card * (G.card - 1) * w +
        ∑ P ∈ G, (Finset.univ.filter fun i => P.eval (centers i) = received i).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_assoc]

open Classical in
/-- The coarse form `∑ occ² ≤ |G|² w + |G| n`. -/
theorem sum_occupancy_sq_le' (centers received : ι → F) (hcenters : Function.Injective centers)
    {w : ℕ} (G : Finset F[X]) (hG : ∀ P ∈ G, P.natDegree ≤ w) :
    ∑ i, (G.filter fun P => P.eval (centers i) = received i).card ^ 2 ≤
      G.card ^ 2 * w + G.card * Fintype.card ι := by
  refine (sum_occupancy_sq_le centers received hcenters G hG).trans ?_
  refine Nat.add_le_add ?_ ?_
  · rw [sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · calc ∑ P ∈ G, (Finset.univ.filter fun i => P.eval (centers i) = received i).card
        ≤ ∑ _P ∈ G, Fintype.card ι := Finset.sum_le_sum fun P _ => Finset.card_le_univ _
      _ = G.card * Fintype.card ι := by rw [Finset.sum_const, smul_eq_mul]

end Occupancy


/-! ### The pointwise order row -/

section Pointwise

open PolynomialDifferential ReedSolomon.HiddenDerivative
open ArkLib.ProximityGap.Frontier.PrimeHDQuotientContact
open ArkLib.ProximityGap.Frontier.HalfListSecondaryStep

variable {F : Type*} [Field F]

/-- `F[U][Y][T]`: the outer variable is `T`, the middle one `Y`, the inner one `U`. -/
private abbrev TYU (F : Type*) [Field F] := Polynomial (Polynomial (Polynomial F))

/-- `T ↦ T`, `E ↦ U - Y`, `Y ↦ Y`. -/
private noncomputable def theta : LocalPolynomial F 1 →ₐ[F] TYU F :=
  MvPolynomial.aeval fun v : LocalVariable 1 => match v with
    | none => (Polynomial.X : TYU F)
    | some none => Polynomial.C (Polynomial.C Polynomial.X - Polynomial.X)
    | some (some _) => Polynomial.C Polynomial.X

/-- `X ↦ x + T`, `Y₀ ↦ y + T U`, `Y₁ ↦ Y`. -/
private noncomputable def rho (x y : F) : DifferentialPolynomial F 1 →ₐ[F] TYU F :=
  MvPolynomial.aeval fun v : JetVariable 1 => match v with
    | none => (Polynomial.C (Polynomial.C (Polynomial.C x)) + Polynomial.X : TYU F)
    | some j => if j = 0 then
        Polynomial.C (Polynomial.C (Polynomial.C y)) + Polynomial.X *
          Polynomial.C (Polynomial.C Polynomial.X)
      else Polynomial.C Polynomial.X

private theorem theta_comp_unscaled (x y : F) (g : DifferentialPolynomial F 1) :
    theta (unscaledLocalSubstitution 1 x y g) = rho x y g := by
  have h : (theta (F := F)).comp (unscaledLocalSubstitution 1 x y) = rho x y := by
    apply MvPolynomial.algHom_ext
    rintro (_ | j)
    · simp [theta, rho, localT]
    · fin_cases j
      · simp [theta, rho, localCorrection, localT, localE, localAux, localY]
        ring
      · have h1 : unscaledLocalSubstitution 1 x y (MvPolynomial.X (some (1 : Fin 2))) =
            (MvPolynomial.X (localY 0) : LocalPolynomial F 1) := by
          simp only [unscaledLocalSubstitution, MvPolynomial.bind₁_X_right, unscaledLocalImage]
          rfl
        show theta (unscaledLocalSubstitution 1 x y (MvPolynomial.X (some (1 : Fin 2)))) =
          rho x y (MvPolynomial.X (some (1 : Fin 2)))
        rw [h1]
        simp [theta, rho, localY]
  exact AlgHom.congr_fun h g

private theorem theta_monomial (e : LocalVariable 1 →₀ ℕ) (c : F) :
    theta (MvPolynomial.monomial e c) =
      Polynomial.C (Polynomial.C (Polynomial.C c) *
        (Polynomial.C Polynomial.X - Polynomial.X) ^ e (some none) *
          Polynomial.X ^ e (some (some 0))) * Polynomial.X ^ e none := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod,
    Fintype.prod_option, Fintype.prod_option, Fin.prod_univ_one]
  simp only [map_pow, theta, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]
  simp only [Polynomial.C_mul, Polynomial.C_pow]
  ring

/-- Step A: contact order at least `m` forces divisibility of the `T`-coefficients. -/
private theorem pow_dvd_coeff_theta {f : LocalPolynomial F 1} {m : ℕ}
    (hf : ∀ e ∈ f.support, m ≤ e (localT 1) + e (localE 1)) (i : ℕ) :
    (Polynomial.C Polynomial.X - Polynomial.X : Polynomial (Polynomial F)) ^ (m - i) ∣
      (theta f).coeff i := by
  have hsum : theta f = ∑ e ∈ f.support, theta (MvPolynomial.monomial e (f.coeff e)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hsum, Polynomial.finsetSum_coeff]
  refine Finset.dvd_sum fun e he => ?_
  rw [theta_monomial, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hi
  · have hle : m - i ≤ e (some none) := by
      have := hf e he
      simp only [localT, localE, localAux] at this
      omega
    refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _
    exact pow_dvd_pow _ hle
  · exact dvd_zero _

private theorem rho_monomial (x y : F) (u : JetVariable 1 →₀ ℕ) (c : F) :
    rho x y (MvPolynomial.monomial u c) =
      Polynomial.map Polynomial.C (Polynomial.C (Polynomial.C c) *
        (Polynomial.C (Polynomial.C x) + Polynomial.X) ^ u none *
          (Polynomial.C (Polynomial.C y) + Polynomial.X * Polynomial.C Polynomial.X) ^
            u (some 0)) * Polynomial.C (Polynomial.X ^ u (some 1)) := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod,
    Fintype.prod_option, Fin.prod_univ_two]
  simp only [map_pow, rho, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, one_ne_zero, ite_false, ite_true,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_X]
  ring

/-- Step C: the `T`-coefficients of `g(x + T, y + T U, Y)` have `Y`-degree at most the derivative
degree of `g`. -/
private theorem natDegree_coeff_rho_le (x y : F) (g : DifferentialPolynomial F 1) (i : ℕ) :
    ((rho x y g).coeff i).natDegree ≤ g.degreeOf (some 1) := by
  have hsum : rho x y g = ∑ u ∈ g.support, rho x y (MvPolynomial.monomial u (g.coeff u)) := by
    conv_lhs => rw [g.as_sum]
    rw [map_sum]
  rw [hsum, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
  rw [rho_monomial, Polynomial.coeff_mul_C, Polynomial.coeff_map]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  exact MvPolynomial.le_degreeOf_of_mem_support (some 1) hu

/-- Step D. -/
private theorem X_pow_dvd_rho (x y : F) {g : DifferentialPolynomial F 1} {m : ℕ}
    (hm : ∀ e ∈ (unscaledLocalSubstitution 1 x y g).support,
      m ≤ e (localT 1) + e (localE 1)) :
    (Polynomial.X : TYU F) ^ (m - g.degreeOf (some 1)) ∣ rho x y g := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  by_contra hne
  have hdvd := pow_dvd_coeff_theta hm d
  rw [theta_comp_unscaled] at hdvd
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd hne
  have hneg : (Polynomial.C Polynomial.X - Polynomial.X : Polynomial (Polynomial F)) =
      -(Polynomial.X - Polynomial.C Polynomial.X) := by ring
  rw [Polynomial.natDegree_pow, hneg, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C,
    mul_one] at hdeg
  have := natDegree_coeff_rho_le x y g d
  omega

/-- `F[Y][T][Z]`: the outer variable is `Z`, the middle one `T`, the inner one `Y`. -/
private abbrev ZTY (F : Type*) [Field F] := Polynomial (Polynomial (Polynomial F))

/-- `X ↦ x + T`, `Y₀ ↦ y + Z`, `Y₁ ↦ Y`. -/
private noncomputable def rho₂ (x y : F) : DifferentialPolynomial F 1 →ₐ[F] ZTY F :=
  MvPolynomial.aeval fun v : JetVariable 1 => match v with
    | none => (Polynomial.C (Polynomial.C (Polynomial.C x) + Polynomial.X) : ZTY F)
    | some j => if j = 0 then
        Polynomial.C (Polynomial.C (Polynomial.C y)) + Polynomial.X
      else Polynomial.C (Polynomial.C Polynomial.X)

/-- Reordering of variables `F[U][Y][T] → F[Y][T][U]`. -/
private noncomputable def sw : TYU F →+* ZTY F :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom
        ((Polynomial.C : Polynomial (Polynomial F) →+* ZTY F).comp
          ((Polynomial.C : Polynomial F →+* Polynomial (Polynomial F)).comp Polynomial.C))
        (Polynomial.X : ZTY F))
      (Polynomial.C (Polynomial.C Polynomial.X)))
    (Polynomial.C Polynomial.X)

private theorem sw_rho (x y : F) (g : DifferentialPolynomial F 1) :
    sw (rho x y g) = (rho₂ x y g).comp (Polynomial.C Polynomial.X * Polynomial.X) := by
  have h : (sw (F := F)).comp (rho x y).toRingHom =
      (Polynomial.compRingHom (Polynomial.C Polynomial.X * Polynomial.X : ZTY F)).comp
        (rho₂ x y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp [sw, rho, rho₂]
    · rcases v with _ | j
      · simp [sw, rho, rho₂]
      · fin_cases j <;> simp [sw, rho, rho₂]
  exact RingHom.congr_fun h g

private theorem rho₂_monomial (x y : F) (u : JetVariable 1 →₀ ℕ) (c : F) :
    rho₂ x y (MvPolynomial.monomial u c) =
      Polynomial.C (Polynomial.C (Polynomial.C c) *
        (Polynomial.C (Polynomial.C x) + Polynomial.X) ^ u none *
          Polynomial.C Polynomial.X ^ u (some 1)) *
        (Polynomial.X + Polynomial.C (Polynomial.C (Polynomial.C y))) ^ u (some 0) := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod,
    Fintype.prod_option, Fin.prod_univ_two]
  simp only [map_pow, rho₂, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, one_ne_zero, ite_false, ite_true,
    Polynomial.C_mul]
  ring

/-- The `Z`-degree of `g(x + T, y + Z, Y)` is at most the `Y₀`-degree of `g`. -/
private theorem natDegree_rho₂_le (x y : F) (g : DifferentialPolynomial F 1) :
    (rho₂ x y g).natDegree ≤ g.degreeOf (some 0) := by
  have hsum : rho₂ x y g = ∑ u ∈ g.support, rho₂ x y (MvPolynomial.monomial u (g.coeff u)) := by
    conv_lhs => rw [g.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
  rw [rho₂_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_pow_le.trans ?_
  rw [Polynomial.natDegree_X_add_C, mul_one]
  exact MvPolynomial.le_degreeOf_of_mem_support (some 0) hu

/-- `X ↦ x`, `Y₀ ↦ y + Z`, `Y₁ ↦ Y`, into `F[Y][Z]`. -/
private noncomputable def eps (x y : F) :
    DifferentialPolynomial F 1 →ₐ[F] Polynomial (Polynomial F) :=
  MvPolynomial.aeval fun v : JetVariable 1 => match v with
    | none => (Polynomial.C (Polynomial.C x) : Polynomial (Polynomial F))
    | some j => if j = 0 then Polynomial.C (Polynomial.C y) + Polynomial.X
      else Polynomial.C Polynomial.X

private theorem eps_eq_map_rho₂ (x y : F) (g : DifferentialPolynomial F 1) :
    eps x y g = (rho₂ x y g).map (Polynomial.evalRingHom (0 : Polynomial F)) := by
  have h : (eps x y).toRingHom =
      (Polynomial.mapRingHom (Polynomial.evalRingHom (0 : Polynomial F))).comp
        (rho₂ x y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp [eps, rho₂]
    · rcases v with _ | j
      · simp [eps, rho₂]
      · fin_cases j <;> simp [eps, rho₂]
  exact RingHom.congr_fun h g

/-- The inverse direction `Z ↦ Y₀ - y`, `Y ↦ Y₁`. -/
private noncomputable def epsInv (y : F) :
    Polynomial (Polynomial F) →+* DifferentialPolynomial F 1 :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (MvPolynomial.C : F →+* DifferentialPolynomial F 1)
      (MvPolynomial.X (some 1)))
    (MvPolynomial.X (some 0) - MvPolynomial.C y)

private theorem X_sub_C_dvd_sub_epsInv_eps (x y : F) (g : DifferentialPolynomial F 1) :
    (MvPolynomial.X none - MvPolynomial.C x : DifferentialPolynomial F 1) ∣
      g - epsInv y (eps x y g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [eps, epsInv]
  | add p q hp hq =>
    have : p + q - epsInv y (eps x y (p + q)) =
        (p - epsInv y (eps x y p)) + (q - epsInv y (eps x y q)) := by
      rw [map_add, map_add]; ring
    rw [this]
    exact dvd_add hp hq
  | mul_X p i hp =>
    have hX : (MvPolynomial.X none - MvPolynomial.C x : DifferentialPolynomial F 1) ∣
        MvPolynomial.X i - epsInv y (eps x y (MvPolynomial.X i)) := by
      rcases i with _ | j
      · simp [eps, epsInv]
      · fin_cases j <;> simp [eps, epsInv]
    have : p * MvPolynomial.X i - epsInv y (eps x y (p * MvPolynomial.X i)) =
        (p - epsInv y (eps x y p)) * MvPolynomial.X i +
          epsInv y (eps x y p) *
            (MvPolynomial.X i - epsInv y (eps x y (MvPolynomial.X i))) := by
      rw [map_mul, map_mul]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hp _) (Dvd.dvd.mul_left hX _)

/-- **The pointwise order row.** If `X - x` does not divide `g`, the contact order of `g` at
`(x, y)` is at most `deg_{Y₀} g + deg_{Y₁} g`. -/
theorem contactOrderAt_le_of_not_dvd (x y : F) {g : DifferentialPolynomial F 1}
    (hg : ¬ (MvPolynomial.X none - MvPolynomial.C x : DifferentialPolynomial F 1) ∣ g) :
    contactOrderAt x y g ≤ g.degreeOf (some 0) + g.degreeOf (some 1) := by
  have hg0 : g ≠ 0 := fun h => hg (h ▸ dvd_zero _)
  obtain ⟨hall, -⟩ := hasExactLocalContactOrder_contactOrderAt x y hg0
  by_contra hlt
  rw [not_le] at hlt
  apply hg
  have hm : ∀ e ∈ (unscaledLocalSubstitution 1 x y g).support,
      contactOrderAt x y g ≤ e (localT 1) + e (localE 1) := fun e he => by
    have h := hall e he
    rw [localContactOrder_eq] at h
    simpa using h
  have h4 := map_dvd (sw (F := F)) (X_pow_dvd_rho x y hm)
  rw [sw_rho, map_pow] at h4
  have hswX : sw (Polynomial.X : TYU F) = Polynomial.C Polynomial.X := by simp [sw]
  rw [hswX, ← Polynomial.C_pow, Polynomial.C_dvd_iff_dvd_coeff] at h4
  have hcoeff : ∀ b, ((rho₂ x y g).coeff b).coeff 0 = 0 := by
    intro b
    by_cases hb : b ≤ g.degreeOf (some 0)
    · have h := h4 b
      rw [Polynomial.comp_C_mul_X_coeff] at h
      have hk : contactOrderAt x y g - g.degreeOf (some 1) =
          (contactOrderAt x y g - g.degreeOf (some 1) - b) + b := by omega
      rw [hk, pow_add] at h
      have h' := (mul_dvd_mul_iff_right (pow_ne_zero b Polynomial.X_ne_zero)).mp h
      have hX : (Polynomial.X : Polynomial (Polynomial F)) ∣ (rho₂ x y g).coeff b :=
        (dvd_pow_self _ (by omega)).trans h'
      exact Polynomial.X_dvd_iff.mp hX
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_rho₂_le x y g) (not_le.mp hb)), Polynomial.coeff_zero]
  have heps : eps x y g = 0 := by
    rw [eps_eq_map_rho₂]
    ext b : 2
    have h := hcoeff b
    rw [Polynomial.coeff_zero_eq_eval_zero] at h
    simpa [Polynomial.coeff_map] using h
  have h8 := X_sub_C_dvd_sub_epsInv_eps x y g
  rwa [heps, map_zero, sub_zero] at h8

end Pointwise

/-! ### The pointwise row for irreducible equations, and the mean-order combination -/

section Combination

open PolynomialDifferential ReedSolomon.HiddenDerivative
open ArkLib.ProximityGap.Frontier.PrimeHDQuotientContact
open ArkLib.ProximityGap.Frontier.HalfListSecondaryStep
open ArkLib.ProximityGap.Frontier.HalfListKernelFloors
open ArkLib.ProximityGap.Frontier.HalfListContactBudget

variable {F : Type*} [Field F]

/-- An irreducible first-order equation of positive derivative degree is not divisible by
`X - x`. -/
theorem not_X_sub_C_dvd_of_irreducible (x : F) {g : DifferentialPolynomial F 1}
    (hirr : Irreducible g) (hpos : 0 < g.degreeOf (some 1)) :
    ¬ (MvPolynomial.X none - MvPolynomial.C x : DifferentialPolynomial F 1) ∣ g := by
  rintro ⟨q, hq⟩
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have h0 := hu.map (MvPolynomial.eval fun _ : JetVariable 1 => x)
    simp at h0
  · have h1 : toContact (MvPolynomial.X none - MvPolynomial.C x : DifferentialPolynomial F 1) =
        Polynomial.C (Polynomial.C Polynomial.X - Polynomial.C (Polynomial.C x)) := by
      simp [toContact]
    have h2 : (toContact q).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit (hu.map (toContact (F := F)))
    have h3 : (toContact g).natDegree ≤ 0 := by
      rw [hq, map_mul, h1]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, h2]
    rw [natDegree_toContact] at h3
    omega

/-- **The pointwise order row for a factor.** The contact order of an irreducible equation of
positive derivative degree is at most `deg_{Y₀} g + deg_{Y₁} g` at every point. -/
theorem contactOrderAt_le_of_irreducible (x y : F) {g : DifferentialPolynomial F 1}
    (hirr : Irreducible g) (hpos : 0 < g.degreeOf (some 1)) :
    contactOrderAt x y g ≤ g.degreeOf (some 0) + g.degreeOf (some 1) :=
  contactOrderAt_le_of_not_dvd x y (not_X_sub_C_dvd_of_irreducible x hirr hpos)

/-- The `Y₀`-degree is at most `wdeg g / w`. -/
theorem degreeOf_some_zero_mul_le_weightedDegree (w : ℕ) (g : DifferentialPolynomial F 1) :
    g.degreeOf (some 0) * w ≤ differentialWeightedDegree w g := by
  rw [MvPolynomial.degreeOf_eq_sup]
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup g.support
    (MvPolynomial.support_nonempty.mpr hg) (fun u => u (some 0))
  rw [hmax]
  have hw := MvPolynomial.le_weightedTotalDegree (differentialWeight w) hu
  rw [weight_differentialWeight_d1] at hw
  unfold differentialWeightedDegree
  have hmul : w * u (some 0) = u (some 0) * w := Nat.mul_comm _ _
  omega

/-- **Abstract mean-order combination.** If `0 ≤ c_i ≤ K` on `n` sites, then
`(∑ p)(∑ c) ≤ n ∑ p_i c_i + (K/2) n √(n ∑ p_i² - (∑ p)²)`: the unweighted mean of `c` is
controlled by its occupancy-weighted mean and the occupancy variance. -/
theorem sum_mul_sum_le_of_bounded {ι : Type*} [Fintype ι] (p c : ι → ℝ) (K : ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ K) :
    (∑ i, p i) * (∑ i, c i) ≤ (Fintype.card ι : ℝ) * ∑ i, p i * c i +
      K / 2 * (Fintype.card ι : ℝ) *
        Real.sqrt ((Fintype.card ι : ℝ) * ∑ i, p i ^ 2 - (∑ i, p i) ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have hK : 0 ≤ K := (hc i₀).1.trans (hc i₀).2
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i, p i := ⟨_, rfl⟩
  rw [← hn, ← hS]
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  have hid : S * (∑ i, c i) - n * ∑ i, p i * c i = ∑ i, (c i - K / 2) * (S - n * p i) := by
    have h1 : ∀ i, (c i - K / 2) * (S - n * p i) =
        S * c i - n * (p i * c i) - K / 2 * S + K / 2 * n * p i := fun i => by ring
    simp_rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hS, ← hn]
    ring
  have hsq1 : ∑ i, (c i - K / 2) ^ 2 ≤ n * (K / 2) ^ 2 := by
    calc ∑ i, (c i - K / 2) ^ 2 ≤ ∑ _i : ι, (K / 2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          nlinarith [(hc i).1, (hc i).2]
      _ = n * (K / 2) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
  have hsq2 : ∑ i, (S - n * p i) ^ 2 = n * (n * ∑ i, p i ^ 2 - S ^ 2) := by
    have h1 : ∀ i, (S - n * p i) ^ 2 = S ^ 2 - 2 * n * S * p i + n ^ 2 * p i ^ 2 := fun i => by
      ring
    simp_rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hS, ← hn]
    ring
  have hA : 0 ≤ n * (n * ∑ i, p i ^ 2 - S ^ 2) := hsq2 ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : (S * (∑ i, c i) - n * ∑ i, p i * c i) ^ 2 ≤
      (K / 2 * n) ^ 2 * (n * ∑ i, p i ^ 2 - S ^ 2) := by
    rw [hid]
    calc (∑ i, (c i - K / 2) * (S - n * p i)) ^ 2
        ≤ (∑ i, (c i - K / 2) ^ 2) * ∑ i, (S - n * p i) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (n * (K / 2) ^ 2) * (n * (n * ∑ i, p i ^ 2 - S ^ 2)) := by
          rw [hsq2]
          exact mul_le_mul_of_nonneg_right hsq1 hA
      _ = (K / 2 * n) ^ 2 * (n * ∑ i, p i ^ 2 - S ^ 2) := by ring
  have habs := Real.abs_le_sqrt hcs
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (by positivity) hn0)] at habs
  have := (le_abs_self _).trans habs
  linarith

open Classical in
/-- **Mean contact order of a factor.** Let `g` be irreducible of positive derivative degree and
let `G` be a family of polynomials of degree at most `w`, each with at least `t` agreements and a
nonzero separant specialization. With `o_i` the exact contact order of `g` at the `i`-th received
point, `B = wdeg g - (w - 1)` and `K = deg_{Y₀} g + deg_{Y₁} g - 1`,

`|G| t ∑_i (o_i - 1) ≤ n |G| B + (K/2) n √(n (|G|² w + |G| n) - (|G| t)²)`.

Dividing by `|G| t n` this is `E[o - 1] ≤ B/t + K σ / (2 s)` with `s = t/n` and
`σ² = w/n - s² + 1/|G|`. -/
theorem mean_contactOrder_le {n w t : ℕ} (domain : Fin n ↪ F) (received : Fin n → F)
    {g : DifferentialPolynomial F 1} (hirr : Irreducible g) (hpos : 0 < g.degreeOf (some 1))
    (G : Finset (Polynomial F))
    (hG : ∀ P ∈ G, P.natDegree ≤ w ∧ t ≤ (agreeSet domain received P).card ∧
      differentialSpecialization (separant g 1) P ≠ 0) :
    ((G.card * t : ℕ) : ℝ) *
        ∑ i, ((contactOrderAt (domain i) (received i) g - 1 : ℕ) : ℝ) ≤
      n * ((G.card * (differentialWeightedDegree w g - (w - 1)) : ℕ) : ℝ) +
        ((g.degreeOf (some 0) + g.degreeOf (some 1) - 1 : ℕ) : ℝ) / 2 * n *
          Real.sqrt (n * ((G.card ^ 2 * w + G.card * n : ℕ) : ℝ) -
            ((G.card * t : ℕ) : ℝ) ^ 2) := by
  set o : Fin n → ℕ := fun i => contactOrderAt (domain i) (received i) g with ho
  set occ : Fin n → ℕ := fun i =>
    (G.filter fun P => P.eval (domain i) = received i).card with hocc
  set K : ℕ := g.degreeOf (some 0) + g.degreeOf (some 1) - 1 with hK
  -- the three rows, in `ℕ`
  have hrow1 : ∀ i, o i - 1 ≤ K := fun i => by
    have := contactOrderAt_le_of_irreducible (domain i) (received i) hirr hpos
    simp only [ho, hK]
    omega
  have hrow2 : ∑ i, occ i * (o i - 1) ≤ G.card * (differentialWeightedDegree w g - (w - 1)) :=
    group_contact_budget g (fun i => domain i) received domain.injective o
      (fun i => (satisfiesLocalConstraints_iff_le_contactOrderAt _ _ _ hirr.ne_zero).mpr le_rfl)
      G (fun P hP => ⟨(hG P hP).1, (hG P hP).2.2⟩)
  have hrow3 : ∑ i, occ i ^ 2 ≤ G.card ^ 2 * w + G.card * n := by
    have := sum_occupancy_sq_le' (fun i => domain i) received domain.injective G
      (fun P hP => (hG P hP).1)
    simpa using this
  have hmass : G.card * t ≤ ∑ i, occ i := by
    have hswap : ∑ i, occ i = ∑ P ∈ G, (agreeSet domain received P).card := by
      simp only [hocc, agreeSet, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc G.card * t = ∑ _P ∈ G, t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ G, (agreeSet domain received P).card :=
          Finset.sum_le_sum fun P hP => (hG P hP).2.1
  -- cast to `ℝ`
  have hrow2' : ∑ i, (occ i : ℝ) * ((o i - 1 : ℕ) : ℝ) ≤
      ((G.card * (differentialWeightedDegree w g - (w - 1)) : ℕ) : ℝ) := by
    exact_mod_cast hrow2
  have hrow3' : ∑ i, (occ i : ℝ) ^ 2 ≤ ((G.card ^ 2 * w + G.card * n : ℕ) : ℝ) := by
    exact_mod_cast hrow3
  have hmass' : ((G.card * t : ℕ) : ℝ) ≤ ∑ i, (occ i : ℝ) := by exact_mod_cast hmass
  have hmain := sum_mul_sum_le_of_bounded (fun i => (occ i : ℝ))
    (fun i => ((o i - 1 : ℕ) : ℝ)) (K : ℝ)
    (fun i => ⟨Nat.cast_nonneg _, by exact_mod_cast hrow1 i⟩)
  rw [Fintype.card_fin] at hmain
  have hc0 : 0 ≤ ∑ i, ((o i - 1 : ℕ) : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ ((G.card * t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hsqrt : Real.sqrt (n * ∑ i, (occ i : ℝ) ^ 2 - (∑ i, (occ i : ℝ)) ^ 2) ≤
      Real.sqrt (n * ((G.card ^ 2 * w + G.card * n : ℕ) : ℝ) -
        ((G.card * t : ℕ) : ℝ) ^ 2) := by
    apply Real.sqrt_le_sqrt
    have h1 : (n : ℝ) * ∑ i, (occ i : ℝ) ^ 2 ≤
        n * ((G.card ^ 2 * w + G.card * n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hrow3' hn0
    have h2 : ((G.card * t : ℕ) : ℝ) ^ 2 ≤ (∑ i, (occ i : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hm0 hmass' 2
    linarith
  calc ((G.card * t : ℕ) : ℝ) * ∑ i, ((o i - 1 : ℕ) : ℝ)
      ≤ (∑ i, (occ i : ℝ)) * ∑ i, ((o i - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hmass' hc0
    _ ≤ n * ∑ i, (occ i : ℝ) * ((o i - 1 : ℕ) : ℝ) + (K : ℝ) / 2 * n *
          Real.sqrt (n * ∑ i, (occ i : ℝ) ^ 2 - (∑ i, (occ i : ℝ)) ^ 2) := hmain
    _ ≤ n * ((G.card * (differentialWeightedDegree w g - (w - 1)) : ℕ) : ℝ) + (K : ℝ) / 2 * n *
          Real.sqrt (n * ((G.card ^ 2 * w + G.card * n : ℕ) : ℝ) -
            ((G.card * t : ℕ) : ℝ) ^ 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hrow2' hn0) ?_
        exact mul_le_mul_of_nonneg_left hsqrt (by positivity)

end Combination

end ArkLib.ProximityGap.Frontier.HalfListOrderRows

#print axioms ArkLib.ProximityGap.Frontier.HalfListOrderRows.sum_occupancy_sq_le
#print axioms ArkLib.ProximityGap.Frontier.HalfListOrderRows.sum_occupancy_sq_le'
#print axioms ArkLib.ProximityGap.Frontier.HalfListOrderRows.contactOrderAt_le_of_not_dvd
#print axioms ArkLib.ProximityGap.Frontier.HalfListOrderRows.contactOrderAt_le_of_irreducible
#print axioms ArkLib.ProximityGap.Frontier.HalfListOrderRows.sum_mul_sum_le_of_bounded
#print axioms ArkLib.ProximityGap.Frontier.HalfListOrderRows.mean_contactOrder_le
