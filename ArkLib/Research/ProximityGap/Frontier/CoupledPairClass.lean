/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Coupled-pair flat structure, quadratic division, and `E = 1` antipodal product

Standalone Mathlib-only formalization of `docs/research/proximity-gap/coupled-half-fibres.md`
lines `259–286` (the `s = 0` cut-space dimension, compatible/incompatible pair dichotomy,
quadratic-factor division preserving remaining pair equations, and the `E = 1` antipodal
locator-product characterization).

Main results (over an arbitrary field `F` with `(2 : F) ≠ 0` where antipodal pairs are split):
1. **`coupled_pair_dichotomy`:** for `λ ≠ 0` and `p(u) = λ * p(-u)`, `p` vanishes at `u` iff
   it vanishes at `-u`; a compatible pair (`y u - f u = λ * (y (-u) - f (-u))`) admits either
   `0` or `2` hits for `f + p`, while an incompatible pair admits at most `1` hit.
2. **`quad_factor_dvd_and_preserves_pair` & `finset_quad_prod_dvd`:** any `p` vanishing at both
   `u` and `-u` (`u ≠ 0`) is divisible by `X ^ 2 - C (u ^ 2)`. Iterating over any finite set `S`
   of nonzero points with pairwise distinct squares factors `p = (∏ u ∈ S, (X^2 - C (u^2))) * q`,
   drops degree bound `t` to `t - 2 * S.card`, and preserves every remaining pair equation
   `v ^ 2 ∉ (· ^ 2) '' S` with the exact same scalar `λ`.
3. **`finrank_coupled_subspace`:** for `d ≤ i`, nonzero `u : Fin d → F` with pairwise distinct
   squares, and any `λ : Fin d → F`, the coupled subspace
   `{p ∈ polyLT F (i + d) | ∀ j, p.eval (u j) = λ j * p.eval (-(u j))}` has exact
   `Module.finrank F = i` (proved by Lagrange interpolation on the `2d` labels `{±u j}`).
4. **`coupled_pair_class_params`:** arithmetic accounting verifying `J = i - (ℓ + m + k')`,
   `E = d - (ℓ + m + k')`, `J + E = i + d - 2 * (ℓ + m + k')`, and ordinary hit threshold
   `a = J + E + 2 + (m + k')` after paying `2 * ℓ + m + k'` paired hits out of `i + d + 2`.
5. **`coupled_pair_antipodal_product`:** for `u, -u ∉ H` and `A ⊆ H` with
   `(locator A).eval u = λ * (locator A).eval (-u)` (`λ ≠ 0`), the complementary set
   `T = H \ A` satisfies
   `∏ x ∈ T, (x - u) / (x + u) = (locator H).eval u / (λ * (locator H).eval (-u))`.
6. **`unique_msg_of_zero_on_set`:** if no nonzero `p ∈ P'` vanishes on `A`, then at most one
   message `g` with `g - f ∈ P'` agrees with `y` on `A`.

Note: Complements PRs M/Q/R/S/T/U/V/W/X/Y; the finite BLS `254`-label check (`≤ 8` / `≤ 252`)
and connecting to `RankReview.listAnswer` remain open.
-/

set_option autoImplicit false

namespace ProximityGap.CoupledPairClass

open Polynomial Finset
open scoped BigOperators

section PairDichotomy

variable {F : Type*} [Field F]

/-- Compatible/incompatible coupled-pair hit dichotomy (`coupled-half-fibres.md:267-273`):
for `lam ≠ 0` and `p.eval u = lam * p.eval (-u)`, vanishing at `u` and `-u` are equivalent,
compatible targets force `0` or `2` hits, and incompatible targets allow at most `1` hit. -/
theorem coupled_pair_dichotomy {f p : F[X]} {y : F → F} {u lam : F}
    (hlam : lam ≠ 0) (hp : p.eval u = lam * p.eval (-u)) :
    (p.eval u = 0 ↔ p.eval (-u) = 0) ∧
    (y u - f.eval u = lam * (y (-u) - f.eval (-u)) →
      ((f + p).eval u = y u ↔ (f + p).eval (-u) = y (-u))) ∧
    (y u - f.eval u ≠ lam * (y (-u) - f.eval (-u)) →
      ¬ ((f + p).eval u = y u ∧ (f + p).eval (-u) = y (-u))) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hu; rw [hu] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_left hlam
    · intro hm; rw [hm, mul_zero] at hp; exact hp
  · intro hcomp
    simp only [Polynomial.eval_add]
    constructor
    · intro hu
      have : lam * (p.eval (-u) - (y (-u) - f.eval (-u))) = 0 := by
        linear_combination hu + hcomp - hp
      have h0 := (mul_eq_zero.mp this).resolve_left hlam
      linear_combination h0
    · intro hm
      linear_combination hp - hcomp + lam * hm
  · intro hincomp ⟨hu, hm⟩
    simp only [Polynomial.eval_add] at hu hm
    exact hincomp (by linear_combination -hu + hp + lam * hm)

/-- Quadratic factor divisibility and pair-equation preservation
(`coupled-half-fibres.md:273-275`): if `char F ≠ 2`, `u ≠ 0`, and `p` vanishes at both
`u` and `-u`, then `p = (X ^ 2 - C (u ^ 2)) * q` with degree dropped by `2`, and every
remaining pair equation at `v` with `v ^ 2 ≠ u ^ 2` holds for `p` iff it holds for `q`. -/
theorem quad_factor_dvd_and_preserves_pair (h2 : (2 : F) ≠ 0) {p : F[X]} {u : F}
    (hu : u ≠ 0) (hpu : p.eval u = 0) (hpm : p.eval (-u) = 0) :
    ∃ q : F[X],
      p = (X ^ 2 - Polynomial.C (u ^ 2)) * q ∧
      (q = 0 ∨ q.natDegree + 2 = p.natDegree) ∧
      (∀ v lam : F, v ^ 2 ≠ u ^ 2 →
        (p.eval v = lam * p.eval (-v) ↔ q.eval v = lam * q.eval (-v))) := by
  have hdvd1 : (X - Polynomial.C u) ∣ p := Polynomial.dvd_iff_isRoot.mpr hpu
  obtain ⟨r, hr⟩ := hdvd1
  have hrm : r.eval (-u) = 0 := by
    have hev := congr_arg (Polynomial.eval (-u)) hr
    simp only [hpm, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    have hne : -u - u ≠ 0 := by
      intro h0
      have : (2 : F) * u = 0 := by linear_combination -h0
      exact mul_ne_zero h2 hu this
    exact (mul_eq_zero.mp hev.symm).resolve_left hne
  have hdvd2 : (X - Polynomial.C (-u)) ∣ r := Polynomial.dvd_iff_isRoot.mpr hrm
  obtain ⟨q, hq⟩ := hdvd2
  have hfac : (X - Polynomial.C u) * (X - Polynomial.C (-u)) = X ^ 2 - Polynomial.C (u ^ 2) := by
    simp only [map_neg, map_pow]; ring
  have hpeq : p = (X ^ 2 - Polynomial.C (u ^ 2)) * q := by
    rw [hr, hq, ← mul_assoc, hfac]
  have hqne_deg : (X ^ 2 - Polynomial.C (u ^ 2) : F[X]).natDegree = 2 := by
    compute_degree!
  have hq_ne : (X ^ 2 - Polynomial.C (u ^ 2) : F[X]) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hqne_deg; omega
  have hdeg : q = 0 ∨ q.natDegree + 2 = p.natDegree := by
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      rw [hpeq, Polynomial.natDegree_mul hq_ne hq0, hqne_deg, add_comm]
  refine ⟨q, hpeq, hdeg, fun v lam hv => ?_⟩
  have hval : (X ^ 2 - Polynomial.C (u ^ 2)).eval v = v ^ 2 - u ^ 2 := by simp
  have hvalm : (X ^ 2 - Polynomial.C (u ^ 2)).eval (-v) = v ^ 2 - u ^ 2 := by simp
  have hnz : v ^ 2 - u ^ 2 ≠ 0 := sub_ne_zero.mpr hv
  rw [hpeq, Polynomial.eval_mul, Polynomial.eval_mul, hval, hvalm]
  constructor
  · intro h; exact mul_left_cancel₀ hnz (by linear_combination h)
  · intro h; linear_combination (v ^ 2 - u ^ 2) * h

/-- Iterated quadratic-factor division over any finite set `S` of nonzero points with
pairwise distinct squares: produces `q` with `p = (∏ u ∈ S, (X ^ 2 - C (u ^ 2))) * q`,
degree dropped by `2 * S.card`, and all remaining pair equations preserved verbatim. -/
theorem finset_quad_prod_dvd (h2 : (2 : F) ≠ 0) (S : Finset F)
    (hS_ne : ∀ u ∈ S, u ≠ 0)
    (hS_inj : Set.InjOn (fun u : F => u ^ 2) (S : Set F))
    {p : F[X]} (hp_zero : ∀ u ∈ S, p.eval u = 0 ∧ p.eval (-u) = 0) :
    ∃ q : F[X],
      p = (∏ u ∈ S, (X ^ 2 - Polynomial.C (u ^ 2))) * q ∧
      (q = 0 ∨ q.natDegree + 2 * S.card = p.natDegree) ∧
      (∀ v lam : F, (∀ u ∈ S, v ^ 2 ≠ u ^ 2) →
        (p.eval v = lam * p.eval (-v) ↔ q.eval v = lam * q.eval (-v))) := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    exact ⟨p, by simp, Or.inr (by simp), fun _ _ _ => Iff.rfl⟩
  | @insert a t ha ih =>
    have ha_ne : a ≠ 0 := hS_ne a (Finset.mem_insert_self a t)
    have ht_ne : ∀ u ∈ t, u ≠ 0 := fun u hu => hS_ne u (Finset.mem_insert_of_mem hu)
    have ht_inj : Set.InjOn (fun u : F => u ^ 2) (t : Set F) :=
      hS_inj.mono (Finset.subset_insert a t)
    have ha_zero := hp_zero a (Finset.mem_insert_self a t)
    have ht_zero : ∀ u ∈ t, p.eval u = 0 ∧ p.eval (-u) = 0 :=
      fun u hu => hp_zero u (Finset.mem_insert_of_mem hu)
    obtain ⟨q1, hq1_eq, hq1_deg, hq1_pres⟩ :=
      quad_factor_dvd_and_preserves_pair h2 ha_ne ha_zero.1 ha_zero.2
    have hq1_zero : ∀ u ∈ t, q1.eval u = 0 ∧ q1.eval (-u) = 0 := by
      intro u hu
      have hsq_ne : u ^ 2 ≠ a ^ 2 := fun h =>
        ha (hS_inj (Finset.mem_insert_of_mem hu) (Finset.mem_insert_self a t) h ▸ hu)
      have hnz : u ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr hsq_ne
      constructor
      · have hev := congr_arg (Polynomial.eval u) hq1_eq
        simp only [(ht_zero u hu).1, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_left hnz
      · have hev := congr_arg (Polynomial.eval (-u)) hq1_eq
        simp only [(ht_zero u hu).2, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, neg_sq] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_left hnz
    obtain ⟨q, hq_eq, hq_deg, hq_pres⟩ := ih ht_ne ht_inj hq1_zero
    refine ⟨q, ?_, ?_, ?_⟩
    · rw [Finset.prod_insert ha, hq1_eq, hq_eq]; ring
    · rcases hq_deg with rfl | hd
      · exact Or.inl rfl
      · rcases hq1_deg with h10 | hd1
        · rw [h10] at hq_eq
          have hprod_ne : (∏ u ∈ t, (X ^ 2 - Polynomial.C (u ^ 2)) : F[X]) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun u _ => by
              intro h0
              have : (X ^ 2 - Polynomial.C (u ^ 2) : F[X]).natDegree = 2 := by compute_degree!
              rw [h0, Polynomial.natDegree_zero] at this; omega
          exact Or.inl ((mul_eq_zero.mp hq_eq.symm).resolve_left hprod_ne)
        · right; rw [Finset.card_insert_of_notMem ha]; omega
    · intro v lam hv
      rw [hq1_pres v lam (hv a (Finset.mem_insert_self a t))]
      exact hq_pres v lam fun u hu => hv u (Finset.mem_insert_of_mem hu)

end PairDichotomy

section CoupledSubspaceDim

variable {F : Type*} [Field F]

/-- Polynomials of degree strictly less than `k` (with `0` included). -/
noncomputable def polyCap (F : Type*) [Field F] (k : ℕ) : Submodule F F[X] where
  carrier := {p | p = 0 ∨ p.natDegree < k}
  add_mem' {p q} hp hq := by
    rcases hp with rfl | hp
    · simpa using hq
    · rcases hq with rfl | hq
      · simpa using Or.inr hp
      · right; exact lt_of_le_of_lt (Polynomial.natDegree_add_le p q) (max_lt hp hq)
  zero_mem' := Or.inl rfl
  smul_mem' c p hp := by
    rcases hp with rfl | hp
    · simp
    · by_cases hc : c = 0
      · simp [hc]
      · right; simpa [Polynomial.natDegree_smul _ hc] using hp

private noncomputable def polyCapEquiv (F : Type*) [Field F] (k : ℕ) :
    (Fin k → F) ≃ₗ[F] polyCap F k where
  toFun c :=
    ⟨∑ j : Fin k, Polynomial.monomial j.1 (c j), by
      by_cases hk : k = 0
      · subst hk; left; simp
      · right
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        exact ⟨Nat.pos_of_ne_zero hk, fun j _ =>
          lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) j.2⟩⟩
  invFun p j := p.1.coeff j.1
  left_inv c := by
    funext j
    have hsum : (∑ x : Fin k, Polynomial.monomial x.1 (c x)).coeff j.1 =
        ∑ x : Fin k, (Polynomial.monomial x.1 (c x)).coeff j.1 :=
      map_sum (Polynomial.lcoeff F j.1) _ _
    change (∑ x : Fin k, Polynomial.monomial x.1 (c x)).coeff j.1 = c j
    rw [hsum]; simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [show b.1 ≠ j.1 from fun h => hb (Fin.ext h)]
    · intro hn; exact absurd (Finset.mem_univ j) hn
  right_inv p := by
    apply Subtype.ext; ext m
    have hsum : (∑ x : Fin k, Polynomial.monomial x.1 (p.1.coeff x.1)).coeff m =
        ∑ x : Fin k, (Polynomial.monomial x.1 (p.1.coeff x.1)).coeff m :=
      map_sum (Polynomial.lcoeff F m) _ _
    change (∑ x : Fin k, Polynomial.monomial x.1 (p.1.coeff x.1)).coeff m = p.1.coeff m
    rw [hsum]; simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hm : m < k
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ m from fun h => hb (Fin.ext h)]
      · intro hn; exact absurd (Finset.mem_univ (⟨m, hm⟩ : Fin k)) hn
    · rw [Finset.sum_eq_zero]
      · rcases p.2 with h0 | hlt
        · simp [h0]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro b _; simp [show b.1 ≠ m by omega]
  map_add' _ _ := by apply Subtype.ext; simp [Finset.sum_add_distrib, map_add]
  map_smul' r c := by
    apply Subtype.ext; ext n
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      Finset.smul_sum, Polynomial.smul_eq_C_mul]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_assoc]

/-- The `s = 0` coupled-pair subspace: polynomials of degree `< i + d` satisfying
`p.eval (u j) = lam j * p.eval (-(u j))` for all `j : Fin d`. -/
noncomputable def coupledSubspace (i d : ℕ) (u lam : Fin d → F) : Submodule F F[X] :=
  polyCap F (i + d) ⊓
    { carrier := {p | ∀ j : Fin d, p.eval (u j) = lam j * p.eval (-(u j))}
      add_mem' := fun {p q} hp hq j => by
        simp only [Polynomial.eval_add]; linear_combination hp j + hq j
      zero_mem' := fun _ => by simp
      smul_mem' := fun c p hp j => by
        simp only [Polynomial.eval_smul, smul_eq_mul]; linear_combination c * hp j }

/-- Exact dimension of the `s = 0` coupled-pair subspace (`coupled-half-fibres.md:260-261`):
for `char F ≠ 2`, `d ≤ i`, nonzero `u : Fin d → F` with pairwise distinct squares, and any
`lam : Fin d → F`, `Module.finrank F (coupledSubspace i d u lam) = i`. -/
theorem finrank_coupled_subspace {i d : ℕ} (h2 : (2 : F) ≠ 0) (hd : d ≤ i)
    (u lam : Fin d → F) (hu_ne : ∀ j, u j ≠ 0)
    (hu_sq_inj : Function.Injective (fun j => (u j) ^ 2)) :
    Module.finrank F (coupledSubspace i d u lam) = i := by
  classical
  have : Module.Finite F (polyCap F (i + d)) := Module.Finite.equiv (polyCapEquiv F (i + d))
  have hfin_cap : Module.finrank F (polyCap F (i + d)) = i + d := by
    rw [← (polyCapEquiv F (i + d)).finrank_eq, Module.finrank_fin_fun]
  let Φ : polyCap F (i + d) →ₗ[F] (Fin d → F) :=
    { toFun := fun p j => p.1.eval (u j) - lam j * p.1.eval (-(u j))
      map_add' := fun p q => by
        funext j; change (p.1 + q.1).eval (u j) - lam j * (p.1 + q.1).eval (-(u j)) = _
        simp only [Polynomial.eval_add, Pi.add_apply]; ring
      map_smul' := fun c p => by
        funext j; change (c • p.1).eval (u j) - lam j * (c • p.1).eval (-(u j)) = _
        simp only [Polynomial.eval_smul, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]; ring }
  -- Encode the 2d distinct nodes {u j, -u j} via Fin d ⊕ Fin d.
  let nodes : Fin d ⊕ Fin d → F := Sum.elim u (fun j => -(u j))
  have hnodes_inj : Function.Injective nodes := by
    rintro (j1 | j1) (j2 | j2) heq
    · congr 1; exact hu_sq_inj (by dsimp only; exact congr_arg (· ^ 2) heq)
    · exfalso
      have hsq : (u j1) ^ 2 = (u j2) ^ 2 := by
        simp only [nodes, Sum.elim_inl, Sum.elim_inr] at heq
        rw [heq, neg_sq]
      have h12 : j1 = j2 := hu_sq_inj hsq
      subst h12
      simp only [nodes, Sum.elim_inl, Sum.elim_inr] at heq
      have : (2 : F) * u j1 = 0 := by linear_combination heq
      exact mul_ne_zero h2 (hu_ne j1) this
    · exfalso
      have hsq : (u j1) ^ 2 = (u j2) ^ 2 := by
        simp only [nodes, Sum.elim_inl, Sum.elim_inr] at heq
        rw [← neg_sq (u j1), heq]
      have h12 : j1 = j2 := hu_sq_inj hsq
      subst h12
      simp only [nodes, Sum.elim_inl, Sum.elim_inr] at heq
      have : (2 : F) * u j1 = 0 := by linear_combination -heq
      exact mul_ne_zero h2 (hu_ne j1) this
    · congr 1; exact hu_sq_inj (by
        dsimp only; rw [← neg_sq (u j1), ← neg_sq (u j2)]
        exact congr_arg (· ^ 2) heq)
  have hΦ_surj : Function.Surjective Φ := by
    intro c
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨0, funext fun j => Fin.elim0 j⟩
    let p : F[X] := Lagrange.interpolate Finset.univ nodes (Sum.elim c (fun _ => 0))
    have hcard_nodes : (Finset.univ : Finset (Fin d ⊕ Fin d)).card = 2 * d := by
      simp [two_mul]
    have hp_deg : p = 0 ∨ p.natDegree < i + d := by
      by_cases h0 : p = 0
      · exact Or.inl h0
      · right
        have hlt := Lagrange.degree_interpolate_lt
          (s := (Finset.univ : Finset (Fin d ⊕ Fin d)))
          (v := nodes) (r := Sum.elim c (fun _ => 0)) hnodes_inj.injOn
        have hnl : p.natDegree < (Finset.univ : Finset (Fin d ⊕ Fin d)).card := by
          rw [Polynomial.degree_eq_natDegree h0] at hlt
          exact_mod_cast hlt
        omega
    refine ⟨⟨p, hp_deg⟩, funext fun j => ?_⟩
    have hpu : p.eval (u j) = c j :=
      Lagrange.eval_interpolate_at_node (r := Sum.elim c (fun _ => 0))
        hnodes_inj.injOn (Finset.mem_univ (Sum.inl j))
    have hpm : p.eval (-(u j)) = 0 :=
      Lagrange.eval_interpolate_at_node (r := Sum.elim c (fun _ => 0))
        hnodes_inj.injOn (Finset.mem_univ (Sum.inr j))
    simp [Φ, hpu, hpm]
  have hker_eq : (LinearMap.ker Φ).map (polyCap F (i + d)).subtype =
      coupledSubspace i d u lam := by
    ext p
    simp only [Submodule.mem_map, LinearMap.mem_ker, coupledSubspace]
    constructor
    · rintro ⟨⟨p', hp'⟩, hker, rfl⟩
      exact ⟨hp', fun j => sub_eq_zero.mp (congr_fun hker j)⟩
    · rintro ⟨hp, hpair⟩
      exact ⟨⟨p, hp⟩, funext fun j => sub_eq_zero.mpr (hpair j), rfl⟩
  have hfin_ker : Module.finrank F (coupledSubspace i d u lam) =
      Module.finrank F (LinearMap.ker Φ) := by
    rw [← hker_eq]
    exact (Submodule.equivMapOfInjective (polyCap F (i + d)).subtype
      Subtype.val_injective (LinearMap.ker Φ)).finrank_eq.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_fin_fun, hfin_cap] at hrn
  omega

/-- Arithmetic parameter accounting after dividing out `ℓ` compatible pairs, `m` incompatible
pairs, and `k' ≤ b` hits of a broken pair (`coupled-half-fibres.md:274-279`). -/
theorem coupled_pair_class_params {i d b ℓ m k' : ℕ}
    (_hb : b ≤ 1) (hbd : b ≤ d) (hℓm : ℓ + m ≤ d - b) (hk' : k' ≤ b) (hdi : d ≤ i) :
    let J := i - (ℓ + m + k')
    let E := d - (ℓ + m + k')
    let r' := m + k'
    let a := J + E + 2 + r'
    J + E = i + d - 2 * (ℓ + m + k') ∧
    a + (2 * ℓ + m + k') = i + d + 2 ∧
    J ≤ i ∧ E ≤ d := by
  have hsum : ℓ + m + k' ≤ d := by omega
  omega

/-- `E = 1` antipodal locator-product identity (`coupled-half-fibres.md:284-287`):
for `A ⊆ H` with `u, -u ∉ H` and `(locator A).eval u = lam * (locator A).eval (-u)`
(`lam ≠ 0`), writing `locator S = ∏ s ∈ S, (X - C s)` and `T = H \ A`:
`∏ x ∈ T, (x - u) / (x + u) = (locator H).eval u / (lam * (locator H).eval (-u))`. -/
theorem coupled_pair_antipodal_product [DecidableEq F] {H A : Finset F} {u lam : F}
    (hAH : A ⊆ H) (_hu : u ∉ H) (hnu : -u ∉ H) (hlam : lam ≠ 0)
    (hpair : (∏ s ∈ A, (u - s)) = lam * ∏ s ∈ A, (-u - s)) :
    ∏ x ∈ H \ A, (x - u) / (x + u) =
      (∏ s ∈ H, (u - s)) / (lam * ∏ s ∈ H, (-u - s)) := by
  set T := H \ A
  have hdisj : Disjoint A T := Finset.disjoint_sdiff
  have hunion : A ∪ T = H := Finset.union_sdiff_of_subset hAH
  have hsplit_u : (∏ s ∈ H, (u - s)) = (∏ s ∈ A, (u - s)) * (∏ s ∈ T, (u - s)) := by
    rw [← Finset.prod_union hdisj, hunion]
  have hsplit_m : (∏ s ∈ H, (-u - s)) = (∏ s ∈ A, (-u - s)) * (∏ s ∈ T, (-u - s)) := by
    rw [← Finset.prod_union hdisj, hunion]
  have hAnz : (∏ s ∈ A, (-u - s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr fun h => hnu (h ▸ hAH hs)
  have hTnz : (∏ s ∈ T, (-u - s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s hs =>
      sub_ne_zero.mpr fun h => hnu (h ▸ (Finset.mem_sdiff.mp hs).1)
  have hflip : ∏ x ∈ T, (x - u) / (x + u) = (∏ x ∈ T, (u - x)) / (∏ x ∈ T, (-u - x)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    have h1 : x - u = -(u - x) := by ring
    have h2 : x + u = -(-u - x) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hflip, hsplit_u, hsplit_m, hpair]
  field_simp [hlam, hAnz, hTnz]

/-- Uniqueness from an independent hit set (`coupled-half-fibres.md:297-298`):
if no nonzero `p ∈ P` vanishes on `A`, then at most one polynomial `g` with `g - f ∈ P`
agrees with `y` on `A`. -/
theorem unique_msg_of_zero_on_set {P : Submodule F F[X]} {A : Finset F}
    {f g₁ g₂ : F[X]} {y : F → F}
    (hindep : ∀ p ∈ P, (∀ x ∈ A, p.eval x = 0) → p = 0)
    (h1 : g₁ - f ∈ P) (h2 : g₂ - f ∈ P)
    (he1 : ∀ x ∈ A, g₁.eval x = y x) (he2 : ∀ x ∈ A, g₂.eval x = y x) :
    g₁ = g₂ := by
  have hmem : g₁ - g₂ ∈ P := by
    have : g₁ - g₂ = (g₁ - f) - (g₂ - f) := by ring
    rw [this]; exact P.sub_mem h1 h2
  have hzero : ∀ x ∈ A, (g₁ - g₂).eval x = 0 := fun x hx => by
    simp [he1 x hx, he2 x hx]
  exact sub_eq_zero.mp (hindep (g₁ - g₂) hmem hzero)

end CoupledSubspaceDim

end ProximityGap.CoupledPairClass
