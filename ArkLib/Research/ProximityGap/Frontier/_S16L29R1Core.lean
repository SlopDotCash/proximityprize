/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 29)
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

/-!
# Lane 29 — Theorem R1 (list inverse theorem at agreement `k + 1`): the field-independent core

This file formalises the field-independent part of **Theorem R1** of
`docs/research/proximity-gap/surveys/2026-11-29-list-inverse-theorem.md` (Section 3): the
list of a Reed–Solomon code at agreement **exactly `k + 1`** (radius `e = n - k - 1`), for a
received word whose centre is not rational, is controlled by a local-to-global double count.

Setting (no roots of unity are needed here): `G` is a finite subset of a field `F` with `0 ∉ G`,
`|G| = n` and `∑_{x ∈ G} x^m = 0` for `0 < m < n` (`Dom`; e.g. `G = μ_n`). A list member is a
polynomial `p` of degree `< k` agreeing with the word `u` on `≥ k + 1` points of `G`
(`IsMem`). The centre functional is `Φ(f) = ∑_{x ∈ G} u(x) x f(x)` (`synd`).

What is proved here (all axiom-clean, no `sorry`):
* `repr_err`: on polynomials of degree `≤ e`, `Φ = ∑_{x ∈ err p} c_x ev_x` (error-vector form).
* `isOther_of_good` (Lemma 3.2): for an exact member `T` and `x ≠ y ∈ T` with
  `μ_T(x) ≠ μ_T(y)`, `y ≠ -x`, the set `T ∖ {x, y}` is of type *other*.
* `mu_formula`, `hasRep_of_levelSet` (Lemma 3.6), `full_structure` (Lemma 3.7 (a)),
  `nonfull_levelSet_le` (Lemma 3.7 (b)), `lagrange_zero`.
* `card_good_nonfull`, `card_good_full`: the per-member pair counts `ν(T) ≥ ν_j` and
  `≥ j(e-j) - j` (in ordered pairs).
* `double_count`, `short_bound`: `∑_T ν(T) ≤ c C(n, e-2)` given `IL_c` (`ILBound`), and the
  `L_2 ≤ C(n,k)/C(k+2,k)` bound for members at agreement `≥ k + 2`.
* `r1_core`: Theorem R1 in abstract form (three cases: only short members; rational centre with
  the list inside one product class; non-rational centre with the counting inequality of the
  survey's Theorem R1, with `P_J` replaced by the count of `e`-sets through one anchor).

The involution lemma enters only through the hypothesis `ILBound G Φ c`. Specialisations to
`μ_64` (rate `1/2`), characteristic `0` (where lane 18's `card_rawMembers_le_three` gives
`c = 3`), with the exact class counts, are in `_S16L29R1Rate12N64.lean`.

Corrections to the written proof found while formalising: none of substance. Two details are
made explicit: (i) full exact members force `α ≠ 0` and `β ≠ 0` (otherwise they are not exact),
which the survey leaves implicit; (ii) a short member forces `β = 0` for a rational centre, so a
rational centre with an exact member has no short members, and its list lies in one class.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

namespace ArkLib.ProximityGap.Frontier.S16L29R1

open Polynomial Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-! ## 1. Locators -/

/-- The locator `Z_T = ∏_{z ∈ T} (X - z)`. -/
noncomputable def loc (T : Finset F) : F[X] := ∏ z ∈ T, (X - C z)

theorem loc_monic (T : Finset F) : (loc T).Monic :=
  monic_prod_of_monic _ _ (fun z _ => monic_X_sub_C z)

theorem natDegree_loc (T : Finset F) : (loc T).natDegree = T.card := by
  simpa [loc] using natDegree_finsetProd_X_sub_C_eq_card T (fun z => z)

theorem coeff_loc_card (T : Finset F) : (loc T).coeff T.card = 1 := by
  have h := (loc_monic T).coeff_natDegree
  rwa [natDegree_loc] at h

theorem eval_loc (T : Finset F) (x : F) : (loc T).eval x = ∏ z ∈ T, (x - z) := by
  simp [loc, eval_prod]

theorem eval_loc_eq_zero {T : Finset F} {x : F} (hx : x ∈ T) : (loc T).eval x = 0 := by
  rw [eval_loc]
  exact prod_eq_zero hx (sub_self x)

theorem eval_loc_ne_zero {T : Finset F} {x : F} (hx : x ∉ T) : (loc T).eval x ≠ 0 := by
  rw [eval_loc]
  exact prod_ne_zero_iff.mpr (fun z hz h => hx (by rw [sub_eq_zero.mp h]; exact hz))

theorem loc_insert {T : Finset F} {x : F} (hx : x ∉ T) : loc (insert x T) = (X - C x) * loc T := by
  simp [loc, prod_insert hx]

theorem loc_erase {T : Finset F} {x : F} (hx : x ∈ T) : loc T = (X - C x) * loc (T.erase x) := by
  conv_lhs => rw [← insert_erase hx]
  exact loc_insert (notMem_erase x T)

/-- `Z_T'(x) = ∏_{z ∈ T, z ≠ x} (x - z)`. -/
def dZ (T : Finset F) (x : F) : F := ∏ z ∈ T.erase x, (x - z)

theorem dZ_ne_zero (T : Finset F) (x : F) : dZ T x ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ hz h => (ne_of_mem_erase hz) (sub_eq_zero.mp h).symm)

theorem eval_loc_erase_self (T : Finset F) (x : F) : (loc (T.erase x)).eval x = dZ T x := by
  rw [eval_loc, dZ]

/-- The function `μ_T(x) = x c_x Z_T'(x)` of the survey (Lemma 3.2). -/
def mu (T : Finset F) (c : F → F) (x : F) : F := x * c x * dZ T x

/-! ## 2. Words, list members, the syndrome functional -/

/-- The syndrome functional `Φ(f) = ∑_{x ∈ G} u(x) x f(x)` of a received word `u`. On
polynomials of degree `< n - k` it is the survey's centre functional. -/
noncomputable def synd (G : Finset F) (u : F → F) : F[X] →ₗ[F] F where
  toFun f := ∑ x ∈ G, u x * x * f.eval x
  map_add' f g := by simp only [eval_add, mul_add, sum_add_distrib]
  map_smul' a f := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl (fun x _ => by ring)

theorem synd_apply (G : Finset F) (u : F → F) (f : F[X]) :
    synd G u f = ∑ x ∈ G, u x * x * f.eval x := rfl

/-- Agreement set of a polynomial with the word `u` on `G`. -/
def agr (G : Finset F) (u : F → F) (p : F[X]) : Finset F := G.filter (fun x => p.eval x = u x)

/-- Error set (disagreement set). -/
def err (G : Finset F) (u : F → F) (p : F[X]) : Finset F := G.filter (fun x => p.eval x ≠ u x)

/-- `p` is a member of the list of `RS[G, k]` around `u` at agreement `≥ k + 1`. -/
def IsMem (G : Finset F) (u : F → F) (k : ℕ) (p : F[X]) : Prop :=
  p.degree < k ∧ k + 1 ≤ (agr G u p).card

theorem card_agr_add_card_err (G : Finset F) (u : F → F) (p : F[X]) :
    (agr G u p).card + (err G u p).card = G.card :=
  card_filter_add_card_filter_not _

theorem err_subset (G : Finset F) (u : F → F) (p : F[X]) : err G u p ⊆ G := filter_subset _ _

/-- An evaluation domain of size `n` on which the power sums `∑ x^m`, `0 < m < n`, vanish
(e.g. the `n`-th roots of unity). -/
structure Dom (G : Finset F) (n : ℕ) : Prop where
  zero_not_mem : (0 : F) ∉ G
  card_eq : G.card = n
  pow_sum : ∀ m, 0 < m → m < n → ∑ x ∈ G, x ^ m = 0

theorem Dom.sum_eval_eq_zero {G : Finset F} {n : ℕ} (hD : Dom G n) (g : F[X])
    (hg : g.natDegree < n) (h0 : g.coeff 0 = 0) : ∑ x ∈ G, g.eval x = 0 := by
  simp_rw [eval_eq_sum_range' hg]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← mul_sum]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [h0]
  · rw [hD.pow_sum i hpos (mem_range.mp hi), mul_zero]

/-- The error weights `c_x = (u(x) - p(x)) x`. -/
def wt (u : F → F) (p : F[X]) (x : F) : F := (u x - p.eval x) * x

/-- `Φ` is represented on polynomials of degree `≤ e` by the weights `c` on `T`. -/
def Repr (Φ : F[X] →ₗ[F] F) (e : ℕ) (T : Finset F) (c : F → F) : Prop :=
  ∀ f : F[X], f.natDegree ≤ e → Φ f = ∑ x ∈ T, c x * f.eval x

/-- **Error-vector representation.** For a list member `p` (degree `< k`) and `deg f + k < n`,
`Φ(f) = ∑_{x ∈ err p} c_x f(x)`. -/
theorem repr_err {G : Finset F} {n k : ℕ} (hD : Dom G n) (hk : 1 ≤ k) (hkn : k < n) (u : F → F)
    {p : F[X]}
    (hp : p.degree < k) : Repr (synd G u) (n - k - 1) (err G u p) (wt u p) := by
  intro f hf
  have hpd : p.natDegree < k := by
    by_cases hp0 : p = 0
    · simp [hp0]; omega
    · exact (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hzero : ∑ x ∈ G, (X * p * f).eval x = 0 := by
    apply hD.sum_eval_eq_zero
    · have h1 := natDegree_mul_le (p := X * p) (q := f)
      have h2 := natDegree_mul_le (p := (X : F[X])) (q := p)
      have h3 := natDegree_X_le (R := F)
      omega
    · simp [mul_coeff_zero]
  rw [synd_apply]
  have hsplit : ∑ x ∈ G, u x * x * f.eval x
      = ∑ x ∈ G, wt u p x * f.eval x + ∑ x ∈ G, (X * p * f).eval x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    simp only [wt, eval_mul, eval_X]
    ring
  rw [hsplit, hzero, add_zero]
  symm
  apply sum_subset (err_subset G u p)
  intro x hxG hx
  simp only [err, mem_filter, not_and, not_not] at hx
  simp [wt, hx hxG]

/-! ## 3. Local structure (survey Lemmas 3.2, 3.6, 3.7) -/

section Local

variable {Φ : F[X] →ₗ[F] F} {e : ℕ} {T : Finset F} {c : F → F}

theorem repr_loc (hT : T.card = e) (hR : Repr Φ e T c) : Φ (loc T) = 0 := by
  rw [hR _ (by rw [natDegree_loc, hT])]
  exact sum_eq_zero (fun x hx => by rw [eval_loc_eq_zero hx, mul_zero])

theorem mu_ne_zero (h0 : (0 : F) ∉ T) (hc : ∀ x ∈ T, c x ≠ 0) {x : F} (hx : x ∈ T) :
    mu T c x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (fun h => h0 (h ▸ hx)) (hc x hx)) (dZ_ne_zero T x)

/-- `Φ` lies in `span(ev₀, ev_∞) + span(ev_y : y ∈ J)` on polynomials of degree `≤ e`. -/
def HasRep (Φ : F[X] →ₗ[F] F) (e : ℕ) (J : Finset F) : Prop :=
  ∃ α β : F, ∃ γ : F → F, ∀ f : F[X], f.natDegree ≤ e →
    Φ f = α * f.eval 0 + β * f.coeff e + ∑ y ∈ J, γ y * f.eval y

/-- **The `μ` formula.** If `Φ = Σ_T c_x ev_x = α ev₀ + β ev_∞ + Σ_J γ_y ev_y` on degree `≤ e`,
then `μ_T(x) = β + Σ_{y ∈ J} γ_y y Z_{T∖x}(y)` for `x ∈ T`. -/
theorem mu_formula (hT : T.card = e) (hR : Repr Φ e T c) {α β : F} {γ : F → F} {J : Finset F}
    (hJ : ∀ f : F[X], f.natDegree ≤ e →
      Φ f = α * f.eval 0 + β * f.coeff e + ∑ y ∈ J, γ y * f.eval y)
    {x : F} (hx : x ∈ T) :
    mu T c x = β + ∑ y ∈ J, γ y * (y * (loc (T.erase x)).eval y) := by
  have hcard : (T.erase x).card + 1 = e := by
    rw [card_erase_of_mem hx]; have := card_pos.mpr ⟨x, hx⟩; omega
  have hdeg : (X * loc (T.erase x)).natDegree = e := by
    rw [natDegree_X_mul (loc_monic _).ne_zero, natDegree_loc, hcard]
  have hcoeff : (X * loc (T.erase x)).coeff e = 1 := by
    rw [← hcard, coeff_X_mul, coeff_loc_card]
  have h1 := hR _ hdeg.le
  have h2 := hJ _ hdeg.le
  rw [h2] at h1
  have hsum : ∑ z ∈ T, c z * (X * loc (T.erase x)).eval z = c x * (x * dZ T x) := by
    rw [sum_eq_single x]
    · simp [eval_loc_erase_self]
    · intro z hz hzx
      simp [eval_loc_eq_zero (mem_erase.mpr ⟨hzx, hz⟩)]
    · intro h; exact absurd hx h
  rw [hsum] at h1
  simp only [eval_mul, eval_X, zero_mul, mul_zero, zero_add, hcoeff, mul_one] at h1
  unfold mu
  rw [h1]
  ring

/-- **Lagrange at `0`.** For `deg f ≤ |T|` and `0 ∉ T`:
`f(0) = f_e Z_T(0) - Z_T(0) Σ_{x ∈ T} f(x)/(x Z_T'(x))`. -/
theorem lagrange_zero (h0 : (0 : F) ∉ T) (f : F[X]) (hf : f.natDegree ≤ T.card) :
    f.eval 0 = f.coeff T.card * (loc T).eval 0
      - (loc T).eval 0 * ∑ x ∈ T, f.eval x / (x * dZ T x) := by
  set g : F[X] := f - C (f.coeff T.card) * loc T with hg
  have hgdeg : g.degree < T.card := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simp [hg, coeff_loc_card]
    · have h1 : f.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : (loc T).coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_loc]; omega)
      simp [hg, h1, h2]
  have hinj : Set.InjOn (fun x : F => x) (T : Set F) := fun _ _ _ _ h => h
  have hI := Lagrange.eq_interpolate hinj hgdeg
  have hg0 : g.eval 0 = ∑ x ∈ T, f.eval x * ((loc T).eval 0 * ((dZ T x)⁻¹ * (0 - x)⁻¹)) := by
    rw [hI, Lagrange.interpolate_apply, eval_finsetSum]
    refine sum_congr rfl (fun x hx => ?_)
    rw [eval_mul, eval_C, Lagrange.eval_basis_not_at_node hx (fun h : (0 : F) = x => h0 (h ▸ hx))]
    have hgx : g.eval x = f.eval x := by simp [hg, eval_loc_eq_zero hx]
    have hn : Lagrange.nodal T (fun x => x) = loc T := rfl
    have hw : Lagrange.nodalWeight T (fun x => x) x = (dZ T x)⁻¹ := by
      simp [Lagrange.nodalWeight, dZ, prod_inv_distrib]
    rw [hgx, hn, hw]
  have hg0' : g.eval 0 = f.eval 0 - f.coeff T.card * (loc T).eval 0 := by simp [hg]
  rw [hg0'] at hg0
  have hx0 : ∀ x ∈ T, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  have : ∑ x ∈ T, f.eval x * ((loc T).eval 0 * ((dZ T x)⁻¹ * (0 - x)⁻¹))
      = -((loc T).eval 0 * ∑ x ∈ T, f.eval x / (x * dZ T x)) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl (fun x hx => ?_)
    have := hx0 x hx
    have := dZ_ne_zero T x
    field_simp
    ring
  rw [this] at hg0
  linear_combination hg0

/-- **Lemma 3.6.** If `μ_T` is constant (`= v`) on `L ⊆ T`, then
`Φ ∈ span(ev₀, ev_∞) + span(ev_x : x ∈ T ∖ L)` on degree `≤ e`. -/
theorem hasRep_of_levelSet (hT : T.card = e) (h0 : (0 : F) ∉ T) (hR : Repr Φ e T c)
    (L : Finset F) (v : F) (hv : ∀ x ∈ L, mu T c x = v) : HasRep Φ e (T \ L) := by
  have hZ0 : (loc T).eval 0 ≠ 0 := eval_loc_ne_zero h0
  refine ⟨-v / (loc T).eval 0, v, fun x => (mu T c x - v) / (x * dZ T x), fun f hf => ?_⟩
  have hx0 : ∀ x ∈ T, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  have hc : ∀ x ∈ T, c x = mu T c x / (x * dZ T x) := by
    intro x hx
    have := hx0 x hx
    have := dZ_ne_zero T x
    unfold mu
    field_simp
  have hlag := lagrange_zero h0 f (by rw [hT]; exact hf)
  rw [hT] at hlag
  rw [hR f hf]
  have hsplit : ∑ x ∈ T, c x * f.eval x
      = ∑ x ∈ T, (mu T c x - v) / (x * dZ T x) * f.eval x
        + v * ∑ x ∈ T, f.eval x / (x * dZ T x) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun x hx => ?_)
    rw [hc x hx]
    have := hx0 x hx
    have := dZ_ne_zero T x
    field_simp
    ring
  have hsub : ∑ x ∈ T, (mu T c x - v) / (x * dZ T x) * f.eval x
      = ∑ x ∈ T \ L, (mu T c x - v) / (x * dZ T x) * f.eval x := by
    symm
    apply sum_subset sdiff_subset
    intro x hxT hx
    have hxL : x ∈ L := by
      by_contra h
      exact hx (mem_sdiff.mpr ⟨hxT, h⟩)
    simp [hv x hxL]
  rw [hsplit, hsub]
  have hS : ∑ x ∈ T, f.eval x / (x * dZ T x)
      = (f.coeff e * (loc T).eval 0 - f.eval 0) / (loc T).eval 0 := by
    field_simp
    linear_combination hlag
  rw [hS]
  field_simp
  ring

/-- A representation of minimal size has all anchor coefficients nonzero. -/
theorem hasRep_erase {J : Finset F} {α β : F} {γ : F → F}
    (hJ : ∀ f : F[X], f.natDegree ≤ e →
      Φ f = α * f.eval 0 + β * f.coeff e + ∑ y ∈ J, γ y * f.eval y)
    {y : F} (hy : y ∈ J) (hγ : γ y = 0) : HasRep Φ e (J.erase y) := by
  refine ⟨α, β, γ, fun f hf => ?_⟩
  rw [hJ f hf, ← add_sum_erase J _ hy, hγ, zero_mul, zero_add]

/-- **Lemma 3.7 (a), full members.** -/
theorem full_structure (hT : T.card = e) (h0 : (0 : F) ∉ T) (hc : ∀ x ∈ T, c x ≠ 0)
    (hR : Repr Φ e T c) {α β : F} {γ : F → F} {J : Finset F}
    (hJ : ∀ f : F[X], f.natDegree ≤ e →
      Φ f = α * f.eval 0 + β * f.coeff e + ∑ y ∈ J, γ y * f.eval y)
    (hγ : ∀ y ∈ J, γ y ≠ 0) (hJT : J ⊆ T) (hJe : J.card < e) :
    (∀ x ∈ T, x ∉ J → mu T c x = β) ∧ (∀ x ∈ J, mu T c x ≠ β) ∧
      α ≠ 0 ∧ (loc T).eval 0 = -β / α := by
  have hbulk : ∀ x ∈ T, x ∉ J → mu T c x = β := by
    intro x hx hxJ
    rw [mu_formula hT hR hJ hx]
    have : ∑ y ∈ J, γ y * (y * (loc (T.erase x)).eval y) = 0 := by
      apply sum_eq_zero
      intro y hy
      have hyx : y ≠ x := fun h => hxJ (h ▸ hy)
      rw [eval_loc_eq_zero (mem_erase.mpr ⟨hyx, hJT hy⟩), mul_zero, mul_zero]
    rw [this, add_zero]
  refine ⟨hbulk, ?_, ?_⟩
  · intro x hx
    rw [mu_formula hT hR hJ (hJT hx)]
    rw [sum_eq_single x]
    · rw [eval_loc_erase_self]
      intro h
      have h' : γ x * (x * dZ T x) = 0 := by linear_combination h
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hJT hx)
      exact mul_ne_zero (hγ x hx) (mul_ne_zero hx0 (dZ_ne_zero T x)) h'
    · intro y hy hyx
      rw [eval_loc_eq_zero (mem_erase.mpr ⟨hyx, hJT hy⟩), mul_zero, mul_zero]
    · intro h; exact absurd hx h
  · obtain ⟨x, hxT, hxJ⟩ : ∃ x ∈ T, x ∉ J := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      have := card_le_card (show T ⊆ J from h)
      omega
    have hβ : β ≠ 0 := by
      rw [← hbulk x hxT hxJ]
      exact mu_ne_zero h0 hc hxT
    have hloc := repr_loc hT hR
    rw [hJ _ (by rw [natDegree_loc, hT])] at hloc
    have hzero : ∑ y ∈ J, γ y * (loc T).eval y = 0 :=
      sum_eq_zero (fun y hy => by rw [eval_loc_eq_zero (hJT hy), mul_zero])
    rw [hzero, add_zero, ← hT, coeff_loc_card, mul_one] at hloc
    have hα : α ≠ 0 := by
      rintro rfl
      apply hβ
      linear_combination hloc
    refine ⟨hα, ?_⟩
    field_simp
    linear_combination hloc

end Local

/-! ## 4. Good pairs are of type *other*; level sets of non-full members -/

section Pairs

variable {Φ : F[X] →ₗ[F] F} {e : ℕ} {T : Finset F} {c : F → F}

/-- `Z` (the locator of an `(e-2)`-set `R`) is of type *other* (survey Lemma 3.1):
`B ≠ 0`, `(A, C) ≠ (0, 0)`, `B² ≠ A C` with `(A, B, C) = (Φ Z, Φ (X Z), Φ (X² Z))`. -/
def IsOther (Φ : F[X] →ₗ[F] F) (Z : F[X]) : Prop :=
  Φ (X * Z) ≠ 0 ∧ ¬(Φ Z = 0 ∧ Φ (X ^ 2 * Z) = 0) ∧ Φ (X * Z) ^ 2 ≠ Φ Z * Φ (X ^ 2 * Z)

/-- **Lemma 3.2 (consequence).** For an exact member `T` and `x ≠ y` in `T` with
`μ_T(x) ≠ μ_T(y)` and `y ≠ -x`, the set `R = T ∖ {x, y}` is of type *other*. -/
theorem isOther_of_good (hT : T.card = e) (hR : Repr Φ e T c) (hc : ∀ x ∈ T, c x ≠ 0)
    {x y : F} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (hmu : mu T c x ≠ mu T c y) (hanti : x + y ≠ 0) :
    IsOther Φ (loc ((T.erase x).erase y)) := by
  set R := (T.erase x).erase y with hRdef
  have hyx : y ∈ T.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have hyR : y ∉ R := notMem_erase y _
  have hxR : x ∉ R := fun h => (notMem_erase x T) (mem_of_mem_erase h)
  have hRT : R ⊆ T := fun z hz => mem_of_mem_erase (mem_of_mem_erase hz)
  have hRcard : R.card + 2 = e := by
    rw [hRdef, card_erase_of_mem hyx, card_erase_of_mem hx]
    have h2 : 2 ≤ T.card := by
      have := card_le_card (show ({x, y} : Finset F) ⊆ T by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact hx
        · rw [mem_singleton.mp hz]; exact hy)
      rwa [card_pair hxy] at this
    omega
  have key : ∀ i : ℕ, i ≤ 2 → Φ (X ^ i * loc R)
      = c x * (loc R).eval x * x ^ i + c y * (loc R).eval y * y ^ i := by
    intro i hi
    have hdeg : (X ^ i * loc R).natDegree ≤ e := by
      have h1 := natDegree_mul_le (p := (X : F[X]) ^ i) (q := loc R)
      have h2 := natDegree_X_pow_le (R := F) i
      rw [natDegree_loc] at h1
      omega
    rw [hR _ hdeg, sum_eq_add_of_mem x y hx hy hxy]
    · simp only [eval_mul, eval_pow, eval_X]
      ring
    · intro z hz hzxy
      rw [eval_mul, eval_loc_eq_zero (mem_erase.mpr ⟨hzxy.2, mem_erase.mpr ⟨hzxy.1, hz⟩⟩),
        mul_zero, mul_zero]
  have hA := key 0 (by norm_num)
  have hB := key 1 (by norm_num)
  have hC := key 2 le_rfl
  simp only [pow_zero, one_mul, pow_one] at hA hB
  have hdx : dZ T x = (x - y) * (loc R).eval x := by
    rw [dZ, ← insert_erase hyx, prod_insert hyR, eval_loc]
  have hdy : dZ T y = (y - x) * (loc R).eval y := by
    have hxy' : x ∈ T.erase y := mem_erase.mpr ⟨hxy, hx⟩
    have hR' : (T.erase y).erase x = R := by rw [hRdef, erase_right_comm]
    rw [dZ, ← insert_erase hxy', hR', prod_insert hxR, eval_loc]
  set a := c x * (loc R).eval x with ha
  set b := c y * (loc R).eval y with hb
  have ha0 : a ≠ 0 := mul_ne_zero (hc x hx) (eval_loc_ne_zero hxR)
  have hb0 : b ≠ 0 := mul_ne_zero (hc y hy) (eval_loc_ne_zero hyR)
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hmudiff : mu T c x - mu T c y = (x - y) * Φ (X * loc R) := by
    rw [hB]
    unfold mu
    rw [hdx, hdy, ha, hb]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hmu
    have := hmudiff
    rw [h0, mul_zero] at this
    exact sub_eq_zero.mp this
  · rintro ⟨h1, h2⟩
    rw [hA] at h1
    rw [hC] at h2
    have hb' : b = -a := by linear_combination h1
    rw [hb'] at h2
    have : a * ((x - y) * (x + y)) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · exact ha0 h
    · rcases mul_eq_zero.mp h with h | h
      · exact hsub h
      · exact hanti h
  · rw [hA, hB, hC]
    intro h
    have : a * b * (x - y) ^ 2 = 0 := by linear_combination -h
    exact mul_ne_zero (mul_ne_zero ha0 hb0) (pow_ne_zero 2 hsub) this

/-- **Lemma 3.7 (b), non-full members.** If the minimal anchor set `J` is not contained in the
exact member `T`, every level set of `μ_T` has at most `|J|` points. -/
theorem nonfull_levelSet_le (hT : T.card = e) (hR : Repr Φ e T c)
    {α β : F} {γ : F → F} {J : Finset F}
    (hJ : ∀ f : F[X], f.natDegree ≤ e →
      Φ f = α * f.eval 0 + β * f.coeff e + ∑ y ∈ J, γ y * f.eval y)
    (hγ : ∀ y ∈ J, γ y ≠ 0) (hJ0 : (0 : F) ∉ J) (hJT : ¬ J ⊆ T) (v : F) :
    (T.filter (fun x => mu T c x = v)).card ≤ J.card := by
  set J' := J \ T with hJ'
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 ∈ J' := by
    by_contra h
    simp only [not_exists] at h
    apply hJT
    intro z hz
    by_contra hzT
    exact h z (mem_sdiff.mpr ⟨hz, hzT⟩)
  set Q : F[X] := ∑ y ∈ J', C (γ y * y * (loc T).eval y) * ∏ y' ∈ J'.erase y, (C y' - X)
      - C (v - β) * ∏ y ∈ J', (C y - X) with hQ
  have hevalprod : ∀ (S : Finset F) (x : F), (∏ y ∈ S, (C y - X)).eval x = ∏ y ∈ S, (y - x) := by
    intro S x; simp [eval_prod]
  -- roots
  have hroot : ∀ x ∈ T, x ∉ J → mu T c x = v → Q.eval x = 0 := by
    intro x hx hxJ hmu
    have hmu' := mu_formula hT hR hJ hx
    have hsub : ∑ y ∈ J, γ y * (y * (loc (T.erase x)).eval y)
        = ∑ y ∈ J', γ y * (y * (loc (T.erase x)).eval y) := by
      symm
      apply sum_subset sdiff_subset
      intro y hyJ hyJ'
      have hyT : y ∈ T := by
        by_contra h; exact hyJ' (mem_sdiff.mpr ⟨hyJ, h⟩)
      have hyx : y ≠ x := fun h => hxJ (h ▸ hyJ)
      rw [eval_loc_eq_zero (mem_erase.mpr ⟨hyx, hyT⟩), mul_zero, mul_zero]
    rw [hsub, hmu] at hmu'
    have hlocT : ∀ y, (loc T).eval y = (y - x) * (loc (T.erase x)).eval y := by
      intro y
      rw [loc_erase hx, eval_mul]
      simp
    have hxJ' : x ∉ J' := fun h => (mem_sdiff.mp h).2 hx
    simp only [hQ, eval_sub, eval_finsetSum, eval_mul, eval_C, hevalprod]
    have hterm : ∀ y ∈ J', γ y * y * (loc T).eval y * ∏ y' ∈ J'.erase y, (y' - x)
        = γ y * (y * (loc (T.erase x)).eval y) * ∏ y' ∈ J', (y' - x) := by
      intro y hy
      rw [hlocT y, ← mul_prod_erase J' (fun y' => y' - x) hy]
      ring
    rw [sum_congr rfl hterm, ← sum_mul, hmu']
    ring
  have hQ0 : Q ≠ 0 := by
    intro hQz
    have h := congrArg (eval y0) hQz
    simp only [hQ, eval_sub, eval_finsetSum, eval_mul, eval_C, hevalprod, eval_zero] at h
    rw [prod_eq_zero (f := fun y => y - y0) hy0 (sub_self y0), mul_zero, sub_zero,
      sum_eq_single y0] at h
    · have hy0J : y0 ∈ J := (mem_sdiff.mp hy0).1
      have hy0T : y0 ∉ T := (mem_sdiff.mp hy0).2
      have hy00 : y0 ≠ 0 := fun h => hJ0 (h ▸ hy0J)
      have hp : ∏ y' ∈ J'.erase y0, (y' - y0) ≠ 0 :=
        prod_ne_zero_iff.mpr (fun y' hy' h => (ne_of_mem_erase hy') (sub_eq_zero.mp h))
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hγ y0 hy0J) hy00) (eval_loc_ne_zero hy0T)) hp h
    · intro y _ hyy0
      rw [prod_eq_zero (f := fun y => y - y0) (mem_erase.mpr ⟨Ne.symm hyy0, hy0⟩) (sub_self y0),
        mul_zero]
    · intro h; exact absurd hy0 h
  have hQdeg : Q.natDegree ≤ J'.card := by
    have hlin : ∀ y : F, (C y - X : F[X]).natDegree ≤ 1 := by
      intro y
      have := natDegree_sub_le (C y) (X : F[X])
      simp at this
      omega
    have hprod : ∀ S : Finset F, (∏ y ∈ S, (C y - X : F[X])).natDegree ≤ S.card := by
      intro S
      calc (∏ y ∈ S, (C y - X : F[X])).natDegree ≤ ∑ y ∈ S, (C y - X : F[X]).natDegree :=
            natDegree_prod_le _ _
        _ ≤ ∑ _y ∈ S, 1 := sum_le_sum (fun y _ => hlin y)
        _ = S.card := by simp
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_sum_le_of_forall_le
      intro y hy
      apply (natDegree_C_mul_le _ _).trans
      apply (hprod _).trans
      rw [card_erase_of_mem hy]
      omega
    · exact (natDegree_C_mul_le _ _).trans (hprod _)
  -- split the level set
  set lev := T.filter (fun x => mu T c x = v)
  have h1 : (lev.filter (fun x => x ∈ J)).card ≤ (J ∩ T).card := by
    apply card_le_card
    intro x hx
    simp only [lev, mem_filter] at hx
    exact mem_inter.mpr ⟨hx.2, hx.1.1⟩
  have h2 : (lev.filter (fun x => x ∉ J)).card ≤ J'.card := by
    calc (lev.filter (fun x => x ∉ J)).card ≤ Q.roots.toFinset.card := by
          apply card_le_card
          intro x hx
          simp only [lev, mem_filter] at hx
          rw [Multiset.mem_toFinset, mem_roots hQ0]
          exact hroot x hx.1.1 hx.2 hx.1.2
      _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := card_roots' Q
      _ ≤ J'.card := hQdeg
  have h3 := card_filter_add_card_filter_not (s := lev) (p := fun x => x ∈ J)
  have h4 : (J ∩ T).card + J'.card = J.card := by
    rw [hJ', add_comm]
    exact card_sdiff_add_card_inter J T
  omega

end Pairs

/-! ## 5. Counting good pairs -/

section Count

/-- Ordered pairs `(x, y)`, `x ≠ y` in `T`, with `m x ≠ m y` and `x + y ≠ 0`. -/
def good (T : Finset F) (m : F → F) : Finset (F × F) :=
  T.offDiag.filter (fun q => m q.1 ≠ m q.2 ∧ q.1 + q.2 ≠ 0)

theorem card_good_nonfull (T : Finset F) (m : F → F) (lam : ℕ) (hlam : 1 ≤ lam)
    (hle : lam + 1 ≤ T.card) (hlev : ∀ v, (T.filter (fun x => m x = v)).card ≤ lam) :
    T.card * (T.card - 1 - lam) ≤ (good T m).card := by
  set B1 := T.offDiag.filter (fun q => m q.1 = m q.2)
  set B2 := T.offDiag.filter (fun q => q.1 + q.2 = 0)
  have hB1 : B1.card ≤ (lam - 1) * T.card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
    · intro q hq
      exact (mem_offDiag.mp (mem_filter.mp hq).1).1
    · intro x hx
      calc (B1.filter (fun q => q.1 = x)).card
          ≤ (((T.filter (fun z => m z = m x)).erase x).image (fun z => (x, z))).card := by
            apply card_le_card
            intro q hq
            simp only [B1, mem_filter, mem_offDiag] at hq
            obtain ⟨⟨⟨_, hq2, hne⟩, hm⟩, rfl⟩ := hq
            exact mem_image.mpr ⟨q.2, mem_erase.mpr ⟨Ne.symm hne,
              mem_filter.mpr ⟨hq2, hm.symm⟩⟩, rfl⟩
        _ ≤ ((T.filter (fun z => m z = m x)).erase x).card := card_image_le
        _ = (T.filter (fun z => m z = m x)).card - 1 :=
            card_erase_of_mem (mem_filter.mpr ⟨hx, rfl⟩)
        _ ≤ lam - 1 := Nat.sub_le_sub_right (hlev _) 1
  have hB2 : B2.card ≤ 1 * T.card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
    · intro q hq
      exact (mem_offDiag.mp (mem_filter.mp hq).1).1
    · intro x _
      calc (B2.filter (fun q => q.1 = x)).card ≤ ({(x, -x)} : Finset (F × F)).card := by
            apply card_le_card
            intro q hq
            simp only [B2, mem_filter] at hq
            obtain ⟨⟨_, hs⟩, rfl⟩ := hq
            rw [mem_singleton]
            ext
            · rfl
            · simp only; linear_combination hs
        _ = 1 := card_singleton _
  have hbad : (T.offDiag.filter (fun q => ¬(m q.1 ≠ m q.2 ∧ q.1 + q.2 ≠ 0))).card
      ≤ B1.card + B2.card := by
    apply (card_le_card _).trans (card_union_le _ _)
    intro q hq
    simp only [mem_filter] at hq
    simp only [B1, B2, mem_union, mem_filter]
    by_cases h : m q.1 = m q.2
    · exact Or.inl ⟨hq.1, h⟩
    · right
      refine ⟨hq.1, ?_⟩
      by_contra h'
      exact hq.2 ⟨h, h'⟩
  have hsplit := card_filter_add_card_filter_not (s := T.offDiag)
    (p := fun q => m q.1 ≠ m q.2 ∧ q.1 + q.2 ≠ 0)
  rw [offDiag_card] at hsplit
  have hid : T.card * (T.card - 1 - lam) + (lam - 1) * T.card + 1 * T.card + T.card
      = T.card * T.card := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hlam
    rw [hr, hs]
    simp only [Nat.add_sub_cancel_left, show ∀ a b : ℕ, 1 + a + 1 + b - 1 - (1 + a) = b by
      intro a b; omega, Nat.add_sub_cancel_left]
    ring
  have hTT : T.card ≤ T.card * T.card := Nat.le_mul_self _
  unfold good
  omega

theorem card_good_full (T J : Finset F) (m : F → F) (β : F) (hJT : J ⊆ T)
    (hbulk : ∀ x ∈ T, x ∉ J → m x = β) (hJ : ∀ x ∈ J, m x ≠ β) :
    2 * (J.card * (T.card - J.card) - J.card) ≤ (good T m).card := by
  set A := (J ×ˢ (T \ J)).filter (fun q => q.1 + q.2 ≠ 0) with hAdef
  have hA : J.card * (T.card - J.card) - J.card ≤ A.card := by
    have hprod : (J ×ˢ (T \ J)).card = J.card * (T.card - J.card) := by
      rw [card_product, card_sdiff_of_subset hJT]
    have hneg : ((J ×ˢ (T \ J)).filter (fun q => ¬(q.1 + q.2 ≠ 0))).card ≤ 1 * J.card := by
      apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
      · intro q hq
        exact (mem_product.mp (mem_filter.mp hq).1).1
      · intro x _
        calc (((J ×ˢ (T \ J)).filter (fun q => ¬(q.1 + q.2 ≠ 0))).filter
              (fun q => q.1 = x)).card ≤ ({(x, -x)} : Finset (F × F)).card := by
              apply card_le_card
              intro q hq
              simp only [mem_filter, not_not] at hq
              obtain ⟨⟨_, hs⟩, rfl⟩ := hq
              rw [mem_singleton]
              ext
              · rfl
              · simp only; linear_combination hs
          _ = 1 := card_singleton _
    have := card_filter_add_card_filter_not (s := J ×ˢ (T \ J)) (p := fun q => q.1 + q.2 ≠ 0)
    rw [← hAdef] at this
    omega
  have hsub : A ∪ A.image Prod.swap ⊆ good T m := by
    intro q hq
    rcases mem_union.mp hq with hq | hq
    · simp only [A, mem_filter, mem_product, mem_sdiff] at hq
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hq
      simp only [good, mem_filter, mem_offDiag]
      refine ⟨⟨hJT h1, h2, fun h => h3 (h ▸ h1)⟩, ?_, h4⟩
      rw [hbulk _ h2 h3]
      exact hJ _ h1
    · obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
      simp only [A, mem_filter, mem_product, mem_sdiff] at hq'
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hq'
      simp only [good, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap]
      refine ⟨⟨h2, hJT h1, fun h => h3 (h ▸ h1)⟩, ?_, by rwa [add_comm]⟩
      rw [hbulk _ h2 h3]
      exact Ne.symm (hJ _ h1)
  have hdisj : Disjoint A (A.image Prod.swap) := by
    rw [disjoint_left]
    intro q hq hq'
    obtain ⟨q', hq'', rfl⟩ := mem_image.mp hq'
    simp only [A, mem_filter, mem_product, mem_sdiff, Prod.fst_swap] at hq hq''
    exact hq''.1.2.2 hq.1.1
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ Prod.swap_injective] at hc
  omega

end Count

/-! ## 6. Global counting: short members, the double count, Theorem R1 -/

section Global

variable {G : Finset F} {n k : ℕ}

/-- The involution-lemma hypothesis `IL_c` for the domain `G` and the functional `Φ`: an
`(e-2)`-set of type *other* lies in at most `c` raw members. In characteristic `0` with
`G ⊆ μ_{2^ν}` this holds with `c = 3` (lane 18, `card_rawMembers_le_three`). -/
def ILBound (G : Finset F) (Φ : F[X] →ₗ[F] F) (c : ℕ) : Prop :=
  ∀ Z : F[X], IsOther Φ Z → ∀ S : Finset (Finset F),
    (∀ s ∈ S, ∃ x y, x ≠ y ∧ s = {x, y} ∧ x ∈ G ∧ y ∈ G ∧
      Φ (Z * ((X - C x) * (X - C y))) = 0) → S.card ≤ c

theorem mem_agr_iff {u : F → F} {p : F[X]} {x : F} :
    x ∈ agr G u p ↔ x ∈ G ∧ x ∉ err G u p := by
  simp only [agr, err, mem_filter, not_and, not_not]
  exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩

/-- Two list members with the same error set coincide. -/
theorem eq_of_err_eq {u : F → F} {p p' : F[X]} (hp : IsMem G u k p) (hp' : IsMem G u k p')
    (h : err G u p = err G u p') : p = p' := by
  apply eq_of_degree_sub_lt_of_eval_finset_eq (agr G u p)
  · calc (p - p').degree ≤ max p.degree p'.degree := degree_sub_le _ _
      _ < k := max_lt hp.1 hp'.1
      _ ≤ (agr G u p).card := by exact_mod_cast (show k ≤ (agr G u p).card by have := hp.2; omega)
  · intro x hx
    have hx' : x ∈ agr G u p' := by
      rw [mem_agr_iff] at hx ⊢
      rw [← h]; exact hx
    simp only [agr, mem_filter] at hx hx'
    rw [hx.2, hx'.2]

/-- **Short members** (agreement `≥ k + 2`): at most `C(n, k)/C(k+2, k)` of them. -/
theorem short_bound (hD : Dom G n) (u : F → F) (LS : Finset F[X])
    (hLS : ∀ p ∈ LS, p.degree < k ∧ k + 2 ≤ (agr G u p).card) :
    LS.card * (k + 2).choose k ≤ n.choose k := by
  set Q := LS.sigma (fun p => (agr G u p).powersetCard k)
  have h1 : LS.card * (k + 2).choose k ≤ Q.card := by
    calc LS.card * (k + 2).choose k = ∑ _p ∈ LS, (k + 2).choose k := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ LS, ((agr G u p).powersetCard k).card := by
          apply sum_le_sum
          intro p hp
          rw [card_powersetCard]
          exact Nat.choose_le_choose k (hLS p hp).2
      _ = Q.card := (card_sigma _ _).symm
  have h2 : Q.card ≤ (G.powersetCard k).card := by
    apply card_le_card_of_injOn (fun a => a.2)
    · intro a ha
      rw [mem_coe] at ha
      simp only [Q, mem_sigma, mem_powersetCard] at ha
      rw [mem_coe, mem_powersetCard]
      exact ⟨ha.2.1.trans (filter_subset _ _), ha.2.2⟩
    · intro a ha b hb hab
      simp only [Q, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard] at ha hb
      simp only at hab
      obtain ⟨p, K⟩ := a
      obtain ⟨p', K'⟩ := b
      simp only at hab ha hb
      subst hab
      have : p = p' := by
        apply eq_of_degree_sub_lt_of_eval_finset_eq K
        · calc (p - p').degree ≤ max p.degree p'.degree := degree_sub_le _ _
            _ < k := max_lt (hLS p ha.1).1 (hLS p' hb.1).1
            _ = K.card := by rw [ha.2.2]
        · intro x hx
          have hx1 := ha.2.1 hx
          have hx2 := hb.2.1 hx
          simp only [agr, mem_filter] at hx1 hx2
          rw [hx1.2, hx2.2]
      subst this
      rfl
  rw [card_powersetCard, hD.card_eq] at h2
  omega

/-- **The double count.** Over the exact members `p`, the number of ordered good pairs of
`err p` is at most `2 c C(n, e - 2)`. -/
theorem double_count (hD : Dom G n) (hk : 1 ≤ k) (hkn : k + 3 ≤ n) (u : F → F) (c3 : ℕ)
    (hIL : ILBound G (synd G u) c3) (LE : Finset F[X])
    (hLE : ∀ p ∈ LE, IsMem G u k p ∧ (err G u p).card = n - k - 1) :
    ∑ p ∈ LE, (good (err G u p) (mu (err G u p) (wt u p))).card
      ≤ 2 * c3 * n.choose (n - k - 1 - 2) := by
  classical
  set e := n - k - 1 with he
  set Φ := synd G u
  set Q := LE.sigma (fun p => good (err G u p) (mu (err G u p) (wt u p)))
  set W := ((G.powersetCard (e - 2)).filter (fun R => IsOther Φ (loc R))).sigma
    (fun R => G.offDiag.filter (fun q => Φ (loc R * ((X - C q.1) * (X - C q.2))) = 0))
  have hR : ∀ p ∈ LE, Repr Φ e (err G u p) (wt u p) :=
    fun p hp => repr_err hD hk (by omega) u (hLE p hp).1.1
  have hc : ∀ p ∈ LE, ∀ x ∈ err G u p, wt u p x ≠ 0 := by
    intro p _ x hx
    simp only [err, mem_filter] at hx
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx.2)) (fun h => hD.zero_not_mem (h ▸ hx.1))
  have hQW : Q.card ≤ W.card := by
    apply card_le_card_of_injOn
      (fun a => (⟨((err G u a.1).erase a.2.1).erase a.2.2, a.2⟩ : Σ _ : Finset F, F × F))
    · intro a ha
      simp only [Q, coe_sigma, Set.mem_sigma_iff, mem_coe] at ha
      obtain ⟨hp, hq⟩ := ha
      simp only [good, mem_filter, mem_offDiag] at hq
      obtain ⟨⟨hx, hy, hxy⟩, hmu, hanti⟩ := hq
      set T := err G u a.1
      have hTG : T ⊆ G := err_subset G u a.1
      have hTc : T.card = e := (hLE a.1 hp).2
      simp only [W, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_powersetCard,
        mem_offDiag]
      have hyx : a.2.2 ∈ T.erase a.2.1 := mem_erase.mpr ⟨Ne.symm hxy, hy⟩
      refine ⟨⟨⟨fun z hz => hTG (mem_of_mem_erase (mem_of_mem_erase hz)), ?_⟩,
        isOther_of_good hTc (hR _ hp) (hc _ hp) hx hy hxy hmu hanti⟩,
        ⟨hTG hx, hTG hy, hxy⟩, ?_⟩
      · rw [card_erase_of_mem hyx, card_erase_of_mem hx, hTc]; omega
      · have hloc : loc T
            = loc ((T.erase a.2.1).erase a.2.2) * ((X - C a.2.1) * (X - C a.2.2)) := by
          rw [loc_erase hx, loc_erase hyx]; ring
        rw [← hloc]
        exact repr_loc hTc (hR _ hp)
    · intro a ha b hb hab
      simp only [Q, coe_sigma, Set.mem_sigma_iff, mem_coe] at ha hb
      obtain ⟨p, q⟩ := a
      obtain ⟨p', q'⟩ := b
      simp only [Sigma.mk.injEq] at hab
      obtain ⟨hRR, hqq⟩ := hab
      have hqq' : q = q' := eq_of_heq hqq
      subst hqq'
      simp only [good, mem_filter, mem_offDiag] at ha hb
      have hT : err G u p = err G u p' := by
        rw [← insert_erase ha.2.1.1,
          ← insert_erase (mem_erase.mpr ⟨Ne.symm ha.2.1.2.2, ha.2.1.2.1⟩),
          ← insert_erase hb.2.1.1, ← insert_erase (mem_erase.mpr ⟨Ne.symm hb.2.1.2.2, hb.2.1.2.1⟩),
          hRR]
      rw [eq_of_err_eq (hLE p ha.1).1 (hLE p' hb.1).1 hT]
  have hW : W.card ≤ 2 * c3 * n.choose (e - 2) := by
    rw [card_sigma]
    calc ∑ R ∈ (G.powersetCard (e - 2)).filter (fun R => IsOther Φ (loc R)),
          (G.offDiag.filter (fun q => Φ (loc R * ((X - C q.1) * (X - C q.2))) = 0)).card
        ≤ ∑ _R ∈ (G.powersetCard (e - 2)).filter (fun R => IsOther Φ (loc R)), 2 * c3 := by
          apply sum_le_sum
          intro R hR'
          have hRo := (mem_filter.mp hR').2
          set WR := G.offDiag.filter (fun q => Φ (loc R * ((X - C q.1) * (X - C q.2))) = 0)
          set S := WR.image (fun q => ({q.1, q.2} : Finset F))
          have hS : S.card ≤ c3 := by
            apply hIL (loc R) hRo S
            intro s hs
            obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
            simp only [WR, mem_filter, mem_offDiag] at hq
            exact ⟨q.1, q.2, hq.1.2.2, rfl, hq.1.1, hq.1.2.1, hq.2⟩
          have hsub : WR ⊆ S.biUnion (fun s => s.offDiag) := by
            intro q hq
            rw [mem_biUnion]
            refine ⟨{q.1, q.2}, mem_image_of_mem _ hq, ?_⟩
            simp only [WR, mem_filter, mem_offDiag] at hq
            rw [mem_offDiag]
            exact ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), hq.1.2.2⟩
          calc WR.card ≤ (S.biUnion (fun s => s.offDiag)).card := card_le_card hsub
            _ ≤ ∑ s ∈ S, s.offDiag.card := card_biUnion_le
            _ ≤ ∑ _s ∈ S, 2 := by
                apply sum_le_sum
                intro s hs
                obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
                simp only [WR, mem_filter, mem_offDiag] at hq
                rw [offDiag_card, card_pair hq.1.2.2]
            _ = 2 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ 2 * c3 := by omega
      _ = ((G.powersetCard (e - 2)).filter (fun R => IsOther Φ (loc R))).card * (2 * c3) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ (G.powersetCard (e - 2)).card * (2 * c3) :=
          Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
      _ = 2 * c3 * n.choose (e - 2) := by rw [card_powersetCard, hD.card_eq, mul_comm]
  have hQ : Q.card = ∑ p ∈ LE, (good (err G u p) (mu (err G u p) (wt u p))).card := card_sigma _ _
  omega

end Global

/-! ## 7. Theorem R1, abstract form -/

section Main

variable {G : Finset F} {n k : ℕ}

/-- **Theorem R1 (survey Section 3.3), abstract form, any field.** Let `G` be an evaluation
domain of size `n` with vanishing power sums (`Dom`), `1 ≤ k`, `k + 3 ≤ n`, `e = n - k - 1`,
`u` a received word whose syndrome functional satisfies `IL_c`. For every finite set `L` of
codewords of `RS[G, k]` (polynomials of degree `< k`) with agreement `≥ k + 1` with `u`,
one of the following holds:
1. `L` consists of short members only: `|L| C(k+2, k) ≤ C(n, k)`;
2. the centre is **rational** (`Φ ∈ span(ev₀, ev_∞)`) and `|L|` is at most the number of
   `e`-subsets `T ⊆ G` with a fixed value `Z_T(0)` (a product class);
3. the centre is **not rational**; then for some `1 ≤ j ≤ e - 1` (the anchor complexity),
   `y₀ ∈ G` and `z₀`, `|L| ≤ F + M + S` with `S C(k+2,k) ≤ C(n,k)`,
   `F ≤ #{T : y₀ ∈ T, Z_T(0) = z₀}` and
   `F · 2(j(e-j) - j) + M · e(e - 1 - min(j, e-j)) ≤ 2 c C(n, e-2)`. -/
theorem r1_core (hD : Dom G n) (hk : 1 ≤ k) (hkn : k + 3 ≤ n) (u : F → F) (c3 : ℕ)
    (hIL : ILBound G (synd G u) c3) (L : Finset F[X]) (hL : ∀ p ∈ L, IsMem G u k p) :
    (L.card * (k + 2).choose k ≤ n.choose k) ∨
    (HasRep (synd G u) (n - k - 1) ∅ ∧ ∃ z0 : F,
      L.card ≤ ((G.powersetCard (n - k - 1)).filter (fun T => (loc T).eval 0 = z0)).card) ∨
    (¬ HasRep (synd G u) (n - k - 1) ∅ ∧ ∃ j : ℕ, ∃ y0 z0 : F, ∃ Fc M S : ℕ,
      1 ≤ j ∧ j + 1 ≤ n - k - 1 ∧ y0 ∈ G ∧ L.card ≤ Fc + M + S ∧
      S * (k + 2).choose k ≤ n.choose k ∧
      Fc ≤ ((G.powersetCard (n - k - 1)).filter
        (fun T => y0 ∈ T ∧ (loc T).eval 0 = z0)).card ∧
      Fc * (2 * (j * ((n - k - 1) - j) - j))
        + M * ((n - k - 1) * ((n - k - 1) - 1 - min j ((n - k - 1) - j)))
        ≤ 2 * c3 * n.choose ((n - k - 1) - 2)) := by
  classical
  set e := n - k - 1 with he
  set Φ := synd G u with hΦ
  have hcard_err : ∀ p ∈ L, (err G u p).card ≤ e := by
    intro p hp
    have h1 := card_agr_add_card_err G u p
    have h2 := (hL p hp).2
    rw [hD.card_eq] at h1
    omega
  have hR : ∀ p ∈ L, Repr Φ e (err G u p) (wt u p) :=
    fun p hp => repr_err hD hk (by omega) u (hL p hp).1
  have hc : ∀ p ∈ L, ∀ x ∈ err G u p, wt u p x ≠ 0 := by
    intro p _ x hx
    simp only [err, mem_filter] at hx
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx.2)) (fun h => hD.zero_not_mem (h ▸ hx.1))
  have h0 : ∀ p : F[X], (0 : F) ∉ err G u p := fun p h => hD.zero_not_mem (err_subset G u p h)
  set LE := L.filter (fun p => (err G u p).card = e) with hLEdef
  set LS := L.filter (fun p => ¬ (err G u p).card = e) with hLSdef
  have hLsplit : LE.card + LS.card = L.card := card_filter_add_card_filter_not _
  have hLS : LS.card * (k + 2).choose k ≤ n.choose k := by
    apply short_bound hD u LS
    intro p hp
    rw [hLSdef, mem_filter] at hp
    refine ⟨(hL p hp.1).1, ?_⟩
    have h1 := card_agr_add_card_err G u p
    have h2 := hcard_err p hp.1
    rw [hD.card_eq] at h1
    have := hp.2
    omega
  have hLEmem : ∀ p ∈ LE, p ∈ L ∧ (err G u p).card = e := fun p hp => mem_filter.mp hp
  -- injection of exact members into error sets
  have hinj : Set.InjOn (fun p => err G u p) (LE : Set F[X]) := by
    intro p hp p' hp' h
    rw [mem_coe] at hp hp'
    exact eq_of_err_eq (hL p (hLEmem p hp).1) (hL p' (hLEmem p' hp').1) h
  by_cases hLE0 : LE = ∅
  · left
    rw [hLE0, card_empty, zero_add] at hLsplit
    rw [← hLsplit]
    exact hLS
  obtain ⟨p0, hp0⟩ := nonempty_iff_ne_empty.mpr hLE0
  have hT0 : (err G u p0).card = e := (hLEmem p0 hp0).2
  have hex : ∃ j, ∃ J : Finset F, J ⊆ G ∧ J.card = j ∧ HasRep Φ e J :=
    ⟨e, err G u p0, err_subset G u p0, hT0, 0, 0, wt u p0, fun f hf => by
      rw [hR p0 (hLEmem p0 hp0).1 f hf]; simp⟩
  set j := Nat.find hex with hjdef
  obtain ⟨J, hJG, hJc, α, β, γ, hJ⟩ := Nat.find_spec hex
  have hmin : ∀ J' : Finset F, J' ⊆ G → HasRep Φ e J' → j ≤ J'.card :=
    fun J' h1 h2 => Nat.find_min' hex ⟨J', h1, rfl, h2⟩
  have hγ : ∀ y ∈ J, γ y ≠ 0 := by
    intro y hy hγy
    have h1 := hmin (J.erase y) ((erase_subset y J).trans hJG) (hasRep_erase hJ hy hγy)
    rw [card_erase_of_mem hy] at h1
    have : 0 < J.card := card_pos.mpr ⟨y, hy⟩
    omega
  have hJ0 : (0 : F) ∉ J := fun h => hD.zero_not_mem (hJG h)
  -- level sets of exact members have size `≤ e - j`
  have hlevE : ∀ p ∈ LE, ∀ v : F,
      ((err G u p).filter (fun x => mu (err G u p) (wt u p) x = v)).card + j ≤ e := by
    intro p hp v
    have hTc : (err G u p).card = e := (hLEmem p hp).2
    have hrep := hasRep_of_levelSet hTc (h0 p) (hR p (hLEmem p hp).1)
      ((err G u p).filter (fun x => mu (err G u p) (wt u p) x = v)) v
      (fun x hx => (mem_filter.mp hx).2)
    have h1 := hmin _ (sdiff_subset.trans (err_subset G u p)) hrep
    rw [card_sdiff_of_subset (filter_subset _ _), hTc] at h1
    have := card_le_card (filter_subset (fun x => mu (err G u p) (wt u p) x = v) (err G u p))
    rw [hTc] at this
    omega
  have he2 : 2 ≤ e := by omega
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∈ err G u p0 := card_pos.mp (by omega)
  have hje : j + 1 ≤ e := by
    have h1 := hlevE p0 hp0 (mu (err G u p0) (wt u p0) x0)
    have h2 : 1 ≤ ((err G u p0).filter
        (fun x => mu (err G u p0) (wt u p0) x = mu (err G u p0) (wt u p0) x0)).card :=
      card_pos.mpr ⟨x0, mem_filter.mpr ⟨hx0, rfl⟩⟩
    omega
  by_cases hj0 : j = 0
  · -- rational centre
    right; left
    have hJe : J = ∅ := card_eq_zero.mp (by omega)
    subst hJe
    refine ⟨⟨α, β, γ, hJ⟩, -β / α, ?_⟩
    have hfull : ∀ p ∈ LE, α ≠ 0 ∧ (loc (err G u p)).eval 0 = -β / α ∧
        ∀ x ∈ err G u p, mu (err G u p) (wt u p) x = β := by
      intro p hp
      obtain ⟨hb, -, hα, hz⟩ := full_structure (hLEmem p hp).2 (h0 p) (hc p (hLEmem p hp).1)
        (hR p (hLEmem p hp).1) hJ (fun y hy => absurd hy (notMem_empty y)) (empty_subset _)
        (by rw [card_empty]; omega)
      exact ⟨hα, hz, fun x hx => hb x hx (notMem_empty x)⟩
    have hβ : β ≠ 0 := by
      rw [← (hfull p0 hp0).2.2 x0 hx0]
      exact mu_ne_zero (h0 p0) (hc p0 (hLEmem p0 hp0).1) hx0
    have hLS0 : LS = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hne
      rw [hLSdef, mem_filter] at hp
      set D := err G u p
      have hDe : D.card < e := lt_of_le_of_ne (hcard_err p hp.1) hp.2
      set f : F[X] := loc D * X ^ (e - D.card) with hf
      have hfdeg : f.natDegree = e := by
        rw [hf, (loc_monic D).natDegree_mul (monic_X_pow _), natDegree_loc, natDegree_X_pow]
        omega
      have hfm : f.Monic := (loc_monic D).mul (monic_X_pow _)
      have h1 := hR p hp.1 f hfdeg.le
      have h2 := hJ f hfdeg.le
      have hz : ∑ x ∈ D, wt u p x * f.eval x = 0 :=
        sum_eq_zero (fun x hx => by rw [hf, eval_mul, eval_loc_eq_zero hx, zero_mul, mul_zero])
      have hf0 : f.eval 0 = 0 := by
        rw [hf, eval_mul, eval_pow, eval_X, zero_pow (by omega), mul_zero]
      have hfe : f.coeff e = 1 := by
        have := hfm.coeff_natDegree
        rwa [hfdeg] at this
      rw [h1, hz, hf0, hfe, sum_empty] at h2
      apply hβ
      linear_combination -h2
    rw [hLS0, card_empty, add_zero] at hLsplit
    rw [← hLsplit]
    apply card_le_card_of_injOn (fun p => err G u p) _ hinj
    intro p hp
    rw [mem_coe] at hp
    rw [mem_coe, mem_filter, mem_powersetCard]
    exact ⟨⟨err_subset G u p, (hLEmem p hp).2⟩, (hfull p hp).2.1⟩
  · -- non-rational centre
    right; right
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    refine ⟨fun hrat => ?_, ?_⟩
    · have := hmin ∅ (empty_subset _) hrat
      rw [card_empty] at this
      omega
    obtain ⟨y0, hy0⟩ : ∃ y0, y0 ∈ J := card_pos.mp (by omega)
    have hJe : J.card < e := by omega
    set LF := LE.filter (fun p => J ⊆ err G u p) with hLFdef
    set LN := LE.filter (fun p => ¬ J ⊆ err G u p) with hLNdef
    have hLEsplit : LF.card + LN.card = LE.card := card_filter_add_card_filter_not _
    have hLFmem : ∀ p ∈ LF, p ∈ LE ∧ J ⊆ err G u p := fun p hp => mem_filter.mp hp
    have hLNmem : ∀ p ∈ LN, p ∈ LE ∧ ¬ J ⊆ err G u p := fun p hp => mem_filter.mp hp
    have hfull : ∀ p ∈ LF, (∀ x ∈ err G u p, x ∉ J → mu (err G u p) (wt u p) x = β) ∧
        (∀ x ∈ J, mu (err G u p) (wt u p) x ≠ β) ∧ α ≠ 0 ∧
        (loc (err G u p)).eval 0 = -β / α := by
      intro p hp
      have hpE := (hLFmem p hp).1
      exact full_structure (hLEmem p hpE).2 (h0 p) (hc p (hLEmem p hpE).1)
        (hR p (hLEmem p hpE).1) hJ hγ (hLFmem p hp).2 hJe
    refine ⟨j, y0, -β / α, LF.card, LN.card, LS.card, hj1, hje, hJG hy0, by omega, hLS, ?_, ?_⟩
    · apply card_le_card_of_injOn (fun p => err G u p) _
        (hinj.mono (fun p hp => by rw [mem_coe] at hp ⊢; exact (hLFmem p hp).1))
      intro p hp
      rw [mem_coe] at hp
      rw [mem_coe, mem_filter, mem_powersetCard]
      have hpE := (hLFmem p hp).1
      exact ⟨⟨err_subset G u p, (hLEmem p hpE).2⟩, (hLFmem p hp).2 hy0, (hfull p hp).2.2.2⟩
    · have hdc := double_count hD hk hkn u c3 hIL LE (fun p hp =>
        ⟨hL p (hLEmem p hp).1, (hLEmem p hp).2⟩)
      rw [← sum_filter_add_sum_filter_not LE (fun p => J ⊆ err G u p)] at hdc
      have hF : LF.card * (2 * (j * (e - j) - j))
          ≤ ∑ p ∈ LF, (good (err G u p) (mu (err G u p) (wt u p))).card := by
        rw [← smul_eq_mul, ← sum_const]
        apply sum_le_sum
        intro p hp
        have hpE := (hLFmem p hp).1
        have := card_good_full (err G u p) J (mu (err G u p) (wt u p)) β (hLFmem p hp).2
          (hfull p hp).1 (hfull p hp).2.1
        rwa [(hLEmem p hpE).2, hJc] at this
      have hN : LN.card * (e * (e - 1 - min j (e - j)))
          ≤ ∑ p ∈ LN, (good (err G u p) (mu (err G u p) (wt u p))).card := by
        rw [← smul_eq_mul, ← sum_const]
        apply sum_le_sum
        intro p hp
        have hpE := (hLNmem p hp).1
        have hTc := (hLEmem p hpE).2
        have := card_good_nonfull (err G u p) (mu (err G u p) (wt u p)) (min j (e - j))
          (le_min hj1 (by omega)) (by rw [hTc]; omega) (fun v => by
            have h1 := nonfull_levelSet_le hTc (hR p (hLEmem p hpE).1) hJ hγ hJ0
              (hLNmem p hp).2 v
            have h2 := hlevE p hpE v
            rw [hJc] at h1
            exact le_min h1 (by omega))
        rwa [hTc] at this
      have hsum1 : ∑ p ∈ LE.filter (fun p => J ⊆ err G u p),
          (good (err G u p) (mu (err G u p) (wt u p))).card
          = ∑ p ∈ LF, (good (err G u p) (mu (err G u p) (wt u p))).card := rfl
      have hsum2 : ∑ p ∈ LE.filter (fun p => ¬ J ⊆ err G u p),
          (good (err G u p) (mu (err G u p) (wt u p))).card
          = ∑ p ∈ LN, (good (err G u p) (mu (err G u p) (wt u p))).card := rfl
      rw [hsum1, hsum2, ← he] at hdc
      omega

end Main

#print axioms r1_core
#print axioms double_count
#print axioms short_bound

end ArkLib.ProximityGap.Frontier.S16L29R1
