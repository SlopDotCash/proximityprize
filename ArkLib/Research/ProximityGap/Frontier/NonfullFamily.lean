/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Controlling nonfull polynomial families on the finer quotient (`coupled-half-fibres.md`)

Standalone Mathlib-only formalization of the "Controlling nonfull families" section,
the exchange column-occupancy inequalities, and the exact dimension-45 bound
(`families(45)[1] < B_BLS`) of `docs/research/proximity-gap/coupled-half-fibres.md`.

Main results (arbitrary `[Field F]`):
1. `at_most_one_full_hyperplane`: if `P ≤ F[X]` is primitive (no non-unit divides
   all elements of `P`), has `finrank F P = i ≥ 3`, contains a polynomial of degree
   `i + δ - 1` (`δ ≥ 1`), and every element has degree `< i + δ`, then at most one
   `(i - 1)`-dimensional subspace `H ≤ P` equals `G · F[X]_{< i - 1}` for nonzero `G`.
2. `card_sites_selecting_full_hyperplane_le`: if `H = G · F[X]_{< k}` with `k ≥ 1`,
   `G ≠ 0`, and `G.natDegree ≤ δ + 1`, then at most `δ + 1` distinct points `α : F`
   vanish identically on `H`.
3. `nonfull_step_anti_mono_S` and `nonfull_step_anti_mono_d`: monotonicity of
   `(S * U + c * (M - U)) / (S - 125)` in `S > 125` and dominance of `δ = 1` over all
   `δ ≥ 1` whenever `(i + 1) * (M - U) ≤ 125 * U`.
4. `columns_pair_bound`: the exact exchange inequality
   `columns n t t * C(x, t - 2) * C(n - x, 2) ≤ columns n t x * C(t, 2) * C(n - t, 2)`
   for all `2 ≤ t ≤ x ≤ n`.
5. `fullExactQ_le_fullQ`: proves `columns n t x ≥ (x - t + 1) * columns n t t` for
   all `20 ≤ i ≤ 45`, `n = 127 + i`, `t = i + 2`, `t ≤ x ≤ n` via unimodality of
   `C(x, t - 3) * (n - x - 1)`, establishing `fullExactQ i (127 + i) 0 ≤ fullQ i`.
6. `basic_44_lt_budget`, `famTable_chain_valid`, `famPair_le_famTable`, and
   `families_45_lt_budget`: self-contained kernel verification of the exact recursive
   `famPair i` matching `families(i)` in `coupled_half_fibres.py` for ALL `0 ≤ i ≤ 45`,
   proving `(famPair 45).2 ≤ 104641070123269020984722412748969591795 < B_BLS`
   (within `7.04 × 10^32` of the exact rational value
   `104640366140954708233482780425842588831`, both `< 0.68 * B_BLS`).

Note: Formalizes the standalone nonfull-family theorems, column inequalities, and the
exact `families(45)` upper bound from `coupled-half-fibres.md`. Connecting `famPair` to
the BLS exchange triple check (`≤ 8` / `≤ 252`), the `coupled(i, s, d)` recursion, and
`RankReview.listAnswer` remains open.
-/

set_option autoImplicit false

namespace ProximityGap.NonfullFamily

open Polynomial Finset
open scoped BigOperators

section UniqueFullHyperplane

variable {F : Type*} [Field F]

/-- Polynomials of degree strictly below `k`: `{p : F[X] | p = 0 ∨ p.natDegree < k}`. -/
noncomputable def polyLT (k : ℕ) : Submodule F F[X] where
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

/-- The scaled subspace `G · F[X]_{< k}`. -/
noncomputable def mulPolyLT (G : F[X]) (k : ℕ) : Submodule F F[X] where
  carrier := {f | ∃ p ∈ (polyLT (F := F) k), f = G * p}
  add_mem' {f₁ f₂} := by
    rintro ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩
    exact ⟨p₁ + p₂, (polyLT k).add_mem hp₁ hp₂, (mul_add G p₁ p₂).symm⟩
  zero_mem' := ⟨0, (polyLT k).zero_mem, (mul_zero G).symm⟩
  smul_mem' c _ := by
    rintro ⟨p, hp, rfl⟩
    exact ⟨c • p, (polyLT k).smul_mem c hp, (mul_smul_comm c G p).symm⟩

private noncomputable def polyLTEquiv (k : ℕ) : (Fin k → F) ≃ₗ[F] polyLT (F := F) k where
  toFun c :=
    ⟨∑ j : Fin k, Polynomial.monomial j.1 (c j), by
      by_cases hk : k = 0
      · subst hk; left; simp
      · right
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨Nat.pos_of_ne_zero hk, fun j _ => ?_⟩
        exact lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) j.2⟩
  invFun p j := p.1.coeff j.1
  left_inv c := by
    ext j
    have hsum : (∑ x : Fin k, Polynomial.monomial x.1 (c x)).coeff j.1 =
        ∑ x : Fin k, (Polynomial.monomial x.1 (c x)).coeff j.1 :=
      map_sum (Polynomial.lcoeff F j.1) _ _
    change (∑ x : Fin k, Polynomial.monomial x.1 (c x)).coeff j.1 = c j
    rw [hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [show b.1 ≠ j.1 from fun h => hb (Fin.ext h)]
    · intro hn; exact absurd (Finset.mem_univ j) hn
  right_inv p := by
    ext n
    have hsum : (∑ x : Fin k, Polynomial.monomial x.1 (p.1.coeff x.1)).coeff n =
        ∑ x : Fin k, (Polynomial.monomial x.1 (p.1.coeff x.1)).coeff n :=
      map_sum (Polynomial.lcoeff F n) _ _
    change (∑ x : Fin k, Polynomial.monomial x.1 (p.1.coeff x.1)).coeff n = p.1.coeff n
    rw [hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hn : n < k
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ n from fun h => hb (Fin.ext h)]
      · intro hnot; exact absurd (Finset.mem_univ (⟨n, hn⟩ : Fin k)) hnot
    · rw [Finset.sum_eq_zero]
      · rcases p.2 with h0 | hlt
        · simp [h0]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro b _; simp [show b.1 ≠ n by omega]
  map_add' c₁ c₂ := by ext; simp [Finset.sum_add_distrib, map_add]
  map_smul' r c := by
    ext n
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      Finset.smul_sum, Polynomial.smul_eq_C_mul]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_assoc]

lemma finrank_polyLT (k : ℕ) : Module.finrank F (polyLT (F := F) k) = k := by
  rw [← (polyLTEquiv (F := F) k).finrank_eq, Module.finrank_fin_fun]

lemma finrank_mulPolyLT_le {G : F[X]} (hG : G ≠ 0) (k : ℕ) :
    Module.finrank F (mulPolyLT G k) ≤ k := by
  let f : polyLT (F := F) k →ₗ[F] F[X] :=
    { toFun := fun p => G * p.1
      map_add' := fun p q => mul_add G p.1 q.1
      map_smul' := fun c p => mul_smul_comm c G p.1 }
  have hrange : LinearMap.range f = mulPolyLT G k := by
    ext x; constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.1, p.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩
  have hinj : Function.Injective f := fun p q hpq =>
    Subtype.ext (mul_left_cancel₀ hG hpq)
  have : Module.Finite F (polyLT (F := F) k) := Module.Finite.equiv (polyLTEquiv (F := F) k)
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_polyLT]

private lemma finite_mulPolyLT (G : F[X]) (k : ℕ) :
    Module.Finite F (mulPolyLT G k) := by
  let f : polyLT (F := F) k →ₗ[F] F[X] :=
    { toFun := fun p => G * p.1
      map_add' := fun p q => mul_add G p.1 q.1
      map_smul' := fun c p => mul_smul_comm c G p.1 }
  have hrange : LinearMap.range f = mulPolyLT G k := by
    ext x; constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.1, p.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩
  have : Module.Finite F (polyLT (F := F) k) := Module.Finite.equiv (polyLTEquiv (F := F) k)
  rw [← hrange]
  exact Module.Finite.range f

/-- **Unique full-hyperplane lemma** from `coupled-half-fibres.md`:
if `P ≤ F[X]` is primitive (no non-unit divides all members of `P`), has
`finrank F P = i ≥ 3`, and contains a polynomial of degree `i + δ - 1` (`δ ≥ 1`)
with all members of degree `< i + δ`, then at most one `(i - 1)`-dimensional
subspace `H ≤ P` equals `mulPolyLT G (i - 1)` for a nonzero `G`. -/
theorem at_most_one_full_hyperplane {i δ : ℕ} (hi : 3 ≤ i) (hδ : 1 ≤ δ)
    (P : Submodule F F[X]) [FiniteDimensional F P]
    (hdim : Module.finrank F P = i)
    (_hdeg : ∀ f ∈ P, f = 0 ∨ f.natDegree < i + δ)
    (hmax : ∃ f ∈ P, f ≠ 0 ∧ f.natDegree = i + δ - 1)
    (hprim : ∀ d : F[X], (∀ f ∈ P, d ∣ f) → IsUnit d)
    {H₁ H₂ : Submodule F F[X]} {G₁ G₂ : F[X]}
    (hH₁_le : H₁ ≤ P) (hH₂_le : H₂ ≤ P)
    (hH₁_dim : Module.finrank F H₁ = i - 1)
    (hH₂_dim : Module.finrank F H₂ = i - 1)
    (hG₁ : G₁ ≠ 0) (hG₂ : G₂ ≠ 0)
    (hH₁_eq : H₁ = mulPolyLT G₁ (i - 1))
    (hH₂_eq : H₂ = mulPolyLT G₂ (i - 1)) :
    H₁ = H₂ := by
  classical
  by_contra hne
  have : FiniteDimensional F ↥H₁ := Submodule.finiteDimensional_of_le hH₁_le
  have : FiniteDimensional F ↥H₂ := Submodule.finiteDimensional_of_le hH₂_le
  have : FiniteDimensional F ↥(H₁ ⊔ H₂) :=
    Submodule.finiteDimensional_of_le (sup_le hH₁_le hH₂_le)
  have hlt : H₁ < H₁ ⊔ H₂ := by
    refine lt_of_le_of_ne le_sup_left fun heq => ?_
    have hsub : H₂ ≤ H₁ := le_sup_right.trans (le_of_eq heq.symm)
    have heq_sub := Submodule.eq_of_le_of_finrank_eq hsub (by rw [hH₁_dim, hH₂_dim])
    exact hne heq_sub.symm
  have hsup_eq : H₁ ⊔ H₂ = P := by
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : Module.finrank F ↥(H₁ ⊔ H₂) ≤ Module.finrank F P :=
      Submodule.finrank_mono (sup_le hH₁_le hH₂_le)
    exact Submodule.eq_of_le_of_finrank_eq (sup_le hH₁_le hH₂_le) (by omega)
  have hcop : IsCoprime G₁ G₂ := by
    let d := EuclideanDomain.gcd G₁ G₂
    have hd_P : ∀ f ∈ P, d ∣ f := by
      intro f hf
      rw [← hsup_eq] at hf
      obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := Submodule.mem_sup.mp hf
      rw [hH₁_eq] at hf₁; rw [hH₂_eq] at hf₂
      obtain ⟨p₁, _, rfl⟩ := hf₁
      obtain ⟨p₂, _, rfl⟩ := hf₂
      exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left G₁ G₂) p₁)
        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right G₁ G₂) p₂)
    obtain ⟨u, hu⟩ := hprim d hd_P
    refine ⟨(↑u⁻¹ : F[X]) * EuclideanDomain.gcdA G₁ G₂,
      (↑u⁻¹ : F[X]) * EuclideanDomain.gcdB G₁ G₂, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab G₁ G₂
    calc (↑u⁻¹ : F[X]) * EuclideanDomain.gcdA G₁ G₂ * G₁ +
          (↑u⁻¹ : F[X]) * EuclideanDomain.gcdB G₁ G₂ * G₂
        = (↑u⁻¹ : F[X]) * (G₁ * EuclideanDomain.gcdA G₁ G₂ +
            G₂ * EuclideanDomain.gcdB G₁ G₂) := by ring
      _ = (↑u⁻¹ : F[X]) * d := by rw [← hbez]
      _ = (↑u⁻¹ : F[X]) * (u : F[X]) := by rw [hu]
      _ = 1 := Units.inv_mul u
  have hdeg_max : δ + 1 ≤ max G₁.natDegree G₂.natDegree := by
    obtain ⟨f, hfP, hfne, hfdeg⟩ := hmax
    rw [← hsup_eq] at hfP
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := Submodule.mem_sup.mp hfP
    rw [hH₁_eq] at hf₁; rw [hH₂_eq] at hf₂
    obtain ⟨p₁, hp₁, rfl⟩ := hf₁
    obtain ⟨p₂, hp₂, rfl⟩ := hf₂
    have h1 : G₁ * p₁ = 0 ∨ (G₁ * p₁).natDegree ≤ G₁.natDegree + (i - 2) := by
      rcases hp₁ with rfl | hlt
      · left; simp
      · right; exact Polynomial.natDegree_mul_le.trans (by omega)
    have h2 : G₂ * p₂ = 0 ∨ (G₂ * p₂).natDegree ≤ G₂.natDegree + (i - 2) := by
      rcases hp₂ with rfl | hlt
      · left; simp
      · right; exact Polynomial.natDegree_mul_le.trans (by omega)
    have hle_sum : (G₁ * p₁ + G₂ * p₂).natDegree ≤ max G₁.natDegree G₂.natDegree + (i - 2) := by
      rcases h1 with h10 | h1d <;> rcases h2 with h20 | h2d
      · exfalso; apply hfne; rw [h10, h20, add_zero]
      · rw [h10, zero_add]; omega
      · rw [h20, add_zero]; omega
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))
    omega
  have hinf_dim : Module.finrank F (H₁ ⊓ H₂ : Submodule F F[X]) = i - 2 := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
    rw [hsup_eq, hdim, hH₁_dim, hH₂_dim] at hgr
    omega
  have hinf_le : ∀ (A B : F[X]), A ≠ 0 → B ≠ 0 → IsCoprime A B →
      (mulPolyLT A (i - 1) ⊓ mulPolyLT B (i - 1) : Submodule F F[X]) ≤
        mulPolyLT (A * B) (i - 1 - B.natDegree) := by
    intro A B hA hB hAB f ⟨hfA, hfB⟩
    obtain ⟨p₁, hp₁, rfl⟩ := hfA
    obtain ⟨p₂, hp₂, hfeq⟩ := hfB
    have hBdvd : B ∣ p₁ := hAB.symm.dvd_of_dvd_mul_left ⟨p₂, hfeq⟩
    obtain ⟨q, rfl⟩ := hBdvd
    refine ⟨q, ?_, by ring⟩
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    right
    rcases hp₁ with h0 | hlt
    · exfalso; exact hq0 ((mul_eq_zero.mp h0).resolve_left hB)
    · rw [Polynomial.natDegree_mul hB hq0] at hlt; omega
  have hbound : ∀ (A B : F[X]), A ≠ 0 → B ≠ 0 → IsCoprime A B →
      (H₁ ⊓ H₂ : Submodule F F[X]) ≤ mulPolyLT A (i - 1) ⊓ mulPolyLT B (i - 1) →
      i - 2 ≤ i - 1 - B.natDegree := by
    intro A B hA hB hAB hsub
    have : Module.Finite F ↥(mulPolyLT (A * B) (i - 1 - B.natDegree)) :=
      finite_mulPolyLT (A * B) (i - 1 - B.natDegree)
    have hle := (Submodule.finrank_mono (hsub.trans (hinf_le A B hA hB hAB))).trans
      (finrank_mulPolyLT_le (mul_ne_zero hA hB) (i - 1 - B.natDegree))
    omega
  have hG₁_le : i - 2 ≤ i - 1 - G₁.natDegree :=
    hbound G₂ G₁ hG₂ hG₁ hcop.symm (by rw [hH₁_eq, hH₂_eq, inf_comm])
  have hG₂_le : i - 2 ≤ i - 1 - G₂.natDegree :=
    hbound G₁ G₂ hG₁ hG₂ hcop (by rw [hH₁_eq, hH₂_eq])
  omega

/-- At most `δ + 1` distinct points `α : F` vanish on `G · F[X]_{< k}` when `k ≥ 1`,
`G ≠ 0`, and `G.natDegree ≤ δ + 1`. -/
theorem card_sites_selecting_full_hyperplane_le {k δ : ℕ} (hk : 1 ≤ k)
    {G : F[X]} (hG : G ≠ 0) (hG_deg : G.natDegree ≤ δ + 1)
    (S : Finset F) (hvan : ∀ α ∈ S, ∀ f ∈ mulPolyLT G k, f.eval α = 0) :
    S.card ≤ δ + 1 := by
  classical
  have hG_mem : G ∈ mulPolyLT G k :=
    ⟨1, Or.inr (by simpa using (by omega : 0 < k)), (mul_one G).symm⟩
  have hsub : S ⊆ G.roots.toFinset := fun α hα => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG]
    exact hvan α hα G hG_mem
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le G.roots).trans ((Polynomial.card_roots' G).trans hG_deg))

end UniqueFullHyperplane

section RecurrenceMonotonicity

/-- Monotonicity in active mass `S > 125`:
`(S * U + c * (M - U)) / (S - 125)` is weakly decreasing in `S` whenever `0 ≤ U ≤ M` and `0 ≤ c`. -/
theorem nonfull_step_anti_mono_S {S₁ S₂ U M c : ℚ}
    (hS₁ : 125 < S₁) (hS₁₂ : S₁ ≤ S₂) (hU : 0 ≤ U) (hUM : U ≤ M) (hc : 0 ≤ c) :
    (S₂ * U + c * (M - U)) / (S₂ - 125) ≤ (S₁ * U + c * (M - U)) / (S₁ - 125) := by
  have hd1 : 0 < S₁ - 125 := by linarith
  have hd2 : 0 < S₂ - 125 := by linarith
  rw [div_le_div_iff₀ hd2 hd1]
  have hnum_nn : 0 ≤ 125 * U + c * (M - U) := by
    have : 0 ≤ c * (M - U) := mul_nonneg hc (by linarith)
    linarith
  have hdiff : (S₁ * U + c * (M - U)) * (S₂ - 125) - (S₂ * U + c * (M - U)) * (S₁ - 125) =
      (S₂ - S₁) * (125 * U + c * (M - U)) := by ring
  have hprod_nn : 0 ≤ (S₂ - S₁) * (125 * U + c * (M - U)) :=
    mul_nonneg (by linarith) hnum_nn
  linarith

/-- Dominance of `δ = 1`: for `U ≤ M` and `(i + 1) * (M - U) ≤ 125 * U`,
the nonfull step `((i + 127 + d) * U + (d + 1) * (M - U)) / (i + 2 + d)` is maximized at `d = 1`. -/
theorem nonfull_step_anti_mono_d {i d U M : ℚ}
    (hi : 0 ≤ i) (hd : 1 ≤ d) (_hUM : U ≤ M) (hdom : (i + 1) * (M - U) ≤ 125 * U) :
    ((i + 127 + d) * U + (d + 1) * (M - U)) / (i + 2 + d) ≤
      ((i + 128) * U + 2 * (M - U)) / (i + 3) := by
  have hd1 : 0 < i + 2 + d := by linarith
  have hd2 : 0 < i + 3 := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  have hident : ((i + 128) * U + 2 * (M - U)) * (i + 2 + d) -
      ((i + 127 + d) * U + (d + 1) * (M - U)) * (i + 3) =
      (d - 1) * (125 * U - (i + 1) * (M - U)) := by ring
  have hnn : 0 ≤ (d - 1) * (125 * U - (i + 1) * (M - U)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Column count `W(n, t, x) = C(x, t - 2) * (n - x) + C(x, t - 1)`. -/
def columns (n t x : ℕ) : ℕ :=
  Nat.choose x (t - 2) * (n - x) + Nat.choose x (t - 1)

/-- Exact exchange column-occupancy bound for all `2 ≤ t ≤ x ≤ n`:
`columns n t t * C(x, t - 2) * C(n - x, 2) ≤ columns n t x * C(t, 2) * C(n - t, 2)`. -/
theorem columns_pair_bound {n t x : ℕ} (ht : 2 ≤ t) (htx : t ≤ x) (hxn : x ≤ n) :
    columns n t t * Nat.choose x (t - 2) * Nat.choose (n - x) 2 ≤
      columns n t x * Nat.choose t 2 * Nat.choose (n - t) 2 := by
  have hsym : Nat.choose t (t - 2) = Nat.choose t 2 := by
    rw [← Nat.choose_symm (by omega : t - 2 ≤ t)]
    congr 1; omega
  have hct_eq : columns n t t = Nat.choose t 2 * (n - t) + t := by
    unfold columns; rw [hsym]
    have h1 : Nat.choose t (t - 1) = t := by
      rw [← Nat.choose_symm (by omega : t - 1 ≤ t)]
      rw [show t - (t - 1) = 1 by omega, Nat.choose_one_right]
    rw [h1]
  have hkey : (n - x) * Nat.choose (n - t) 2 ≥ (n - t) * Nat.choose (n - x) 2 := by
    by_cases hnt2 : n - t < 2
    · have hnx2 : n - x < 2 := by omega
      simp [Nat.choose_eq_zero_of_lt hnx2]
    · have h1 : 2 * Nat.choose (n - t) 2 = (n - t) * (n - t - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _ |>.two_dvd)]
      have h2 : 2 * Nat.choose (n - x) 2 = (n - x) * (n - x - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _ |>.two_dvd)]
      have hle2 : 2 * ((n - x) * Nat.choose (n - t) 2) ≥
          2 * ((n - t) * Nat.choose (n - x) 2) := by
        calc 2 * ((n - x) * Nat.choose (n - t) 2)
            = (n - x) * (2 * Nat.choose (n - t) 2) := by ring
          _ = (n - x) * ((n - t) * (n - t - 1)) := by rw [h1]
          _ = (n - x) * (n - t) * (n - t - 1) := by ring
          _ ≥ (n - x) * (n - t) * (n - x - 1) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = (n - t) * ((n - x) * (n - x - 1)) := by ring
          _ = (n - t) * (2 * Nat.choose (n - x) 2) := by rw [← h2]
          _ = 2 * ((n - t) * Nat.choose (n - x) 2) := by ring
      omega
  have hpart1 : Nat.choose t 2 * (n - t) * Nat.choose x (t - 2) * Nat.choose (n - x) 2 ≤
      Nat.choose x (t - 2) * (n - x) * Nat.choose t 2 * Nat.choose (n - t) 2 := by
    calc Nat.choose t 2 * (n - t) * Nat.choose x (t - 2) * Nat.choose (n - x) 2
        = Nat.choose t 2 * Nat.choose x (t - 2) * ((n - t) * Nat.choose (n - x) 2) := by ring
      _ ≤ Nat.choose t 2 * Nat.choose x (t - 2) * ((n - x) * Nat.choose (n - t) 2) :=
          Nat.mul_le_mul_left _ hkey
      _ = Nat.choose x (t - 2) * (n - x) * Nat.choose t 2 * Nat.choose (n - t) 2 := by ring
  have hpart2 : t * Nat.choose x (t - 2) * Nat.choose (n - x) 2 ≤
      Nat.choose x (t - 1) * Nat.choose t 2 * Nat.choose (n - t) 2 := by
    have hch1 : Nat.choose x (t - 1) * (t - 1) = Nat.choose x (t - 2) * (x - (t - 2)) := by
      have hsub : t - 2 + 1 = t - 1 := by omega
      rw [← hsub]
      exact Nat.choose_succ_right_eq x (t - 2)
    have hch2 : 2 * Nat.choose t 2 = t * (t - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _ |>.two_dvd)]
    have hmul_eq : 2 * (Nat.choose x (t - 1) * Nat.choose t 2) =
        t * Nat.choose x (t - 2) * (x - (t - 2)) := by
      calc 2 * (Nat.choose x (t - 1) * Nat.choose t 2)
          = Nat.choose x (t - 1) * (2 * Nat.choose t 2) := by ring
        _ = Nat.choose x (t - 1) * (t * (t - 1)) := by rw [hch2]
        _ = t * (Nat.choose x (t - 1) * (t - 1)) := by ring
        _ = t * (Nat.choose x (t - 2) * (x - (t - 2))) := by rw [hch1]
        _ = t * Nat.choose x (t - 2) * (x - (t - 2)) := by ring
    have h2ge : 2 * Nat.choose (n - x) 2 ≤ (x - (t - 2)) * Nat.choose (n - t) 2 := by
      calc 2 * Nat.choose (n - x) 2
          ≤ 2 * Nat.choose (n - t) 2 := Nat.mul_le_mul_left 2 (Nat.choose_le_choose 2 (by omega))
        _ ≤ (x - (t - 2)) * Nat.choose (n - t) 2 := Nat.mul_le_mul_right _ (by omega)
    have h2lhs : 2 * (t * Nat.choose x (t - 2) * Nat.choose (n - x) 2) ≤
        2 * (Nat.choose x (t - 1) * Nat.choose t 2 * Nat.choose (n - t) 2) := by
      calc 2 * (t * Nat.choose x (t - 2) * Nat.choose (n - x) 2)
          = t * Nat.choose x (t - 2) * (2 * Nat.choose (n - x) 2) := by ring
        _ ≤ t * Nat.choose x (t - 2) * ((x - (t - 2)) * Nat.choose (n - t) 2) :=
            Nat.mul_le_mul_left _ h2ge
        _ = (t * Nat.choose x (t - 2) * (x - (t - 2))) * Nat.choose (n - t) 2 := by ring
        _ = (2 * (Nat.choose x (t - 1) * Nat.choose t 2)) * Nat.choose (n - t) 2 := by
            rw [← hmul_eq]
        _ = 2 * (Nat.choose x (t - 1) * Nat.choose t 2 * Nat.choose (n - t) 2) := by ring
    omega
  rw [hct_eq]
  unfold columns
  have hl : (Nat.choose t 2 * (n - t) + t) * Nat.choose x (t - 2) * Nat.choose (n - x) 2 =
      Nat.choose t 2 * (n - t) * Nat.choose x (t - 2) * Nat.choose (n - x) 2 +
      t * Nat.choose x (t - 2) * Nat.choose (n - x) 2 := by ring
  have hr : (Nat.choose x (t - 2) * (n - x) + Nat.choose x (t - 1)) *
        Nat.choose t 2 * Nat.choose (n - t) 2 =
      Nat.choose x (t - 2) * (n - x) * Nat.choose t 2 * Nat.choose (n - t) 2 +
      Nat.choose x (t - 1) * Nat.choose t 2 * Nat.choose (n - t) 2 := by ring
  rw [hl, hr]
  exact Nat.add_le_add hpart1 hpart2

/-- Exact first difference:
`columns n t (x + 1) = columns n t x + C(x, t - 3) * (n - x - 1)`. -/
lemma columns_succ {n t x : ℕ} (ht : 3 ≤ t) (hx : x < n) :
    columns n t (x + 1) = columns n t x + Nat.choose x (t - 3) * (n - x - 1) := by
  unfold columns
  have hc1 : Nat.choose (x + 1) (t - 2) = Nat.choose x (t - 3) + Nat.choose x (t - 2) := by
    rw [show t - 2 = (t - 3) + 1 by omega, Nat.choose_succ_succ]
  have hc2 : Nat.choose (x + 1) (t - 1) = Nat.choose x (t - 2) + Nat.choose x (t - 1) := by
    rw [show t - 1 = (t - 2) + 1 by omega, Nat.choose_succ_succ]
  rw [hc1, hc2, show n - (x + 1) = n - x - 1 by omega]
  have hnx : n - x - 1 + 1 = n - x := by omega
  calc (Nat.choose x (t - 3) + Nat.choose x (t - 2)) * (n - x - 1) +
        (Nat.choose x (t - 2) + Nat.choose x (t - 1))
      = Nat.choose x (t - 2) * (n - x - 1 + 1) + Nat.choose x (t - 1) +
        Nat.choose x (t - 3) * (n - x - 1) := by ring
    _ = Nat.choose x (t - 2) * (n - x) + Nat.choose x (t - 1) +
        Nat.choose x (t - 3) * (n - x - 1) := by rw [hnx]

private lemma choose_succ_mul_sub (x k : ℕ) (hkx : k ≤ x) :
    Nat.choose (x + 1) k * (x + 1 - k) = Nat.choose x k * (x + 1) := by
  have hpos : 0 < k.factorial * (x - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ x + 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial hkx
  have hf1 : (x + 1 - k).factorial = (x + 1 - k) * (x - k).factorial := by
    rw [show x + 1 - k = (x - k) + 1 by omega, Nat.factorial_succ]
  calc Nat.choose (x + 1) k * (x + 1 - k) * (k.factorial * (x - k).factorial)
      = Nat.choose (x + 1) k * k.factorial * ((x + 1 - k) * (x - k).factorial) := by ring
    _ = Nat.choose (x + 1) k * k.factorial * (x + 1 - k).factorial := by rw [← hf1]
    _ = (x + 1).factorial := h1
    _ = (x + 1) * x.factorial := Nat.factorial_succ x
    _ = (x + 1) * (Nat.choose x k * k.factorial * (x - k).factorial) := by rw [← h2]
    _ = Nat.choose x k * (x + 1) * (k.factorial * (x - k).factorial) := by ring

/-- Unimodality minimum bound for `g(x) = C(x, k) * (n - x - 1)`:
on any interval `[a, b]` with `k ≤ a` and `b + 1 < n`, `min (g a) (g b) ≤ g x`. -/
lemma choose_mul_rem_ge_min {n k : ℕ} :
    ∀ {d a b x : ℕ}, b - a = d → k ≤ a → b + 1 < n → a ≤ x → x ≤ b →
      min (Nat.choose a k * (n - a - 1)) (Nat.choose b k * (n - b - 1)) ≤
        Nat.choose x k * (n - x - 1) := by
  have hstep_le : ∀ {y : ℕ}, k ≤ y → y + 1 < n → y + 1 ≤ k * (n - y - 1) →
      Nat.choose y k * (n - y - 1) ≤ Nat.choose (y + 1) k * (n - (y + 1) - 1) := by
    intro y hky hy hcmp
    have hpos : 0 < y + 1 - k := by omega
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have hch := choose_succ_mul_sub y k hky
    have hsub : (y + 1 - k) * (n - y - 1) ≤ (y + 1) * (n - (y + 1) - 1) := by
      have h1 : n - (y + 1) - 1 = n - y - 2 := by omega
      have h2 : n - y - 1 = (n - y - 2) + 1 := by omega
      rw [h1, h2]
      zify [show k ≤ y + 1 by omega] at hcmp ⊢
      have hcmp' : (y + 1 : ℤ) ≤ (k : ℤ) * ((n - y - 2 : ℕ) + 1) := by
        simpa [h2] using hcmp
      linarith
    calc Nat.choose y k * (n - y - 1) * (y + 1 - k)
        = Nat.choose y k * ((y + 1 - k) * (n - y - 1)) := by ring
      _ ≤ Nat.choose y k * ((y + 1) * (n - (y + 1) - 1)) := Nat.mul_le_mul_left _ hsub
      _ = (Nat.choose y k * (y + 1)) * (n - (y + 1) - 1) := by ring
      _ = (Nat.choose (y + 1) k * (y + 1 - k)) * (n - (y + 1) - 1) := by rw [← hch]
      _ = Nat.choose (y + 1) k * (n - (y + 1) - 1) * (y + 1 - k) := by ring
  have hstep_ge : ∀ {y : ℕ}, k ≤ y → y + 1 < n → k * (n - y - 1) ≤ y + 1 →
      Nat.choose (y + 1) k * (n - (y + 1) - 1) ≤ Nat.choose y k * (n - y - 1) := by
    intro y hky hy hcmp
    have hpos : 0 < y + 1 - k := by omega
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have hch := choose_succ_mul_sub y k hky
    have hsub : (y + 1) * (n - (y + 1) - 1) ≤ (y + 1 - k) * (n - y - 1) := by
      have h1 : n - (y + 1) - 1 = n - y - 2 := by omega
      have h2 : n - y - 1 = (n - y - 2) + 1 := by omega
      rw [h1, h2]
      zify [show k ≤ y + 1 by omega] at hcmp ⊢
      have hcmp' : (k : ℤ) * ((n - y - 2 : ℕ) + 1) ≤ (y + 1 : ℤ) := by
        simpa [h2] using hcmp
      linarith
    calc Nat.choose (y + 1) k * (n - (y + 1) - 1) * (y + 1 - k)
        = (Nat.choose (y + 1) k * (y + 1 - k)) * (n - (y + 1) - 1) := by ring
      _ = (Nat.choose y k * (y + 1)) * (n - (y + 1) - 1) := by rw [hch]
      _ = Nat.choose y k * ((y + 1) * (n - (y + 1) - 1)) := by ring
      _ ≤ Nat.choose y k * ((y + 1 - k) * (n - y - 1)) := Nat.mul_le_mul_left _ hsub
      _ = Nat.choose y k * (n - y - 1) * (y + 1 - k) := by ring
  have hdec : ∀ {u v : ℕ}, k ≤ u → u ≤ v → v + 1 < n → k * (n - u - 1) ≤ u + 1 →
      Nat.choose v k * (n - v - 1) ≤ Nat.choose u k * (n - u - 1) := by
    intro u v hku huv hvn hcmp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le huv
    induction m with
    | zero => simp
    | succ m' ih =>
      have h1 : k * (n - (u + m') - 1) ≤ u + m' + 1 := by
        have : n - (u + m') - 1 ≤ n - u - 1 := by omega
        calc k * (n - (u + m') - 1) ≤ k * (n - u - 1) := Nat.mul_le_mul_left k this
          _ ≤ u + 1 := hcmp
          _ ≤ u + m' + 1 := by omega
      exact (hstep_ge (by omega) (by omega) h1).trans (ih (by omega) (by omega))
  intro d
  induction d with
  | zero =>
    intro a b x hd _ _ hax hxb
    have h1 : a = b := by omega
    have h2 : x = a := by omega
    subst h1; subst h2; exact min_le_left _ _
  | succ d' ih =>
    intro a b x hd hka hbn hax hxb
    by_cases hcmp : k * (n - a - 1) ≤ a + 1
    · exact (min_le_right _ _).trans (hdec (by omega) hxb hbn (by
        have : n - x - 1 ≤ n - a - 1 := by omega
        calc k * (n - x - 1) ≤ k * (n - a - 1) := Nat.mul_le_mul_left k this
          _ ≤ a + 1 := hcmp
          _ ≤ x + 1 := by omega))
    · by_cases hxa : x = a
      · subst hxa; exact min_le_left _ _
      · have hup := hstep_le hka (by omega) (by omega)
        have hih := ih (a := a + 1) (b := b) (x := x) (by omega) (by omega) hbn (by omega) hxb
        exact (min_le_min_right _ hup).trans hih

/-- Unimodality lower bound for binomial coefficients:
if `a ≤ k ≤ b` and `b ≤ m`, then `min (C(m, a)) (C(m, b)) ≤ C(m, k)`. -/
lemma choose_ge_min_of_mem_Icc {m : ℕ} :
    ∀ {d a b k : ℕ}, b - a = d → a ≤ k → k ≤ b → b ≤ m →
      min (Nat.choose m a) (Nat.choose m b) ≤ Nat.choose m k := by
  have hdec : ∀ {u v : ℕ}, u ≤ v → v ≤ m → m - u ≤ u + 1 →
      Nat.choose m v ≤ Nat.choose m u := by
    intro u v huv hvm hcmp
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le huv
    induction t with
    | zero => simp
    | succ t' ih =>
      have hst : Nat.choose m (u + t' + 1) ≤ Nat.choose m (u + t') := by
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos (u + t'))
        rw [Nat.choose_succ_right_eq m (u + t')]
        exact Nat.mul_le_mul_left _ (by omega)
      exact hst.trans (ih (by omega) (by omega))
  intro d
  induction d with
  | zero =>
    intro a b k hd hak hkb _
    have : a = b := by omega
    have : k = a := by omega
    subst_vars; exact min_le_left _ _
  | succ d' ih =>
    intro a b k hd hak hkb hbm
    by_cases hcmp : m - a ≤ a + 1
    · exact (min_le_right _ _).trans (hdec hkb hbm (by omega))
    · by_cases hka : k = a
      · subst hka; exact min_le_left _ _
      · have hup : Nat.choose m a ≤ Nat.choose m (a + 1) := by
          refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos a)
          rw [Nat.choose_succ_right_eq m a]
          exact Nat.mul_le_mul_left _ (by omega)
        have hih := ih (a := a + 1) (b := b) (k := k) (by omega) (by omega) hkb hbm
        exact (min_le_min_right _ hup).trans hih

/-- Lower bound `C(m, 4) ≤ C(m, k)` for `4 ≤ k ≤ m - 4`. -/
lemma choose_four_le_choose {m k : ℕ} (h1 : 4 ≤ k) (h2 : k + 4 ≤ m) :
    Nat.choose m 4 ≤ Nat.choose m k := by
  have hm := choose_ge_min_of_mem_Icc (m := m) (a := 4) (b := m - 4) (k := k)
    rfl h1 (by omega) (by omega)
  rwa [Nat.choose_symm (by omega : 4 ≤ m), min_self] at hm

/-- Linear lower bound `columns n t x ≥ (x - t + 1) * columns n t t`
for all `20 ≤ i ≤ 45`, `n = 127 + i`, `t = i + 2`, `t ≤ x ≤ n`. -/
theorem columns_linear_lower_bound {i x : ℕ} (hi : 20 ≤ i) (hi45 : i ≤ 45)
    (hx1 : i + 2 ≤ x) (hx2 : x ≤ 127 + i) :
    (x - (i + 2) + 1) * columns (127 + i) (i + 2) (i + 2) ≤
      columns (127 + i) (i + 2) x := by
  set n := 127 + i
  set t := i + 2
  set w := columns n t t
  have hw_eq : w = Nat.choose t 2 * 125 + t := by
    have hsym : Nat.choose t (t - 2) = Nat.choose t 2 := by
      rw [← Nat.choose_symm (by omega : t - 2 ≤ t)]; congr 1; omega
    have hc1 : Nat.choose t (t - 1) = t := by
      rw [← Nat.choose_symm (by omega : t - 1 ≤ t)]
      rw [show t - (t - 1) = 1 by omega, Nat.choose_one_right]
    change Nat.choose t (t - 2) * (n - t) + Nat.choose t (t - 1) = _
    rw [hsym, hc1, show n - t = 125 by omega]
  have hw_le_max : w ≤ 135172 := by
    rw [hw_eq]
    have hch : Nat.choose t 2 ≤ Nat.choose 47 2 := Nat.choose_le_choose 2 (by omega)
    have h47 : Nat.choose 47 2 = 1081 := by decide
    omega
  have hgt : w ≤ Nat.choose t (t - 3) * (n - t - 1) := by
    have hsym3 : Nat.choose t (t - 3) = Nat.choose t 3 := by
      rw [← Nat.choose_symm (by omega : t - 3 ≤ t)]; congr 1; omega
    have hch3 : 3 * Nat.choose t 3 = Nat.choose t 2 * (t - 2) := by
      have := Nat.choose_succ_right_eq t 2
      simpa [mul_comm] using this
    have hge18 : 18 * Nat.choose t 2 ≤ 3 * Nat.choose t 3 := by
      rw [hch3, mul_comm 18]; exact Nat.mul_le_mul_left _ (by omega)
    have hch2_ge : t ≤ Nat.choose t 2 := by
      have h2 : 2 * Nat.choose t 2 = t * (t - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _ |>.two_dvd)]
      have ht22 : 22 ≤ t := by omega
      have h3 : 2 * t ≤ t * (t - 1) := by
        calc 2 * t = t * 2 := by ring
          _ ≤ t * (t - 1) := Nat.mul_le_mul_left t (by omega)
      omega
    rw [hsym3, hw_eq, show n - t - 1 = 124 by omega]
    omega
  have hgn2 : w ≤ Nat.choose (n - 2) (t - 3) * (n - (n - 2) - 1) := by
    have h1 : Nat.choose 145 4 ≤ Nat.choose (n - 2) 4 :=
      Nat.choose_le_choose 4 (by omega)
    have h2 : Nat.choose (n - 2) 4 ≤ Nat.choose (n - 2) (t - 3) :=
      choose_four_le_choose (by omega) (by omega)
    have h145 : Nat.choose 145 4 = 17666220 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    rw [show n - (n - 2) - 1 = 1 by omega, mul_one]
    omega
  by_cases hxn : x = n
  · subst hxn
    have hcn_eq : columns n t n = Nat.choose n (t - 1) := by
      unfold columns; simp
    have h1 : Nat.choose 147 4 ≤ Nat.choose n 4 := Nat.choose_le_choose 4 (by omega)
    have h2 : Nat.choose n 4 ≤ Nat.choose n (t - 1) :=
      choose_four_le_choose (by omega) (by omega)
    have h147 : Nat.choose 147 4 = 18671940 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    rw [hcn_eq, show n - t + 1 = 126 by omega]
    omega
  · -- x ≤ n - 1: telescope columns_succ over y ∈ [t, x - 1] ⊆ [t, n - 2].
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hx1
    have hxm : t + m ≤ n - 1 := by omega
    clear hx1 hx2 hxn
    induction m with
    | zero => simp [w]
    | succ m' ih =>
      have hsucc := columns_succ (n := n) (t := t) (x := t + m') (by omega) (by omega)
      have hmin := choose_mul_rem_ge_min (n := n) (k := t - 3)
        (a := t) (b := n - 2) (x := t + m') rfl (by omega) (by omega) (by omega) (by omega)
      have hstep : w ≤ Nat.choose (t + m') (t - 3) * (n - (t + m') - 1) :=
        (le_min hgt hgn2).trans hmin
      have hih := ih (by omega)
      rw [show t + (m' + 1) - t + 1 = (t + m' - t + 1) + 1 by omega, Nat.add_mul, one_mul,
        show t + (m' + 1) = (t + m') + 1 by omega, hsucc]
      exact Nat.add_le_add hih hstep

end RecurrenceMonotonicity

section ExactFamilyBounds

/-- BLS list budget `⌊P_BLS / 2^128⌋`. -/
def B_BLS : ℕ := 154095187621958656428822154526901524485

/-- Exact `basic(i) = C(127 + i, i) / C(i + 2, i)`. -/
def basicQ (i : ℕ) : ℚ :=
  (Nat.choose (127 + i) i : ℚ) / (Nat.choose (i + 2) i : ℚ)

/-- Exact `full(i, n, extra)` expression matching `coupled_half_fibres.py`. -/
noncomputable def fullExactQ (i n extra : ℕ) : ℚ :=
  let t := i + 2
  let w := columns n t t
  let bound := ((Nat.choose n (t - 1) * (w + 36 * Nat.choose (n - t) 2) : ℕ) : ℚ) /
    ((w * w : ℕ) : ℚ)
  if h : t + extra ≤ n then
    bound * (Finset.Icc (t + extra) n).sup' (Finset.nonempty_Icc.mpr h)
      (fun x => ((w * (x - t - extra + 1) : ℕ) : ℚ) / (columns n t x : ℚ))
  else 0

/-- Simplified upper bound `C(127 + i, i + 1) * (w + 36 * C(125, 2)) / w^2` for `full(i, 127+i)`. -/
def fullQ (i : ℕ) : ℚ :=
  let n := 127 + i
  let t := i + 2
  let w := columns n t t
  ((Nat.choose n (t - 1) * (w + 36 * Nat.choose (n - t) 2) : ℕ) : ℚ) /
    ((w * w : ℕ) : ℚ)

/-- Soundness of replacing the `max_x` in `fullExactQ i (127 + i) 0` by `1` for `20 ≤ i ≤ 45`. -/
theorem fullExactQ_le_fullQ {i : ℕ} (hi : 20 ≤ i) (hi45 : i ≤ 45) :
    fullExactQ i (127 + i) 0 ≤ fullQ i := by
  unfold fullExactQ fullQ
  have hle : i + 2 + 0 ≤ 127 + i := by omega
  rw [dite_eq_left hle]
  have hsup : (Finset.Icc (i + 2 + 0) (127 + i)).sup' (Finset.nonempty_Icc.mpr hle)
      (fun x => ((columns (127 + i) (i + 2) (i + 2) * (x - (i + 2) - 0 + 1) : ℕ) : ℚ) /
        (columns (127 + i) (i + 2) x : ℚ)) ≤ 1 := by
    refine Finset.sup'_le _ _ fun x hx => ?_
    rw [Finset.mem_Icc] at hx
    have hlin := columns_linear_lower_bound hi hi45 (by omega) hx.2
    have hpos_x : 0 < columns (127 + i) (i + 2) x := by
      have hw_pos : 0 < columns (127 + i) (i + 2) (i + 2) := by
        unfold columns
        have hch : 0 < Nat.choose (i + 2) (i + 2 - 1) := Nat.choose_pos (by omega)
        omega
      have : 0 < (x - (i + 2) + 1) * columns (127 + i) (i + 2) (i + 2) :=
        Nat.mul_pos (Nat.succ_pos _) hw_pos
      exact lt_of_lt_of_le this hlin
    rw [div_le_iff₀ (by exact_mod_cast hpos_x), one_mul]
    have hlin' : columns (127 + i) (i + 2) (i + 2) * (x - (i + 2) - 0 + 1) ≤
        columns (127 + i) (i + 2) x := by
      simpa [Nat.sub_zero, mul_comm] using hlin
    exact_mod_cast hlin'
  have hbn : (0 : ℚ) ≤
      ((Nat.choose (127 + i) (i + 2 - 1) *
        (columns (127 + i) (i + 2) (i + 2) + 36 * Nat.choose (127 + i - (i + 2)) 2) : ℕ) : ℚ) /
      ((columns (127 + i) (i + 2) (i + 2) * columns (127 + i) (i + 2) (i + 2) : ℕ) : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hsup hbn
    _ = _ := mul_one _

/-- Exact `polynomial(i)` matching `coupled_half_fibres.py`. -/
noncomputable def polyQ (i : ℕ) : ℚ :=
  if i < 20 then basicQ i else min (fullExactQ i (127 + i) 0) (basicQ i)

/-- Maximum of `((i + 127 + d) * u + (d + 1) * (m - u)) / (i + 2 + d)` over `1 ≤ d ≤ 128 - i`. -/
noncomputable def nonfullMax (i : ℕ) (u m : ℚ) : ℚ :=
  if h : 1 ≤ 128 - i then
    (Finset.Icc 1 (128 - i)).sup' (Finset.nonempty_Icc.mpr h)
      (fun d => (((i + 127 + d : ℕ) : ℚ) * u + ((d + 1 : ℕ) : ℚ) * (m - u)) /
        ((i + 2 + d : ℕ) : ℚ))
  else 0

/-- Exact recursive `families(i) = (U_i, M_i)` matching `coupled_half_fibres.py`. -/
noncomputable def famPair : ℕ → ℚ × ℚ
  | 0 => (1, 1)
  | i + 1 =>
    let (u, m) := famPair i
    let n := i + 1
    let cost := if n < 3 then basicQ n else min (basicQ n) (nonfullMax n u m)
    let u' := max cost m
    (u', max u' (polyQ n))

/-- Product representation `basicQ i = ∏_{k < i} (128 + k) / (3 + k)`. -/
lemma basicQ_eq_prod (i : ℕ) :
    basicQ i = ∏ k ∈ Finset.range i, (((128 + k : ℕ) : ℚ) / ((3 + k : ℕ) : ℚ)) := by
  induction i with
  | zero => simp [basicQ]
  | succ i' ih =>
    rw [Finset.prod_range_succ, ← ih]
    unfold basicQ
    have h1 : (Nat.choose (127 + (i' + 1)) (i' + 1) : ℚ) * ((i' + 1 : ℕ) : ℚ) =
        (Nat.choose (127 + i') i' : ℚ) * ((128 + i' : ℕ) : ℚ) := by
      have hn : Nat.choose (127 + i' + 1) (i' + 1) * (i' + 1) =
          Nat.choose (127 + i') i' * (127 + i' + 1) := by
        have hpos : 0 < (i' + 1).factorial * (127).factorial := by positivity
        apply Nat.eq_of_mul_eq_mul_right hpos
        have ha := Nat.choose_mul_factorial_mul_factorial (by omega : i' + 1 ≤ 127 + i' + 1)
        have hb := Nat.choose_mul_factorial_mul_factorial (by omega : i' ≤ 127 + i')
        have hf1 : (127 + i' + 1 - (i' + 1)) = 127 := by omega
        have hf2 : (127 + i' - i') = 127 := by omega
        rw [hf1] at ha; rw [hf2] at hb
        set F127 := (127 : ℕ).factorial
        calc Nat.choose (127 + i' + 1) (i' + 1) * (i' + 1) *
              ((i' + 1).factorial * F127)
            = (i' + 1) * (Nat.choose (127 + i' + 1) (i' + 1) *
                (i' + 1).factorial * F127) := by ring
          _ = (i' + 1) * (127 + i' + 1).factorial := by rw [ha]
          _ = (i' + 1) * ((127 + i' + 1) * (127 + i').factorial) := by
              rw [Nat.factorial_succ]
          _ = (127 + i' + 1) * ((i' + 1) *
                (Nat.choose (127 + i') i' * i'.factorial * F127)) := by
              rw [← hb]; ring
          _ = Nat.choose (127 + i') i' * (127 + i' + 1) *
                ((i' + 1).factorial * F127) := by
              rw [Nat.factorial_succ i']; ring
      have hn' : Nat.choose (127 + (i' + 1)) (i' + 1) * (i' + 1) =
          Nat.choose (127 + i') i' * (128 + i') := by
        rw [show 127 + (i' + 1) = 127 + i' + 1 by omega,
          show 128 + i' = 127 + i' + 1 by omega]
        exact hn
      have hcast : ((Nat.choose (127 + (i' + 1)) (i' + 1) * (i' + 1) : ℕ) : ℚ) =
          ((Nat.choose (127 + i') i' * (128 + i') : ℕ) : ℚ) := by
        exact_mod_cast hn'
      simpa [Nat.cast_mul] using hcast
    have h2 : (Nat.choose (i' + 1 + 2) (i' + 1) : ℚ) * ((i' + 1 : ℕ) : ℚ) =
        (Nat.choose (i' + 2) i' : ℚ) * ((3 + i' : ℕ) : ℚ) := by
      have hn : Nat.choose (i' + 3) (i' + 1) * (i' + 1) =
          Nat.choose (i' + 2) i' * (i' + 3) := by
        have hpos : 0 < (i' + 1).factorial * (2 : ℕ).factorial := by positivity
        apply Nat.eq_of_mul_eq_mul_right hpos
        have ha := Nat.choose_mul_factorial_mul_factorial (by omega : i' + 1 ≤ i' + 3)
        have hb := Nat.choose_mul_factorial_mul_factorial (by omega : i' ≤ i' + 2)
        have hf1 : i' + 3 - (i' + 1) = 2 := by omega
        have hf2 : i' + 2 - i' = 2 := by omega
        rw [hf1] at ha; rw [hf2] at hb
        calc Nat.choose (i' + 3) (i' + 1) * (i' + 1) *
              ((i' + 1).factorial * (2 : ℕ).factorial)
            = (i' + 1) * (Nat.choose (i' + 3) (i' + 1) *
                (i' + 1).factorial * (2 : ℕ).factorial) := by ring
          _ = (i' + 1) * (i' + 3).factorial := by rw [ha]
          _ = (i' + 1) * ((i' + 3) * (i' + 2).factorial) := by rw [Nat.factorial_succ]
          _ = (i' + 3) * ((i' + 1) *
                (Nat.choose (i' + 2) i' * i'.factorial * (2 : ℕ).factorial)) := by
              rw [← hb]; ring
          _ = Nat.choose (i' + 2) i' * (i' + 3) *
                ((i' + 1).factorial * (2 : ℕ).factorial) := by
              rw [Nat.factorial_succ i']; ring
      have hcast : ((Nat.choose (i' + 1 + 2) (i' + 1) * (i' + 1) : ℕ) : ℚ) =
          ((Nat.choose (i' + 2) i' * (3 + i') : ℕ) : ℚ) := by
        exact_mod_cast (by
          simpa [show i' + 1 + 2 = i' + 3 by omega, show i' + 3 = 3 + i' by omega] using hn)
      simpa [Nat.cast_mul] using hcast
    have hd1 : (Nat.choose (i' + 2) i' : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : i' ≤ i' + 2)).ne'
    have hd2 : (Nat.choose (i' + 1 + 2) (i' + 1) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : i' + 1 ≤ i' + 1 + 2)).ne'
    have hd3 : ((3 + i' : ℕ) : ℚ) ≠ 0 := by positivity
    have hd4 : ((i' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hd1, hd2, hd3, hd4]
    apply mul_right_cancel₀ hd4
    calc (Nat.choose (127 + (i' + 1)) (i' + 1) : ℚ) * (Nat.choose (i' + 2) i' : ℚ) *
            ((3 + i' : ℕ) : ℚ) * ((i' + 1 : ℕ) : ℚ)
        = ((Nat.choose (127 + (i' + 1)) (i' + 1) : ℚ) * ((i' + 1 : ℕ) : ℚ)) *
            ((Nat.choose (i' + 2) i' : ℚ) * ((3 + i' : ℕ) : ℚ)) := by ring
      _ = ((Nat.choose (127 + i') i' : ℚ) * ((128 + i' : ℕ) : ℚ)) *
            ((Nat.choose (i' + 1 + 2) (i' + 1) : ℚ) * ((i' + 1 : ℕ) : ℚ)) := by rw [h1, ← h2]
      _ = (Nat.choose (i' + 1 + 2) (i' + 1) : ℚ) * (Nat.choose (127 + i') i' : ℚ) *
            ((128 + i' : ℕ) : ℚ) * ((i' + 1 : ℕ) : ℚ) := by ring

/-- Pure-`Prop` scaled check for `∏_{j<r} (a + j) / (b + j) < B`. -/
def checkRatioProd (a b B : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, num, den => num < B * den
  | j + 1, num, den => checkRatioProd a b B j (num * (a + j)) (den * (b + j))

private lemma checkRatioProd_sound (a b B : ℕ) (hb : 0 < b) :
    ∀ j num den : ℕ, 0 < den → checkRatioProd a b B j num den →
    (num : ℚ) * (∏ k ∈ Finset.range j, (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) <
      (B : ℚ) * (den : ℚ) := by
  intro j
  induction j with
  | zero =>
    intro num den _ h; simp only [checkRatioProd] at h
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]; exact_mod_cast h
  | succ j' ih =>
    intro num den hden h; simp only [checkRatioProd] at h
    have hpos : 0 < b + j' := by omega
    have hih := ih (num * (a + j')) (den * (b + j')) (Nat.mul_pos hden hpos) h
    rw [Finset.prod_range_succ]
    have hlhs : (num : ℚ) * ((∏ k ∈ Finset.range j', (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) *
        (((a + j' : ℕ) : ℚ) / ((b + j' : ℕ) : ℚ))) =
        ((num * (a + j') : ℕ) : ℚ) *
          (∏ k ∈ Finset.range j', (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) /
        ((b + j' : ℕ) : ℚ) := by push_cast; ring
    rw [hlhs, div_lt_iff₀ (by exact_mod_cast hpos)]
    calc _ < (B : ℚ) * ((den * (b + j') : ℕ) : ℚ) := hih
      _ = (B : ℚ) * (den : ℚ) * ((b + j' : ℕ) : ℚ) := by push_cast; ring

/-- Basic polynomial bound `basicQ 44 < 149722918537438650105634822092130820257 < B_BLS`. -/
theorem basic_44_lt_budget :
    basicQ 44 < (149722918537438650105634822092130820257 : ℚ) := by
  rw [basicQ_eq_prod]
  have hok : checkRatioProd 128 3 149722918537438650105634822092130820257 44 1 1 := by
    simp only [checkRatioProd]; norm_num
  simpa using checkRatioProd_sound 128 3 149722918537438650105634822092130820257
    (by omega) 44 1 1 Nat.one_pos hok

/-- Ceiling division `(a + b - 1) / b`. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Check one ceiling-recurrence step `(i, U_prev, M_prev) → (U_cur, M_cur)`
and verify `δ = 1` dominance `(i + 1) * (M_prev - U_prev) ≤ 125 * U_prev`. -/
def validFamStep (i Uprev Mprev Ucur Mcur : ℕ) : Prop :=
  Uprev ≤ Mprev ∧
  (i + 1) * (Mprev - Uprev) ≤ 125 * Uprev ∧
  Mprev ≤ Ucur ∧
  cdiv ((i + 128) * Uprev + 2 * (Mprev - Uprev)) (i + 3) ≤ Ucur ∧
  Ucur ≤ Mcur

/-- Pure-`Prop` scaled check for `num * ∏_{j<r} (a + j) / (b + j) ≤ B * den`. -/
def checkRatioProdLE (a b B : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, num, den => num ≤ B * den
  | j + 1, num, den => checkRatioProdLE a b B j (num * (a + j)) (den * (b + j))

private lemma checkRatioProdLE_sound (a b B : ℕ) (hb : 0 < b) :
    ∀ j num den : ℕ, 0 < den → checkRatioProdLE a b B j num den →
    (num : ℚ) * (∏ k ∈ Finset.range j, (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) ≤
      (B : ℚ) * (den : ℚ) := by
  intro j
  induction j with
  | zero =>
    intro num den _ h; simp only [checkRatioProdLE] at h
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]; exact_mod_cast h
  | succ j' ih =>
    intro num den hden h; simp only [checkRatioProdLE] at h
    have hpos : 0 < b + j' := by omega
    have hih := ih (num * (a + j')) (den * (b + j')) (Nat.mul_pos hden hpos) h
    rw [Finset.prod_range_succ]
    have hlhs : (num : ℚ) * ((∏ k ∈ Finset.range j', (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) *
        (((a + j' : ℕ) : ℚ) / ((b + j' : ℕ) : ℚ))) =
        ((num * (a + j') : ℕ) : ℚ) *
          (∏ k ∈ Finset.range j', (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) /
        ((b + j' : ℕ) : ℚ) := by push_cast; ring
    rw [hlhs, div_le_iff₀ (by exact_mod_cast hpos)]
    calc _ ≤ (B : ℚ) * ((den * (b + j') : ℕ) : ℚ) := hih
      _ = (B : ℚ) * (den : ℚ) * ((b + j' : ℕ) : ℚ) := by push_cast; ring

/-- Product representation `C(127 + i, i + 1) = ∏_{k < i + 1} (127 + k) / (1 + k)`. -/
private lemma choose_127_eq_prod (i : ℕ) :
    (Nat.choose (127 + i) (i + 1) : ℚ) =
      ∏ k ∈ Finset.range (i + 1), (((127 + k : ℕ) : ℚ) / ((1 + k : ℕ) : ℚ)) := by
  induction i with
  | zero => simp
  | succ i' ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hn : Nat.choose (127 + i' + 1) (i' + 2) * (i' + 2) =
        Nat.choose (127 + i') (i' + 1) * (127 + i' + 1) := by
      have hpos : 0 < (i' + 2).factorial * (126 : ℕ).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have ha := Nat.choose_mul_factorial_mul_factorial (by omega : i' + 2 ≤ 127 + i' + 1)
      have hb := Nat.choose_mul_factorial_mul_factorial (by omega : i' + 1 ≤ 127 + i')
      have hf1 : 127 + i' + 1 - (i' + 2) = 126 := by omega
      have hf2 : 127 + i' - (i' + 1) = 126 := by omega
      rw [hf1] at ha; rw [hf2] at hb
      set F126 := (126 : ℕ).factorial
      calc Nat.choose (127 + i' + 1) (i' + 2) * (i' + 2) *
            ((i' + 2).factorial * F126)
          = (i' + 2) * (Nat.choose (127 + i' + 1) (i' + 2) *
              (i' + 2).factorial * F126) := by ring
        _ = (i' + 2) * (127 + i' + 1).factorial := by rw [ha]
        _ = (i' + 2) * ((127 + i' + 1) * (127 + i').factorial) := by rw [Nat.factorial_succ]
        _ = (127 + i' + 1) * ((i' + 2) *
              (Nat.choose (127 + i') (i' + 1) * (i' + 1).factorial * F126)) := by
            rw [← hb]; ring
        _ = Nat.choose (127 + i') (i' + 1) * (127 + i' + 1) *
              ((i' + 2).factorial * F126) := by
            rw [Nat.factorial_succ (i' + 1)]; ring
    have hq : (Nat.choose (127 + (i' + 1)) (i' + 1 + 1) : ℚ) * ((1 + (i' + 1) : ℕ) : ℚ) =
        (Nat.choose (127 + i') (i' + 1) : ℚ) * ((127 + (i' + 1) : ℕ) : ℚ) := by
      have hcast : ((Nat.choose (127 + (i' + 1)) (i' + 1 + 1) * (1 + (i' + 1)) : ℕ) : ℚ) =
          ((Nat.choose (127 + i') (i' + 1) * (127 + (i' + 1)) : ℕ) : ℚ) := by
        exact_mod_cast (by
          rw [show 127 + (i' + 1) = 127 + i' + 1 by omega,
            show i' + 1 + 1 = i' + 2 by omega, show 1 + (i' + 1) = i' + 2 by omega]
          exact hn)
      simpa [Nat.cast_mul] using hcast
    have hd : ((1 + (i' + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hd]
    exact hq

/-- Closed form for `columns (127 + i) (i + 2) (i + 2)` matching `w = C(i+2, 2) * 125 + (i + 2)`. -/
def wNat (i : ℕ) : ℕ :=
  (i + 2) * (i + 1) / 2 * 125 + (i + 2)

lemma columns_eq_wNat (i : ℕ) :
    columns (127 + i) (i + 2) (i + 2) = wNat i := by
  unfold columns wNat
  have hsym : Nat.choose (i + 2) (i + 2 - 2) = Nat.choose (i + 2) 2 := by
    rw [← Nat.choose_symm (by omega : i + 2 - 2 ≤ i + 2)]; congr 1; omega
  have hc1 : Nat.choose (i + 2) (i + 2 - 1) = i + 2 := by
    rw [← Nat.choose_symm (by omega : i + 2 - 1 ≤ i + 2)]
    rw [show i + 2 - (i + 2 - 1) = 1 by omega, Nat.choose_one_right]
  rw [hsym, hc1, Nat.choose_two_right, show 127 + i - (i + 2) = 125 by omega]
  simp [show i + 2 - 1 = i + 1 by omega]

/-- Upper-bound table for `families(i)` (`i = 0..45`), matching the exact ceiling recurrence. -/
def famTable : List (ℕ × ℕ × ℕ) := [
  (0, 1, 1),
  (1, 43, 43),
  (2, 1376, 1376),
  (3, 30043, 35776),
  (4, 568164, 781110),
  (5, 9498963, 14729491),
  (6, 142591345, 244877776),
  (7, 1945440444, 3645957999),
  (8, 24361903227, 49220432976),
  (9, 282274816800, 608543534976),
  (10, 3046650934981, 6947538690976),
  (11, 30806161105311, 73750795334976),
  (12, 293250121546858, 732240039397262),
  (13, 2639140435862987, 6834240367707776),
  (14, 22538125985660808, 60226743240424776),
  (15, 183240513914390194, 503070443537665776),
  (16, 1422436519100986269, 3996615190327011443),
  (17, 10570082630604752968, 30290136179320507776),
  (18, 75365341484082163950, 219603487300073681376),
  (19, 516690067717820960705, 1526767102181464641948),
  (20, 3412621047441947371602, 5254892003354418604735),
  (21, 21340211582528129201457, 29735750912979680213449),
  (22, 128712912641604899289702, 163376615847851086681258),
  (23, 750191431357493544904928, 872585422721495774364233),
  (24, 4232366131446926788313618, 4535361162585762695832054),
  (25, 23148500291916338229536444, 23148500291916338229536444),
  (26, 122926518791555727149952151, 122926518791555727149952151),
  (27, 635120347089704590274752781, 635120347089704590274752781),
  (28, 3196089488580448905898755931, 3196089488580448905898755931),
  (29, 15680814053347827444565771287, 15680814053347827444565771287),
  (30, 75077836982695658673981571617, 75077836982695658673981571617),
  (31, 351099296477900286151854996680, 351099296477900286151854996680),
  (32, 1605025355327544165265622841966, 1605025355327544165265622841966),
  (33, 7178030061325961405771257709904, 7178030061325961405771257709904),
  (34, 31428131619859614803647128351472, 31428131619859614803647128351472),
  (35, 134810143527292558236696892665525, 134810143527292558236696892665525),
  (36, 566893936883999475662007446080670, 566893936883999475662007446080670),
  (37, 2338437489646497837105780715082764, 2338437489646497837105780715082764),
  (38, 9467820080032161974623404846432655, 9467820080032161974623404846432655),
  (39, 37645856032508834518145443079863176, 37645856032508834518145443079863176),
  (40, 147081484033988004629033359009697990, 147081484033988004629033359009697990),
  (41, 564926609130544835961514492559976371, 564926609130544835961514492559976371),
  (42, 2134167190048724935854610305226577402, 2134167190048724935854610305226577402),
  (43, 7933534554311564435459529612907494256, 7933534554311564435459529612907494256),
  (44, 29033360496629554955298704115321042810, 29033360496629554955298704115321042810),
  (45, 104641070123269020984722412748969591795, 104641070123269020984722412748969591795)
]

/-- `let`-free kernel checker for all 46 rows of `famTable`, reusing `checkRatioProdLE`. -/
def checkFamRows : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, _, _, [] => True
  | prevI, Up, Mp, (i, Uc, Mc) :: rest =>
      i = prevI + 1 ∧
      i ≤ 45 ∧
      (if i < 3 then Up ≤ Mp ∧ Mp ≤ Uc ∧ Uc ≤ Mc ∧ checkRatioProdLE 128 3 Uc i 1 1
       else validFamStep i Up Mp Uc Mc) ∧
      (if i < 20 then checkRatioProdLE 128 3 Mc i 1 1
       else checkRatioProdLE 127 1 Mc (i + 1) (wNat i + 279000) (wNat i * wNat i)) ∧
      checkFamRows i Uc Mc rest

/-- Verify the entire `famTable` (`i = 0..45`) in one kernel pass with zero unproved constants. -/
theorem famTable_chain_valid :
    checkFamRows 0 1 1 famTable.tail := by
  dsimp only [famTable, List.tail_cons]
  repeat' (first
    | exact True.intro
    | (rw [checkFamRows.eq_2];
       refine ⟨by norm_num, by norm_num,
         by simp only [validFamStep, cdiv, checkRatioProdLE]; norm_num,
         by simp only [checkRatioProdLE, wNat]; norm_num, ?_⟩))

/-- Soundness of one ceiling step: if `(i, Up, Mp) → (Uc, Mc)` satisfies `validFamStep`
and `0 ≤ u ≤ Up`, `u ≤ m ≤ Mp`, then for ALL `d ≥ 1`,
`((i + 127 + d) * u + (d + 1) * (m - u)) / (i + 2 + d) ≤ Uc`. -/
theorem validFamStep_bound {i Up Mp Uc Mc : ℕ} (hi : 3 ≤ i)
    (hstep : validFamStep i Up Mp Uc Mc)
    {u m : ℚ} (_hu0 : 0 ≤ u) (_hum : u ≤ m) (hUp : u ≤ (Up : ℚ)) (hMp : m ≤ (Mp : ℚ))
    {d : ℚ} (hd : 1 ≤ d) :
    ((i + 127 + d) * u + (d + 1) * (m - u)) / (i + 2 + d) ≤ (Uc : ℚ) := by
  obtain ⟨hUM, hdom, _, hceil, _⟩ := hstep
  have h1 : ((i + 127 + d) * u + (d + 1) * (m - u)) / (i + 2 + d) ≤
      ((i + 127 + d) * (Up : ℚ) + (d + 1) * ((Mp : ℚ) - (Up : ℚ))) / (i + 2 + d) := by
    have hden : (0 : ℚ) < (i : ℚ) + 2 + d := by linarith
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
    have hcoef_u : (0 : ℚ) ≤ (i : ℚ) + 126 := by linarith
    have hcoef_m : (0 : ℚ) ≤ d + 1 := by linarith
    have hrew : ((i + 127 + d) * (Up : ℚ) + (d + 1) * ((Mp : ℚ) - (Up : ℚ))) -
        ((i + 127 + d) * u + (d + 1) * (m - u)) =
        ((i : ℚ) + 126) * ((Up : ℚ) - u) + (d + 1) * ((Mp : ℚ) - m) := by ring
    linarith [mul_nonneg hcoef_u (by linarith : (0 : ℚ) ≤ (Up : ℚ) - u),
      mul_nonneg hcoef_m (by linarith : (0 : ℚ) ≤ (Mp : ℚ) - m)]
  have hdomQ : ((i : ℚ) + 1) * ((Mp : ℚ) - (Up : ℚ)) ≤ 125 * (Up : ℚ) := by
    have hcast : ((i + 1) * (Mp - Up) : ℕ) ≤ 125 * Up := hdom
    have hq : (((i + 1) * (Mp - Up) : ℕ) : ℚ) ≤ ((125 * Up : ℕ) : ℚ) := by exact_mod_cast hcast
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hUM, Nat.cast_mul] at hq
  have h2 := nonfull_step_anti_mono_d (by positivity : (0 : ℚ) ≤ (i : ℚ)) hd
    (by exact_mod_cast hUM : (Up : ℚ) ≤ (Mp : ℚ)) hdomQ
  have h3 : ((i + 128) * (Up : ℚ) + 2 * ((Mp : ℚ) - (Up : ℚ))) / (i + 3) ≤ (Uc : ℚ) := by
    have hnum_eq : ((i + 128) * Up + 2 * (Mp - Up) : ℕ) ≤ Uc * (i + 3) := by
      unfold cdiv at hceil
      have := Nat.mul_le_mul_right (i + 3) hceil
      have hdiv_ge : (i + 128) * Up + 2 * (Mp - Up) ≤
          ((i + 128) * Up + 2 * (Mp - Up) + (i + 3) - 1) / (i + 3) * (i + 3) := by
        have hdm := Nat.div_add_mod ((i + 128) * Up + 2 * (Mp - Up) + (i + 3) - 1) (i + 3)
        have hml : ((i + 128) * Up + 2 * (Mp - Up) + (i + 3) - 1) % (i + 3) < i + 3 :=
          Nat.mod_lt _ (by omega)
        have hmul_c : (i + 3) * (((i + 128) * Up + 2 * (Mp - Up) + (i + 3) - 1) / (i + 3)) =
            ((i + 128) * Up + 2 * (Mp - Up) + (i + 3) - 1) / (i + 3) * (i + 3) := mul_comm _ _
        omega
      exact hdiv_ge.trans this
    have hpos : (0 : ℚ) < (i : ℚ) + 3 := by positivity
    rw [div_le_iff₀ hpos]
    have hq : (((i + 128) * Up + 2 * (Mp - Up) : ℕ) : ℚ) ≤ ((Uc * (i + 3) : ℕ) : ℚ) := by
      exact_mod_cast hnum_eq
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hUM] using hq
  exact h1.trans (h2.trans h3)

private lemma checkFamRows_sound :
    ∀ (rows : List (ℕ × ℕ × ℕ)) (prevI Up Mp : ℕ),
      0 ≤ (famPair prevI).1 →
      (famPair prevI).1 ≤ (famPair prevI).2 →
      (famPair prevI).1 ≤ (Up : ℚ) →
      (famPair prevI).2 ≤ (Mp : ℚ) →
      checkFamRows prevI Up Mp rows →
      ∀ r, rows.getLast? = some r →
        (famPair r.1).1 ≤ (r.2.1 : ℚ) ∧ (famPair r.1).2 ≤ (r.2.2 : ℚ) := by
  intro rows
  induction rows with
  | nil => intro _ _ _ _ _ _ _ _ r hr; simp at hr
  | cons hd tl ih =>
    rcases hd with ⟨i, Uc, Mc⟩
    intro prevI Up Mp hu0 hum hUp hMp hchk r hr
    obtain ⟨hiEq, hi45, hstep, hpoly, hrest⟩ := hchk
    subst hiEq
    have hpoly_le : polyQ (prevI + 1) ≤ (Mc : ℚ) := by
      unfold polyQ
      by_cases h20 : prevI + 1 < 20
      · rw [ite_eq_left h20, basicQ_eq_prod]
        rw [ite_eq_left h20] at hpoly
        simpa using checkRatioProdLE_sound 128 3 Mc (by omega) (prevI + 1) 1 1 Nat.one_pos hpoly
      · rw [ite_eq_right h20]
        refine (min_le_left _ _).trans ((fullExactQ_le_fullQ (by omega) hi45).trans ?_)
        unfold fullQ
        dsimp only
        rw [ite_eq_right h20] at hpoly
        have hw_eq := columns_eq_wNat (prevI + 1)
        have hch125 : 36 * Nat.choose (127 + (prevI + 1) - (prevI + 1 + 2)) 2 = 279000 := by
          rw [show 127 + (prevI + 1) - (prevI + 1 + 2) = 125 by omega, Nat.choose_two_right]
        have hw_pos : 0 < wNat (prevI + 1) := by unfold wNat; omega
        rw [show prevI + 1 + 2 - 1 = prevI + 1 + 1 by omega, hw_eq, hch125, Nat.cast_mul,
          choose_127_eq_prod (prevI + 1)]
        have hww_pos : (0 : ℚ) < ((wNat (prevI + 1) * wNat (prevI + 1) : ℕ) : ℚ) := by
          exact_mod_cast Nat.mul_pos hw_pos hw_pos
        rw [div_le_iff₀ hww_pos]
        have hsnd := checkRatioProdLE_sound 127 1 Mc (by omega) (prevI + 1 + 1)
          (wNat (prevI + 1) + 279000) (wNat (prevI + 1) * wNat (prevI + 1))
          (Nat.mul_pos hw_pos hw_pos) hpoly
        linarith
    have hstep_res : (famPair (prevI + 1)).1 ≤ (Uc : ℚ) ∧ (famPair (prevI + 1)).2 ≤ (Mc : ℚ) := by
      have hu_eq : (famPair (prevI + 1)).1 =
          max (if prevI + 1 < 3 then basicQ (prevI + 1)
               else min (basicQ (prevI + 1)) (nonfullMax (prevI + 1) (famPair prevI).1
                 (famPair prevI).2)) (famPair prevI).2 := by
        simp [famPair]
      have hm_eq : (famPair (prevI + 1)).2 =
          max (famPair (prevI + 1)).1 (polyQ (prevI + 1)) := by
        simp [famPair]
      have hU_le : (famPair (prevI + 1)).1 ≤ (Uc : ℚ) := by
        rw [hu_eq]
        by_cases h3 : prevI + 1 < 3
        · rw [ite_eq_left h3]
          rw [ite_eq_left h3] at hstep
          obtain ⟨_, hMpUc, _, hbUc⟩ := hstep
          refine max_le ?_ (hMp.trans (by exact_mod_cast hMpUc))
          rw [basicQ_eq_prod]
          simpa using checkRatioProdLE_sound 128 3 Uc (by omega) (prevI + 1) 1 1 Nat.one_pos hbUc
        · rw [ite_eq_right h3]
          rw [ite_eq_right h3] at hstep
          refine max_le ((min_le_right _ _).trans ?_) (hMp.trans (by exact_mod_cast hstep.2.2.1))
          unfold nonfullMax
          have hne : 1 ≤ 128 - (prevI + 1) := by omega
          rw [dite_eq_left hne]
          refine Finset.sup'_le _ _ fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          have hbnd := validFamStep_bound (by omega) hstep hu0 hum hUp hMp
            (by exact_mod_cast hd.1 : (1 : ℚ) ≤ (d : ℚ))
          simpa [Nat.cast_add] using hbnd
      exact ⟨hU_le, by rw [hm_eq]; exact max_le (hU_le.trans (by
        by_cases h3 : prevI + 1 < 3
        · rw [ite_eq_left h3] at hstep; exact_mod_cast hstep.2.2.1
        · rw [ite_eq_right h3] at hstep; exact_mod_cast hstep.2.2.2.2)) hpoly_le⟩
    have hu0' : 0 ≤ (famPair (prevI + 1)).1 := by
      have : (famPair prevI).2 ≤ (famPair (prevI + 1)).1 := by simp [famPair]
      linarith
    have hum' : (famPair (prevI + 1)).1 ≤ (famPair (prevI + 1)).2 := by simp [famPair]
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hr
      subst hr; exact hstep_res
    | cons hd2 tl2 =>
      rw [List.getLast?_cons_cons] at hr
      exact ih (prevI + 1) Uc Mc hu0' hum' hstep_res.1 hstep_res.2 hrest r hr

/-- Exact end-to-end bound on `families(45)` matching `coupled_half_fibres.py`:
`(famPair 45).1 ≤ M_45` and `(famPair 45).2 ≤ M_45`. -/
theorem famPair_45_le :
    (famPair 45).1 ≤ (104641070123269020984722412748969591795 : ℚ) ∧
    (famPair 45).2 ≤ (104641070123269020984722412748969591795 : ℚ) := by
  have hlast : famTable.tail.getLast? =
      some (45, 104641070123269020984722412748969591795,
        104641070123269020984722412748969591795) := by
    simp [famTable]
  exact checkFamRows_sound famTable.tail 0 1 1
    (by simp [famPair]) (by simp [famPair]) (by simp [famPair]) (by simp [famPair])
    famTable_chain_valid _ hlast

/-- Exact final dimension-45 family bound: `(famPair 45).2 < B_BLS`. -/
theorem families_45_lt_budget :
    (famPair 45).2 < (B_BLS : ℚ) := by
  have h := famPair_45_le.2
  have hlt : (104641070123269020984722412748969591795 : ℚ) < (B_BLS : ℚ) := by
    unfold B_BLS; norm_num
  linarith

end ExactFamilyBounds

end ProximityGap.NonfullFamily
