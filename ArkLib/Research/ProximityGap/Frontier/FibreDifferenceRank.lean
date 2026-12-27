/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Fibre difference-rank list bounds (`P_R(r)`)

Formalizes the universal quotient-rank list-size bound of
`docs/research/proximity-gap/fibre-difference-rank.md` over an arbitrary field `F`,
arbitrary injective domain `α : Fin n ↪ F`, arbitrary received word `w : Fin n → F`,
and arbitrary positive folding order `h` and rational rank cap `R`.

Using the denominator-free predicate `HasRatRankLE U h R` (every `R + 1` elements of
`U` satisfy a nontrivial linear relation with coefficients in `F[X ^ h]`), we prove:

1. `no_relation_of_mod_natDegree_inj`: nonzero polynomials with pairwise distinct
   `natDegree % h` cannot satisfy a nontrivial `F[X ^ h]`-linear relation.
2. `finrank_le_mul_of_hasRatRankLE`: any subspace `U ≤ F[X]` of degree `≤ E` with
   `HasRatRankLE U h R` satisfies `Module.finrank F U ≤ R * (E / h + 1)`.
3. `card_le_PR_of_hasRatRankLE`: any finite list `L` of distinct degree-`≤ D`
   polynomials, each agreeing with `w` on at least `A` sites (`D < A ≤ n`), whose
   difference span `diffSpan L` has `HasRatRankLE (diffSpan L) h R`, satisfies
   `(L.card : ℚ) ≤ PR n A D h R (Module.finrank F (diffSpan L))`, where
   `PR n A D h R r = ∏ j ∈ Finset.range r, ((n - D + h * (j / R) : ℚ) / (A - D + h * (j / R)))`.
4. `card_le_PR_of_le_dim`: the monotone form `(L.card : ℚ) ≤ PR n A D h R r` for any
   upper bound `Module.finrank F (diffSpan L) ≤ r`.
5. `PR_bls_delta035_s64_R3` / `PR_bls_delta040_s64_R3` / `PR_bls_delta046875_s64_R2`:
   exact arithmetic witnesses showing that at `n = 2^30`, `s = 64`, `q = 0`, the single-flat
   bound lies strictly below `B_BLS = ⌊P_BLS / 2^128⌋`.

Note: This file establishes the unconditional `P_R(r)` bound for any list in a rational
rank-`≤ R` flat; proving that an unrestricted list admits a small cover by such flats
(the Prong 1 global rank-collapse cover) remains open.
-/

set_option autoImplicit false

namespace ProximityGap.FibreDifferenceRank

open Polynomial Finset
open scoped BigOperators

section Definitions

variable {F : Type*} [Field F]

/-- Denominator-free formulation of "rational rank over `F(X ^ h)` is at most `R`":
every `(R + 1)`-tuple in `U` satisfies a nontrivial `F[X ^ h]`-linear relation. -/
def HasRatRankLE (U : Submodule F F[X]) (h R : ℕ) : Prop :=
  ∀ b : Fin (R + 1) → F[X], (∀ j, b j ∈ U) →
    ∃ q : Fin (R + 1) → F[X], (∃ j, q j ≠ 0) ∧
      ∑ j, (q j).comp (X ^ h) * b j = 0

lemma HasRatRankLE.mono_submodule {U V : Submodule F F[X]} {h R : ℕ}
    (hUV : U ≤ V) (hV : HasRatRankLE V h R) : HasRatRankLE U h R :=
  fun b hb => hV b (fun j => hUV (hb j))

/-- Dividing out a common nonzero polynomial factor `Z` preserves `HasRatRankLE`. -/
lemma hasRatRankLE_div_factor {U : Submodule F F[X]} {h R : ℕ} {Z : F[X]} (hZ : Z ≠ 0)
    (hU : HasRatRankLE U h R) :
    let U' : Submodule F F[X] :=
      { carrier := {p | Z * p ∈ U}
        add_mem' := fun {a b} ha hb => by
          change Z * (a + b) ∈ U; rw [mul_add]; exact U.add_mem ha hb
        zero_mem' := by simp only [Set.mem_ofPred_eq, mul_zero]; exact U.zero_mem
        smul_mem' := fun c p hp => by
          change Z * (c • p) ∈ U
          rw [mul_smul_comm]
          exact U.smul_mem c hp }
    HasRatRankLE U' h R := by
  intro U' b hb
  obtain ⟨q, hqne, hsum⟩ := hU (fun j => Z * b j) hb
  refine ⟨q, hqne, ?_⟩
  have hfac : Z * (∑ j, (q j).comp (X ^ h) * b j) = 0 := by
    rw [Finset.mul_sum]
    have heq : (∑ j, Z * ((q j).comp (X ^ h) * b j)) =
        ∑ j, (q j).comp (X ^ h) * (Z * b j) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [heq, hsum]
  exact (mul_eq_zero.mp hfac).resolve_left hZ

/-- The `F`-span of all pairwise differences `f - g` for `f, g ∈ L`. -/
noncomputable def diffSpan (L : Finset F[X]) : Submodule F F[X] :=
  Submodule.span F {p | ∃ f ∈ L, ∃ g ∈ L, p = f - g}

lemma sub_mem_diffSpan {L : Finset F[X]} {f g : F[X]} (hf : f ∈ L) (hg : g ∈ L) :
    f - g ∈ diffSpan L :=
  Submodule.subset_span ⟨f, hf, g, hg, rfl⟩

lemma diffSpan_mono {L₁ L₂ : Finset F[X]} (h : L₁ ⊆ L₂) : diffSpan L₁ ≤ diffSpan L₂ := by
  apply Submodule.span_mono
  rintro p ⟨f, hf, g, hg, rfl⟩
  exact ⟨f, h hf, g, h hg, rfl⟩

/-- The `F[X]`-span product bound `P_R(r)`. -/
def PR (n A D h R r : ℕ) : ℚ :=
  ∏ j ∈ range r, ((n - D + h * (j / R) : ℕ) : ℚ) / ((A - D + h * (j / R) : ℕ) : ℚ)

lemma PR_zero (n A D h R : ℕ) : PR n A D h R 0 = 1 := by
  simp [PR]

lemma PR_succ (n A D h R r : ℕ) :
    PR n A D h R (r + 1) =
      PR n A D h R r *
        (((n - D + h * (r / R) : ℕ) : ℚ) / ((A - D + h * (r / R) : ℕ) : ℚ)) := by
  simp only [PR, prod_range_succ]

lemma PR_factor_one_le {n A D h R j : ℕ} (hDA : D < A) (hAn : A ≤ n) :
    (1 : ℚ) ≤ ((n - D + h * (j / R) : ℕ) : ℚ) / ((A - D + h * (j / R) : ℕ) : ℚ) := by
  have hden : (0 : ℚ) < ((A - D + h * (j / R) : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < A - D + h * (j / R) by omega)
  rw [le_div_iff₀ hden, one_mul]
  exact_mod_cast (show A - D + h * (j / R) ≤ n - D + h * (j / R) by omega)

lemma PR_one_le {n A D h R r : ℕ} (hDA : D < A) (hAn : A ≤ n) :
    (1 : ℚ) ≤ PR n A D h R r := by
  induction r with
  | zero => simp [PR_zero]
  | succ r ih =>
    rw [PR_succ]
    exact one_le_mul_of_one_le_of_one_le ih (PR_factor_one_le hDA hAn)

lemma PR_mono {n A D h R r₁ r₂ : ℕ} (hDA : D < A) (hAn : A ≤ n) (hr : r₁ ≤ r₂) :
    PR n A D h R r₁ ≤ PR n A D h R r₂ := by
  induction hr with
  | refl => exact le_rfl
  | step _ ih =>
    rw [PR_succ]
    exact ih.trans (le_mul_of_one_le_right
      (le_trans zero_le_one (PR_one_le hDA hAn))
      (PR_factor_one_le hDA hAn))

end Definitions

section DegreeAndRank

variable {F : Type*} [Field F]

/-- Nonzero polynomials with pairwise distinct `natDegree % h` cannot satisfy a nontrivial
`F[X ^ h]`-linear relation. -/
theorem no_relation_of_mod_natDegree_inj {h m : ℕ} (hh : 0 < h)
    (b : Fin m → F[X]) (hb_ne : ∀ j, b j ≠ 0)
    (hinj : Function.Injective (fun j => (b j).natDegree % h))
    (q : Fin m → F[X]) (hqne : ∃ j, q j ≠ 0) :
    ∑ j, (q j).comp (X ^ h) * b j ≠ 0 := by
  classical
  let S : Finset (Fin m) := univ.filter (fun j => q j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hqne
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  let term (j : Fin m) : F[X] := (q j).comp (X ^ h) * b j
  have hcomp_ne_of : ∀ {j : Fin m}, q j ≠ 0 → (q j).comp (X ^ h) ≠ 0 := by
    intro j hqj h0
    rcases Polynomial.comp_eq_zero_iff.mp h0 with h1 | ⟨_, h2⟩
    · exact hqj h1
    · have hnd := congrArg Polynomial.natDegree h2
      rw [natDegree_X_pow, natDegree_C] at hnd
      omega
  have hterm_deg {j : Fin m} (hj : j ∈ S) :
      (term j).natDegree = (q j).natDegree * h + (b j).natDegree := by
    have hcomp_ne := hcomp_ne_of (mem_filter.mp hj).2
    rw [natDegree_mul hcomp_ne (hb_ne j), natDegree_comp, natDegree_X_pow]
  have hterm_ne {j : Fin m} (hj : j ∈ S) : term j ≠ 0 :=
    mul_ne_zero (hcomp_ne_of (mem_filter.mp hj).2) (hb_ne j)
  have hdeg_inj : Set.InjOn (fun j => (term j).natDegree) (S : Set (Fin m)) := by
    intro i hi j hj heq
    have hi' := hterm_deg hi
    have hj' := hterm_deg hj
    have hmod : (b i).natDegree % h = (b j).natDegree % h := by
      have := congrArg (· % h) (hi'.symm.trans (heq.trans hj'))
      simpa [Nat.add_mod, Nat.mul_mod_left] using this
    exact hinj hmod
  obtain ⟨j₀, hj₀, hmax⟩ := S.exists_max_image (fun j => (term j).natDegree) hS
  have hsum_eq : (∑ j, term j) = ∑ j ∈ S, term j := by
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro j _ hjS
    have hq0 : q j = 0 := by
      by_contra hne
      exact hjS (mem_filter.mpr ⟨mem_univ j, hne⟩)
    simp [term, hq0]
  intro hzero
  have hcoeff := congrArg (fun p : F[X] => p.coeff (term j₀).natDegree) (hsum_eq.symm.trans hzero)
  rw [Polynomial.finsetSum_coeff, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j₀] at hcoeff
  · exact leadingCoeff_ne_zero.mpr (hterm_ne hj₀) hcoeff
  · intro j hj hne
    have hlt : (term j).natDegree < (term j₀).natDegree :=
      lt_of_le_of_ne (hmax j hj) (fun he => hne (hdeg_inj hj hj₀ he))
    exact coeff_eq_zero_of_natDegree_lt hlt
  · intro hnot; exact False.elim (hnot hj₀)

/-- Every finite-dimensional subspace `U ≤ F[X]` of polynomials of degree `≤ E` has at most
`Module.finrank F U` distinct values of `natDegree`... more precisely, it contains at least
`Module.finrank F U` nonzero elements with pairwise distinct `natDegree`. -/
lemma exists_distinct_natDegree_mem {U : Submodule F F[X]} {E : ℕ}
    (hdeg : ∀ p ∈ U, p.natDegree ≤ E) :
    ∃ D : Finset ℕ, D.card = Module.finrank F U ∧
      ∀ d ∈ D, ∃ p ∈ U, p ≠ 0 ∧ p.natDegree = d := by
  classical
  have hfin : Module.Finite F U := by
    let φ : U →ₗ[F] (Fin (E + 1) → F) :=
      { toFun := fun p i => p.val.coeff i.val
        map_add' := fun p q => by ext i; simp
        map_smul' := fun c p => by ext i; simp }
    have hφ : Function.Injective φ := by
      intro p q h
      apply Subtype.ext
      ext n
      by_cases hn : n ≤ E
      · exact congrFun h ⟨n, Nat.lt_succ_of_le hn⟩
      · have hp : p.val.coeff n = 0 :=
          coeff_eq_zero_of_natDegree_lt ((hdeg p.val p.property).trans_lt (by omega))
        have hq : q.val.coeff n = 0 :=
          coeff_eq_zero_of_natDegree_lt ((hdeg q.val q.property).trans_lt (by omega))
        rw [hp, hq]
    exact Module.Finite.of_injective φ hφ
  let D : Finset ℕ := (range (E + 1)).filter (fun d => ∃ p ∈ U, p ≠ 0 ∧ p.natDegree = d)
  refine ⟨D, ?_, fun d hd => (mem_filter.mp hd).2⟩
  -- Prove finrank U ≤ D.card and D.card ≤ finrank U.
  have hle1 : D.card ≤ Module.finrank F U := by
    choose f hfU hfne hfdeg using (show ∀ d : D, ∃ p ∈ U, p ≠ 0 ∧ p.natDegree = d.val from
      fun d => (mem_filter.mp d.property).2)
    let v : D → U := fun d => ⟨f d, hfU d⟩
    have hlin : LinearIndependent F v := by
      rw [Fintype.linearIndependent_iff]
      intro g hsum
      by_contra hnot
      push Not at hnot
      let T : Finset D := univ.filter (fun d => g d ≠ 0)
      have hT : T.Nonempty := by
        obtain ⟨d, hd⟩ := hnot
        exact ⟨d, mem_filter.mpr ⟨mem_univ d, hd⟩⟩
      obtain ⟨d₀, hd₀, hmax⟩ := T.exists_max_image (fun d : D => d.val) hT
      have hp0 : (∑ d : D, g d • f d) = 0 := by
        have := congrArg Subtype.val hsum
        simpa [v] using this
      have hc0 := congrArg (fun p : F[X] => p.coeff d₀.val) hp0
      rw [Polynomial.finsetSum_coeff, coeff_zero] at hc0
      rw [Finset.sum_eq_single d₀] at hc0
      · rw [smul_eq_C_mul, coeff_C_mul, ← hfdeg d₀] at hc0
        have hg0 : g d₀ ≠ 0 := (mem_filter.mp hd₀).2
        exact (mul_ne_zero hg0 (leadingCoeff_ne_zero.mpr (hfne d₀))) hc0
      · intro d _ hne
        by_cases hdT : d ∈ T
        · have hlt : (f d).natDegree < d₀.val := by
            rw [hfdeg d]
            exact lt_of_le_of_ne (hmax d hdT) (fun he => hne (Subtype.ext he))
          rw [smul_eq_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
        · have hg0 : g d = 0 := by
            by_contra hne0
            exact hdT (mem_filter.mpr ⟨mem_univ d, hne0⟩)
          simp [hg0]
      · intro hnot; exact False.elim (hnot (mem_univ d₀))
    simpa [Fintype.card_coe] using hlin.fintype_card_le_finrank
  have hle2 : Module.finrank F U ≤ D.card := by
    let φ : U →ₗ[F] (D → F) :=
      { toFun := fun p d => p.val.coeff d.val
        map_add' := fun p q => by ext d; simp
        map_smul' := fun c p => by ext d; simp }
    have hφ : Function.Injective φ := by
      intro p q h
      apply Subtype.ext
      by_contra hne
      have hsub_ne : p.val - q.val ≠ 0 := sub_ne_zero.mpr hne
      have hsub_mem : p.val - q.val ∈ U := U.sub_mem p.property q.property
      have hsub_deg : (p.val - q.val).natDegree ≤ E := hdeg _ hsub_mem
      have hdmem : (p.val - q.val).natDegree ∈ D :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hsub_deg),
          ⟨p.val - q.val, hsub_mem, hsub_ne, rfl⟩⟩
      have hce := congrFun h ⟨(p.val - q.val).natDegree, hdmem⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hce
      have : (p.val - q.val).coeff (p.val - q.val).natDegree = 0 := by
        rw [coeff_sub, hce, sub_self]
      exact leadingCoeff_ne_zero.mpr hsub_ne this
    have := LinearMap.finrank_le_finrank_of_injective hφ
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using this
  omega

/-- Key dimension-shortening bound: if `U ≤ F[X]` consists of polynomials of degree `≤ E`
and has `HasRatRankLE U h R` (`h > 0`), then `finrank F U ≤ R * (E / h + 1)`. -/
theorem finrank_le_mul_of_hasRatRankLE {U : Submodule F F[X]} {h R E : ℕ}
    (hh : 0 < h) (hdeg : ∀ p ∈ U, p.natDegree ≤ E) (hU : HasRatRankLE U h R) :
    Module.finrank F U ≤ R * (E / h + 1) := by
  classical
  obtain ⟨D, hDcard, hDmem⟩ := exists_distinct_natDegree_mem hdeg
  let reds : Finset ℕ := D.image (· % h)
  have hred_le : reds.card ≤ R := by
    by_contra hgt
    push Not at hgt
    have hge : R + 1 ≤ reds.card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
    let e : Fin (R + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    have hex : ∀ j : Fin (R + 1), ∃ p ∈ U, p ≠ 0 ∧ p.natDegree % h = (e j).val := by
      intro j
      have hmem : (e j).val ∈ reds := hTsub (e j).property
      obtain ⟨d, hdD, hmod⟩ := mem_image.mp hmem
      obtain ⟨p, hpU, hpne, hpdeg⟩ := hDmem d hdD
      exact ⟨p, hpU, hpne, hpdeg.symm ▸ hmod⟩
    choose b hbU hbne hbmod using hex
    have hinj : Function.Injective (fun j => (b j).natDegree % h) := by
      intro i j hij
      apply e.injective
      apply Subtype.ext
      dsimp only at hij
      rw [← hbmod i, ← hbmod j]
      exact hij
    obtain ⟨q, hqne, hsum⟩ := hU b hbU
    exact no_relation_of_mod_natDegree_inj hh b hbne hinj q hqne hsum
  have hfib_le : ∀ r ∈ reds, (D.filter (fun d => d % h = r)).card ≤ E / h + 1 := by
    intro r _
    let φ : ℕ → ℕ := fun d => d / h
    have hinj : Set.InjOn φ (D.filter (fun d => d % h = r) : Set ℕ) := by
      intro d₁ h₁ d₂ h₂ heq
      have m₁ : d₁ % h = r := (mem_filter.mp h₁).2
      have m₂ : d₂ % h = r := (mem_filter.mp h₂).2
      have h1 := Nat.div_add_mod d₁ h
      have h2 := Nat.div_add_mod d₂ h
      dsimp [φ] at heq
      rw [← h1, ← h2, heq, m₁, m₂]
    have hsub : (D.filter (fun d => d % h = r)).image φ ⊆ range (E / h + 1) := by
      intro q hq
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
      have hdD : d ∈ D := (mem_filter.mp hd).1
      obtain ⟨p, hpU, _, hpdeg⟩ := hDmem d hdD
      have hdE : d ≤ E := hpdeg ▸ hdeg p hpU
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdE))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
    exact hc
  have hsum_card : D.card = ∑ r ∈ reds, (D.filter (fun d => d % h = r)).card := by
    rw [Finset.card_eq_sum_card_image (· % h) D]
  calc
    Module.finrank F U = D.card := hDcard.symm
    _ = ∑ r ∈ reds, (D.filter (fun d => d % h = r)).card := hsum_card
    _ ≤ ∑ _r ∈ reds, (E / h + 1) := Finset.sum_le_sum hfib_le
    _ = reds.card * (E / h + 1) := by simp
    _ ≤ R * (E / h + 1) := Nat.mul_le_mul_right _ hred_le

end DegreeAndRank

section ListBound

variable {F : Type*} [Field F] [DecidableEq F]

/-- Monic nodal locator polynomial `∏ x ∈ S, (X - C x)`. -/
private noncomputable def nodal (S : Finset F) : F[X] :=
  ∏ x ∈ S, (X - C x)

omit [DecidableEq F] in
private lemma nodal_monic (S : Finset F) : (nodal S).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)

omit [DecidableEq F] in
private lemma nodal_natDegree (S : Finset F) : (nodal S).natDegree = S.card := by
  unfold nodal
  rw [natDegree_prod _ _ (fun x _ => (monic_X_sub_C x).ne_zero)]
  simp

private lemma nodal_dvd_of_eval_eq_zero {S : Finset F} {p : F[X]}
    (h : ∀ x ∈ S, p.eval x = 0) : nodal S ∣ p := by
  induction S using Finset.induction_on with
  | empty => simp [nodal]
  | insert a s ha ih =>
    have hdiv_s : nodal s ∣ p := ih (fun x hx => h x (mem_insert_of_mem hx))
    obtain ⟨q, rfl⟩ := hdiv_s
    have hpa : (nodal s).eval a * q.eval a = 0 := by
      simpa [eval_mul] using h a (mem_insert_self a s)
    have hnodal_ne : (nodal s).eval a ≠ 0 := by
      simp only [nodal, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_ne_zero_iff.mpr (fun x hx => sub_ne_zero.mpr (fun he => ha (he ▸ hx)))
    have hqa : q.eval a = 0 := (mul_eq_zero.mp hpa).resolve_left hnodal_ne
    obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hqa
    refine ⟨r, ?_⟩
    simp only [nodal, prod_insert ha]
    ring

/-- **Main theorem (`fibre-difference-rank.md`):** any finite list `L` of distinct degree-`≤ D`
polynomials, each agreeing with `w : Fin n → F` on at least `A` sites (`D < A ≤ n`), whose
difference span has rational rank at most `R` over `F(X ^ h)` (`h > 0, R > 0`) and affine
dimension `Module.finrank F (diffSpan L) ≤ i`, has cardinality at most `PR n A D h R i`. -/
theorem card_le_PR_of_le_dim {n A D h R : ℕ} (hh : 0 < h) (_hR : 0 < R)
    (hDA : D < A) (hAn : A ≤ n)
    (α : Fin n ↪ F) (w : Fin n → F) :
    ∀ (i : ℕ) (L : Finset F[X]),
      (∀ f ∈ L, f.natDegree ≤ D) →
      (∀ f ∈ L, A ≤ (univ.filter fun j : Fin n => f.eval (α j) = w j).card) →
      HasRatRankLE (diffSpan L) h R →
      Module.finrank F (diffSpan L) ≤ i →
      (L.card : ℚ) ≤ PR n A D h R i := by
  intro i
  induction i with
  | zero =>
    intro L hdeg _ _ hdim
    rw [PR_zero]
    by_cases hcard : L.card ≤ 1
    · exact_mod_cast hcard
    · push Not at hcard
      obtain ⟨f, hf, g, hg, hne⟩ := Finset.one_lt_card.mp hcard
      have hmem : f - g ∈ diffSpan L := sub_mem_diffSpan hf hg
      have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
      have hbot : diffSpan L = ⊥ := by
        have hfin : Module.Finite F (diffSpan L) := by
          let E : ℕ := D
          let φ : diffSpan L →ₗ[F] (Fin (E + 1) → F) :=
            { toFun := fun p k => p.val.coeff k.val
              map_add' := fun p q => by ext k; simp
              map_smul' := fun c p => by ext k; simp }
          have hdegU : ∀ p ∈ diffSpan L, p.natDegree ≤ D := by
            intro p hp
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
            · rintro _ ⟨a, ha, b, hb, rfl⟩
              exact (natDegree_sub_le a b).trans (max_le (hdeg a ha) (hdeg b hb))
            · simp
            · intro x y _ _ hx hy; exact (natDegree_add_le x y).trans (max_le hx hy)
            · intro c x _ hx; exact (natDegree_smul_le c x).trans hx
          have hφ : Function.Injective φ := by
            intro p q h
            apply Subtype.ext; ext m
            by_cases hm : m ≤ D
            · exact congrFun h ⟨m, Nat.lt_succ_of_le hm⟩
            · have hp0 : p.val.coeff m = 0 :=
                coeff_eq_zero_of_natDegree_lt
                  (lt_of_le_of_lt (hdegU p.val p.property) (Nat.lt_of_not_ge hm))
              have hq0 : q.val.coeff m = 0 :=
                coeff_eq_zero_of_natDegree_lt
                  (lt_of_le_of_lt (hdegU q.val q.property) (Nat.lt_of_not_ge hm))
              rw [hp0, hq0]
          exact Module.Finite.of_injective φ hφ
        exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
      rw [hbot] at hmem
      exact False.elim (hsub_ne (Submodule.mem_bot F |>.mp hmem))
  | succ i ih =>
    intro L hdeg hagr hrat hdim
    by_cases hcard : L.card ≤ 1
    · exact le_trans (by exact_mod_cast hcard) (PR_one_le hDA hAn)
    · push Not at hcard
      have hdegU : ∀ p ∈ diffSpan L, p.natDegree ≤ D := by
        intro p hp
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          exact (natDegree_sub_le a b).trans (max_le (hdeg a ha) (hdeg b hb))
        · simp
        · intro x y _ _ hx hy; exact (natDegree_add_le x y).trans (max_le hx hy)
        · intro c x _ hx; exact (natDegree_smul_le c x).trans hx
      have hfinU : Module.Finite F (diffSpan L) := by
        let φ : diffSpan L →ₗ[F] (Fin (D + 1) → F) :=
          { toFun := fun p k => p.val.coeff k.val
            map_add' := fun p q => by ext k; simp
            map_smul' := fun c p => by ext k; simp }
        have hφ : Function.Injective φ := by
          intro p q h
          apply Subtype.ext; ext m
          by_cases hm : m ≤ D
          · exact congrFun h ⟨m, Nat.lt_succ_of_le hm⟩
          · have hp0 : p.val.coeff m = 0 :=
              coeff_eq_zero_of_natDegree_lt
                (lt_of_le_of_lt (hdegU p.val p.property) (Nat.lt_of_not_ge hm))
            have hq0 : q.val.coeff m = 0 :=
              coeff_eq_zero_of_natDegree_lt
                (lt_of_le_of_lt (hdegU q.val q.property) (Nat.lt_of_not_ge hm))
            rw [hp0, hq0]
        exact Module.Finite.of_injective φ hφ
      -- If finrank < i + 1, directly apply IH.
      by_cases hlt : Module.finrank F (diffSpan L) ≤ i
      · exact (ih L hdeg hagr hrat hlt).trans (PR_mono hDA hAn (Nat.le_succ i))
      have hdim_eq : Module.finrank F (diffSpan L) = i + 1 := by omega
      -- Constant sites where all polynomials in L agree.
      let Cidx : Finset (Fin n) :=
        univ.filter (fun j => ∀ f ∈ L, ∀ g ∈ L, f.eval (α j) = g.eval (α j))
      let c : ℕ := Cidx.card
      let Sval : Finset F := Cidx.image α
      have hScard : Sval.card = c := card_image_of_injective _ α.injective
      let Z : F[X] := nodal Sval
      have hZ_mon : Z.Monic := nodal_monic Sval
      have hZ_ne : Z ≠ 0 := hZ_mon.ne_zero
      have hZ_deg : Z.natDegree = c := by rw [nodal_natDegree, hScard]
      -- Bound c ≤ D - h * (i / R) via dividing out Z and applying finrank_le_mul_of_hasRatRankLE.
      have hc_le_D : c ≤ D := by
        obtain ⟨f, hf, g, hg, hne⟩ := Finset.one_lt_card.mp hcard
        have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
        have hdvd : Z ∣ f - g := nodal_dvd_of_eval_eq_zero (by
          intro x hx
          obtain ⟨j, hjC, rfl⟩ := mem_image.mp hx
          rw [eval_sub, (mem_filter.mp hjC).2 f hf g hg, sub_self])
        obtain ⟨q, hq⟩ := hdvd
        have hqne : q ≠ 0 := fun h0 => hsub_ne (by rw [hq, h0, mul_zero])
        have hsub_deg : (f - g).natDegree ≤ D :=
          (natDegree_sub_le f g).trans (max_le (hdeg f hf) (hdeg g hg))
        have hmul_deg : (Z * q).natDegree = c + q.natDegree := by
          rw [natDegree_mul hZ_ne hqne, hZ_deg]
        rw [hq] at hsub_deg
        omega
      let U' : Submodule F F[X] :=
        { carrier := {p | Z * p ∈ diffSpan L}
          add_mem' := fun {a b} ha hb => by
            change Z * (a + b) ∈ diffSpan L; rw [mul_add]; exact (diffSpan L).add_mem ha hb
          zero_mem' := by simp only [Set.mem_ofPred_eq, mul_zero]; exact (diffSpan L).zero_mem
          smul_mem' := fun a p hp => by
            change Z * (a • p) ∈ diffSpan L
            rw [mul_smul_comm]
            exact (diffSpan L).smul_mem a hp }
      have hZ_dvd_U : ∀ p ∈ diffSpan L, Z ∣ p := by
        intro p hp
        refine Submodule.span_induction ?_ (dvd_zero Z) (fun _ _ _ _ => dvd_add)
          (fun a x _ hx => ?_) hp
        · rintro _ ⟨f, hf, g, hg, rfl⟩
          exact nodal_dvd_of_eval_eq_zero (by
            intro x hx
            obtain ⟨j, hjC, rfl⟩ := mem_image.mp hx
            rw [eval_sub, (mem_filter.mp hjC).2 f hf g hg, sub_self])
        · obtain ⟨q, rfl⟩ := hx
          exact ⟨a • q, by rw [mul_smul_comm]⟩
      let ψ : U' →ₗ[F] diffSpan L :=
        { toFun := fun p => ⟨Z * p.val, p.property⟩
          map_add' := fun p q => by apply Subtype.ext; dsimp; ring
          map_smul' := fun a p => by apply Subtype.ext; dsimp; rw [mul_smul_comm] }
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨p, hp⟩
        obtain ⟨q, rfl⟩ := hZ_dvd_U p hp
        exact ⟨⟨q, hp⟩, rfl⟩
      have hψ_inj : Function.Injective ψ := by
        intro p q heq
        apply Subtype.ext
        exact mul_left_cancel₀ hZ_ne (congrArg Subtype.val heq)
      have hfin_eq : Module.finrank F U' = Module.finrank F (diffSpan L) :=
        (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq
      have hU'_deg : ∀ p ∈ U', p.natDegree ≤ D - c := by
        intro p hp
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hle : (Z * p).natDegree ≤ D := hdegU (Z * p) hp
          rw [natDegree_mul hZ_ne hp0, hZ_deg] at hle
          omega
      have hU'_rat : HasRatRankLE U' h R := hasRatRankLE_div_factor hZ_ne hrat
      have hdim_bound : i + 1 ≤ R * ((D - c) / h + 1) := by
        rw [← hdim_eq, ← hfin_eq]
        exact finrank_le_mul_of_hasRatRankLE hh hU'_deg hU'_rat
      have hc_cap_pair : h * (i / R) ≤ D - c ∧ c ≤ D - h * (i / R) := by
        have hq : i / R ≤ (D - c) / h := by
          have hm1 : R * (i / R) ≤ i := Nat.mul_div_le i R
          have h1 : R * (i / R) < R * ((D - c) / h + 1) := by omega
          have h2 : i / R < (D - c) / h + 1 := Nat.lt_of_mul_lt_mul_left h1
          omega
        have hm2 : h * (i / R) ≤ D - c :=
          (Nat.mul_le_mul_left h hq).trans (Nat.mul_div_le (D - c) h)
        exact ⟨hm2, by omega⟩
      have hc_cap : c ≤ D - h * (i / R) := hc_cap_pair.2
      -- Every nonconstant site cuts affine dimension strictly below i + 1.
      let Lsite (j : Fin n) : Finset F[X] := L.filter (fun f => f.eval (α j) = w j)
      have hsite_le : ∀ j ∈ univ \ Cidx, ((Lsite j).card : ℚ) ≤ PR n A D h R i := by
        intro j hj
        have hj_nc : j ∉ Cidx := (mem_sdiff.mp hj).2
        have hsub : Lsite j ⊆ L := filter_subset _ _
        have hdim_lt : Module.finrank F (diffSpan (Lsite j)) ≤ i := by
          have hle_sub : diffSpan (Lsite j) ≤ diffSpan L := diffSpan_mono hsub
          have hne_sub : diffSpan (Lsite j) < diffSpan L := by
            apply lt_of_le_of_ne hle_sub
            intro heq
            have hconst_sub : ∀ p ∈ diffSpan (Lsite j), p.eval (α j) = 0 := by
              intro p hp
              refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
                (fun a x _ hx => by rw [smul_eq_C_mul, eval_mul, hx, mul_zero]) hp
              rintro _ ⟨f, hf, g, hg, rfl⟩
              rw [eval_sub, (mem_filter.mp hf).2, (mem_filter.mp hg).2, sub_self]
            apply hj_nc
            refine mem_filter.mpr ⟨mem_univ j, fun f hf g hg => ?_⟩
            have hmem : f - g ∈ diffSpan (Lsite j) := heq.symm ▸ sub_mem_diffSpan hf hg
            have hz := hconst_sub (f - g) hmem
            rw [eval_sub] at hz
            exact sub_eq_zero.mp hz
          have hflt : Module.finrank F (diffSpan (Lsite j)) < Module.finrank F (diffSpan L) :=
            Submodule.finrank_lt_finrank_of_lt hne_sub
          omega
        exact ih (Lsite j) (fun f hf => hdeg f (hsub hf)) (fun f hf => hagr f (hsub hf))
          (hrat.mono_submodule (diffSpan_mono hsub)) hdim_lt
      -- Double-count incidences ∑ j, |Lsite j| = ∑ f ∈ L, agr(f, w).
      have hdc : ∑ f ∈ L, (univ.filter fun j : Fin n => f.eval (α j) = w j).card =
          ∑ j : Fin n, (Lsite j).card := by
        simp_rw [Lsite, Finset.card_filter]
        exact Finset.sum_comm
      have hlow : L.card * A ≤ ∑ j : Fin n, (Lsite j).card := by
        rw [← hdc]
        calc
          L.card * A = ∑ _f ∈ L, A := by simp
          _ ≤ ∑ f ∈ L, (univ.filter fun j : Fin n => f.eval (α j) = w j).card :=
            Finset.sum_le_sum hagr
      have hsplit : ∑ j : Fin n, (Lsite j).card =
          (∑ j ∈ Cidx, (Lsite j).card) + ∑ j ∈ univ \ Cidx, (Lsite j).card := by
        have hu : Cidx ∪ (univ \ Cidx) = univ := Finset.union_sdiff_of_subset (subset_univ Cidx)
        have hd : Disjoint Cidx (univ \ Cidx) := disjoint_sdiff_self_right
        rw [← Finset.sum_union hd, hu]
      have hlow_q : (L.card : ℚ) * (A : ℚ) ≤
          (c : ℚ) * (L.card : ℚ) + ((n - c : ℕ) : ℚ) * PR n A D h R i := by
        have h1 : ((L.card * A : ℕ) : ℚ) ≤
            (∑ j ∈ Cidx, ((Lsite j).card : ℚ)) + ∑ j ∈ univ \ Cidx, ((Lsite j).card : ℚ) := by
          have := hlow
          rw [hsplit] at this
          exact_mod_cast this
        have h2 : ∑ j ∈ Cidx, ((Lsite j).card : ℚ) ≤ (c : ℚ) * (L.card : ℚ) := by
          calc
            ∑ j ∈ Cidx, ((Lsite j).card : ℚ) ≤ ∑ _j ∈ Cidx, (L.card : ℚ) :=
              Finset.sum_le_sum fun j _ => by exact_mod_cast Finset.card_le_card (filter_subset _ _)
            _ = (c : ℚ) * (L.card : ℚ) := by simp [c]
        have h3 : ∑ j ∈ univ \ Cidx, ((Lsite j).card : ℚ) ≤
            ((n - c : ℕ) : ℚ) * PR n A D h R i := by
          have hcard_sc : (univ \ Cidx).card = n - c := by
            rw [card_sdiff_of_subset (subset_univ Cidx), card_univ, Fintype.card_fin]
          calc
            ∑ j ∈ univ \ Cidx, ((Lsite j).card : ℚ) ≤ ∑ _j ∈ univ \ Cidx, PR n A D h R i :=
              Finset.sum_le_sum hsite_le
            _ = ((n - c : ℕ) : ℚ) * PR n A D h R i := by simp [hcard_sc]
        push_cast at h1
        linarith
      -- Conclude L.card ≤ ((n - c)/(A - c)) * PR(i) ≤ ((n - cmax)/(A - cmax)) * PR(i) = PR(i+1).
      have hAc_pos : (0 : ℚ) < ((A - c : ℕ) : ℚ) := by exact_mod_cast (show 0 < A - c by omega)
      have hAc_eq : (A : ℚ) - (c : ℚ) = ((A - c : ℕ) : ℚ) := by
        rw [Nat.cast_sub (show c ≤ A by omega)]
      have hstep1 : (L.card : ℚ) ≤
          (((n - c : ℕ) : ℚ) / ((A - c : ℕ) : ℚ)) * PR n A D h R i := by
        have hmul : (L.card : ℚ) * ((A - c : ℕ) : ℚ) ≤ ((n - c : ℕ) : ℚ) * PR n A D h R i := by
          rw [← hAc_eq]; linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hAc_pos]
        exact hmul
      let cmax : ℕ := D - h * (i / R)
      have hcmax_le_D : cmax ≤ D := Nat.sub_le _ _
      have hD_sub_le : h * (i / R) ≤ D := le_trans hc_cap_pair.1 (Nat.sub_le D c)
      have hratio_mono : ((n - c : ℕ) : ℚ) / ((A - c : ℕ) : ℚ) ≤
          ((n - D + h * (i / R) : ℕ) : ℚ) / ((A - D + h * (i / R) : ℕ) : ℚ) := by
        have hn_eq : n - cmax = n - D + h * (i / R) := by dsimp [cmax]; omega
        have hA_eq : A - cmax = A - D + h * (i / R) := by dsimp [cmax]; omega
        rw [← hn_eq, ← hA_eq]
        have hAmax_pos : (0 : ℚ) < ((A - cmax : ℕ) : ℚ) := by
          exact_mod_cast (show 0 < A - cmax by omega)
        rw [div_le_div_iff₀ hAc_pos hAmax_pos]
        have hnat : (n - c) * (A - cmax) ≤ (n - cmax) * (A - c) := by
          have hc_le : c ≤ cmax := hc_cap
          have h1 : (n - c) * (A - cmax) + (n - A) * (cmax - c) = (n - cmax) * (A - c) := by
            zify [show c ≤ n by omega, show cmax ≤ n by omega,
                  show c ≤ A by omega, show cmax ≤ A by omega,
                  show c ≤ cmax by omega, hAn]
            ring
          omega
        exact_mod_cast hnat
      rw [PR_succ]
      have hPR_nn : (0 : ℚ) ≤ PR n A D h R i := le_trans zero_le_one (PR_one_le hDA hAn)
      calc
        (L.card : ℚ) ≤ (((n - c : ℕ) : ℚ) / ((A - c : ℕ) : ℚ)) * PR n A D h R i := hstep1
        _ ≤ (((n - D + h * (i / R) : ℕ) : ℚ) / ((A - D + h * (i / R) : ℕ) : ℚ)) *
            PR n A D h R i := mul_le_mul_of_nonneg_right hratio_mono hPR_nn
        _ = PR n A D h R i *
            (((n - D + h * (i / R) : ℕ) : ℚ) / ((A - D + h * (i / R) : ℕ) : ℚ)) := mul_comm _ _

/-- Direct form using `Module.finrank F (diffSpan L)`. -/
theorem card_le_PR_of_hasRatRankLE {n A D h R : ℕ} (hh : 0 < h) (hR : 0 < R)
    (hDA : D < A) (hAn : A ≤ n)
    (α : Fin n ↪ F) (w : Fin n → F) (L : Finset F[X])
    (hdeg : ∀ f ∈ L, f.natDegree ≤ D)
    (hagr : ∀ f ∈ L, A ≤ (univ.filter fun j : Fin n => f.eval (α j) = w j).card)
    (hrat : HasRatRankLE (diffSpan L) h R) :
    (L.card : ℚ) ≤ PR n A D h R (Module.finrank F (diffSpan L)) :=
  card_le_PR_of_le_dim hh hR hDA hAn α w _ L hdeg hagr hrat le_rfl

/-- Grouping `d * R` factors of `PR` into `d` blocks of `R` identical terms yields an exact
`R`-th power. -/
theorem PR_mul_eq_pow (n A D h R d : ℕ) (hR : 0 < R) :
    PR n A D h R (d * R) =
      (∏ t ∈ range d, ((n - D + h * t : ℕ) : ℚ) / ((A - D + h * t : ℕ) : ℚ)) ^ R := by
  induction d with
  | zero => simp [PR_zero]
  | succ d ih =>
    have heq : (d + 1) * R = d * R + R := by ring
    rw [heq]
    have hblk : ∀ k : ℕ, k ≤ R → PR n A D h R (d * R + k) =
        PR n A D h R (d * R) *
          (((n - D + h * d : ℕ) : ℚ) / ((A - D + h * d : ℕ) : ℚ)) ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        have hklt : k < R := by omega
        have hdiv : (d * R + k) / R = d := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hklt, zero_add]
        rw [show d * R + (k + 1) = (d * R + k) + 1 by omega, PR_succ, hdiv,
          ihk (Nat.le_of_lt hklt), pow_succ]
        ring
    rw [hblk R le_rfl, ih, prod_range_succ, mul_pow]

private lemma PR_pow_lt_of_nat (n A D h R d B : ℕ) (hR : 0 < R) (hDA : D < A)
    (hnat : (∏ t ∈ range d, (n - D + h * t)) ^ R <
      B * (∏ t ∈ range d, (A - D + h * t)) ^ R) :
    PR n A D h R (d * R) < (B : ℚ) := by
  rw [PR_mul_eq_pow n A D h R d hR, Finset.prod_div_distrib, div_pow]
  have hden_nat : 0 < (∏ t ∈ range d, (A - D + h * t)) ^ R :=
    pow_pos (Finset.prod_pos fun t _ => by omega) R
  have hden_q : (0 : ℚ) < (((∏ t ∈ range d, (A - D + h * t)) ^ R : ℕ) : ℚ) := by
    exact_mod_cast hden_nat
  have hnum_cast : (∏ t ∈ range d, ((n - D + h * t : ℕ) : ℚ)) ^ R =
      (((∏ t ∈ range d, (n - D + h * t)) ^ R : ℕ) : ℚ) := by push_cast; rfl
  have hden_cast : (∏ t ∈ range d, ((A - D + h * t : ℕ) : ℚ)) ^ R =
      (((∏ t ∈ range d, (A - D + h * t)) ^ R : ℕ) : ℚ) := by push_cast; rfl
  rw [hnum_cast, hden_cast, div_lt_iff₀ hden_q]
  exact_mod_cast hnat

/-- Fast kernel-friendly upper bound: if `∏_{t < d} (n - D + h*t) ≤ 2^e * ∏_{t < d} (A - D + h*t)`
and `2^(R * e) < B`, then `PR n A D h R (d * R) < B`. -/
private lemma PR_pow_lt_of_pow2 (n A D h R d e B : ℕ) (hR : 0 < R) (hDA : D < A)
    (hpow : ∏ t ∈ range d, (n - D + h * t) ≤ 2 ^ e * ∏ t ∈ range d, (A - D + h * t))
    (hlt : 2 ^ (R * e) < B) :
    PR n A D h R (d * R) < (B : ℚ) := by
  apply PR_pow_lt_of_nat n A D h R d B hR hDA
  have h1 : (∏ t ∈ range d, (n - D + h * t)) ^ R ≤
      (2 ^ e * ∏ t ∈ range d, (A - D + h * t)) ^ R := Nat.pow_le_pow_left hpow R
  have h2 : (2 ^ e * ∏ t ∈ range d, (A - D + h * t)) ^ R =
      2 ^ (R * e) * (∏ t ∈ range d, (A - D + h * t)) ^ R := by
    rw [mul_pow, ← pow_mul, mul_comm e R]
  have hden : 0 < (∏ t ∈ range d, (A - D + h * t)) ^ R :=
    pow_pos (Finset.prod_pos fun t _ => by omega) R
  exact lt_of_le_of_lt (h2 ▸ h1) (Nat.mul_lt_mul_of_pos_right hlt hden)

/-- Recursive predicate verifying `1000 * (a + b * (i + t)) ≤ ubs[t] * (c + b * (i + t))`. -/
private def checkScaled (a b c : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | i, u :: rest => 1000 * (a + b * i) ≤ u * (c + b * i) ∧ checkScaled a b c (i + 1) rest

private lemma prod_le_of_checkScaled (a b c : ℕ) :
    ∀ (i : ℕ) (ubs : List ℕ), checkScaled a b c i ubs →
      1000 ^ ubs.length * (∏ t ∈ range ubs.length, (a + b * (i + t))) ≤
        ubs.prod * (∏ t ∈ range ubs.length, (c + b * (i + t)))
  | _, [], _ => by simp
  | i, u :: rest, ⟨hhead, htail⟩ => by
    have hih := prod_le_of_checkScaled a b c (i + 1) rest htail
    have hshift : ∀ f : ℕ → ℕ,
        ∏ t ∈ range (rest.length + 1), f (i + t) =
          f i * ∏ t ∈ range rest.length, f (i + 1 + t) := by
      intro f
      rw [Finset.prod_range_succ']
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      congr 1; omega
    simp only [List.length_cons, List.prod_cons, pow_succ]
    rw [hshift (fun k => a + b * k), hshift (fun k => c + b * k)]
    calc
      1000 ^ rest.length * 1000 *
          ((a + b * i) * ∏ t ∈ range rest.length, (a + b * (i + 1 + t)))
          = (1000 * (a + b * i)) *
            (1000 ^ rest.length * ∏ t ∈ range rest.length, (a + b * (i + 1 + t))) := by ring
      _ ≤ (u * (c + b * i)) *
          (rest.prod * ∏ t ∈ range rest.length, (c + b * (i + 1 + t))) :=
            Nat.mul_le_mul hhead hih
      _ = u * rest.prod *
          ((c + b * i) * ∏ t ∈ range rest.length, (c + b * (i + 1 + t))) := by ring

private lemma prod_le_of_scaled (n A D h : ℕ) (ubs : List ℕ) (e : ℕ)
    (hcheck : checkScaled (n - D) h (A - D) 0 ubs)
    (hprod : ubs.prod ≤ 2 ^ e * 1000 ^ ubs.length) :
    ∏ t ∈ range ubs.length, (n - D + h * t) ≤
      2 ^ e * ∏ t ∈ range ubs.length, (A - D + h * t) := by
  have h1 : 1000 ^ ubs.length * ∏ t ∈ range ubs.length, (n - D + h * t) ≤
      ubs.prod * ∏ t ∈ range ubs.length, (A - D + h * t) := by
    simpa only [zero_add] using prod_le_of_checkScaled (n - D) h (A - D) 0 ubs hcheck
  have h2 : ubs.prod * ∏ t ∈ range ubs.length, (A - D + h * t) ≤
      1000 ^ ubs.length * (2 ^ e * ∏ t ∈ range ubs.length, (A - D + h * t)) := by
    calc
      ubs.prod * ∏ t ∈ range ubs.length, (A - D + h * t)
          ≤ (2 ^ e * 1000 ^ ubs.length) * ∏ t ∈ range ubs.length, (A - D + h * t) :=
            Nat.mul_le_mul_right _ hprod
      _ = 1000 ^ ubs.length * (2 ^ e * ∏ t ∈ range ubs.length, (A - D + h * t)) := by ring
  exact Nat.le_of_mul_le_mul_left (h1.trans h2) (by positivity)

/-- Concrete `n = 2^30`, rate `1/2`, `s = 64` (`h = 2^24`), `q = 0` bound:
at `δ = 0.35` (`A = 697,932,186`), any rational-rank-`≤ 3` flat (`r ≤ 96`) holds
strictly fewer than `B_BLS` codewords (`2^(3*33) = 2^99 < B_BLS`). -/
theorem PR_bls_delta035_s64_R3 :
    PR (2 ^ 30) 697932186 (2 ^ 29 - 1) (2 ^ 24) 3 96 <
      (154095187621958656428822154526901524485 : ℚ) := by
  rw [show (96 : ℕ) = 32 * 3 by norm_num]
  refine PR_pow_lt_of_pow2 (2 ^ 30) 697932186 (2 ^ 29 - 1) (2 ^ 24) 3 32 33
    154095187621958656428822154526901524485 (by omega) (by omega) ?_ (by norm_num)
  exact prod_le_of_scaled (2 ^ 30) 697932186 (2 ^ 29 - 1) (2 ^ 24)
    [3334, 3114, 2932, 2778, 2648, 2535, 2436, 2350,
     2273, 2205, 2143, 2088, 2038, 1992, 1950, 1911,
     1875, 1843, 1812, 1784, 1757, 1733, 1709, 1688,
     1667, 1648, 1630, 1613, 1596, 1581, 1566, 1552] 33
    (by simp only [checkScaled]; norm_num)
    (by simp only [List.length_cons, List.length_nil, List.prod_cons, List.prod_nil]; norm_num)

/-- At `δ = 0.40` (`A = 644,245,095`), any rational-rank-`≤ 3` flat (`s = 64, q = 0, r ≤ 96`)
holds strictly fewer than `B_BLS` codewords (`2^(3*40) = 2^120 < B_BLS`). -/
theorem PR_bls_delta040_s64_R3 :
    PR (2 ^ 30) 644245095 (2 ^ 29 - 1) (2 ^ 24) 3 96 <
      (154095187621958656428822154526901524485 : ℚ) := by
  rw [show (96 : ℕ) = 32 * 3 by norm_num]
  refine PR_pow_lt_of_pow2 (2 ^ 30) 644245095 (2 ^ 29 - 1) (2 ^ 24) 3 32 40
    154095187621958656428822154526901524485 (by omega) (by omega) ?_ (by norm_num)
  exact prod_le_of_scaled (2 ^ 30) 644245095 (2 ^ 29 - 1) (2 ^ 24)
    [5000, 4460, 4048, 3724, 3462, 3246, 3065, 2911,
     2778, 2663, 2561, 2472, 2392, 2320, 2255, 2197,
     2143, 2095, 2050, 2008, 1970, 1935, 1902, 1871,
     1843, 1816, 1791, 1767, 1745, 1724, 1704, 1685] 40
    (by simp only [checkScaled]; norm_num)
    (by simp only [List.length_cons, List.length_nil, List.prod_cons, List.prod_nil]; norm_num)

/-- At `δ = 0.46875` (`A = 570,425,344`), any rational-rank-`≤ 2` flat (`s = 64, q = 0, r ≤ 64`)
holds strictly fewer than `B_BLS` codewords (`2^(2*55) = 2^110 < B_BLS`). -/
theorem PR_bls_delta046875_s64_R2 :
    PR (2 ^ 30) 570425344 (2 ^ 29 - 1) (2 ^ 24) 2 64 <
      (154095187621958656428822154526901524485 : ℚ) := by
  rw [show (64 : ℕ) = 32 * 2 by norm_num]
  refine PR_pow_lt_of_pow2 (2 ^ 30) 570425344 (2 ^ 29 - 1) (2 ^ 24) 2 32 55
    154095187621958656428822154526901524485 (by omega) (by omega) ?_ (by norm_num)
  exact prod_le_of_scaled (2 ^ 30) 570425344 (2 ^ 29 - 1) (2 ^ 24)
    [16000, 11000, 8500, 7000, 6000, 5286, 4750, 4334,
     4000, 3728, 3500, 3308, 3143, 3000, 2875, 2765,
     2667, 2579, 2500, 2429, 2364, 2305, 2250, 2200,
     2154, 2112, 2072, 2035, 2000, 1968, 1938, 1910] 55
    (by simp only [checkScaled]; norm_num)
    (by simp only [List.length_cons, List.length_nil, List.prod_cons, List.prod_nil]; norm_num)

end ListBound

end ProximityGap.FibreDifferenceRank
