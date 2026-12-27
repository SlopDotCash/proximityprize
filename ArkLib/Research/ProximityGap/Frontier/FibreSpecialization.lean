/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.FibreDifferenceRank
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Fibre-rank specialization inequality and BLS 44-fibre bound

Formalizes the specialization inequality (1), the uniform-checks corollary, and
the exact arithmetic bounds of `docs/research/proximity-gap/fibre-difference-rank.md`
over an arbitrary field `F` and any `N` full size-`h` fibres of `X ^ h`, stacked on
`ProximityGap.FibreDifferenceRank` (`PR #5234`).

Main results:
1. `col` decomposition: every `f : F[X]` decomposes uniquely as
   `∑ j : Fin h, X ^ j.1 * (col h f j).comp (X ^ h)` with
   `natDegree < d * h → ∀ j, (col h f j).natDegree < d`.
2. `fibreRank_eq_colEvalRank`: by invertibility of the `h × h` Vandermonde matrix
   on each distinct size-`h` fibre, the restriction rank `ρ_a` of `U` on fibre `a`
   equals the rank of evaluated column vectors at `z a`.
3. `fibreRank_le_ratRank`: `ρ_a ≤ R` at every fibre `a` (including fibres where a
   chosen basis minor vanishes), via vanishing of `(R + 1) × (R + 1)` minors.
4. `specialization_inequality`: for `0 < h`, `0 < d`, and `U ≤ F[X]` of degree
   `< d * h` with `r = finrank F U` and rational rank `R = ratRank U h`,
   `R ≤ r ∧ r + ∑ a, (R - fibreRank U S a) ≤ d * R`.
5. `hasRatRankLE_of_ratRank_le`: connects `ratRank U h ≤ R` to `HasRatRankLE U h R`
   from `FibreDifferenceRank.lean`.
6. `card_le_PR_of_many_low_rank_fibres`: if `L.card ≥ 2` and at least `q ≥ d` of the
   `N` fibres have `fibreRank (diffSpan L) S a ≤ b`, then there exists `R` with
   `1 ≤ R ≤ min h (q * b / (q - d + 1))` and
   `(L.card : ℚ) ≤ PR n A D h R (d * R - q * (R - min R b))`.
7. Exact arithmetic witnesses (`checkScaled` + `norm_num`):
   all 6 rows of the uniform-checks table plus the BLS headline theorem
   `bls_over_budget_has_44_high_rank_fibres`: any list in `RS[F, α, 2^29]` on `128`
   full size-`2^23` fibres of `X^{2^23}` with `A = 549453955` agreements and
   `B_BLS < L.card` has difference rank at least `2` on at least `44` of the `128`
   fibres.

Note: This closes the single-flat `q ≥ 85` specialization bound unconditionally.
Bounding an unrestricted list (covering all flats with `q ≤ 84`) remains open.
-/

set_option autoImplicit false

namespace ProximityGap.FibreSpecialization

open Polynomial Finset Matrix
open ProximityGap.FibreDifferenceRank
open scoped BigOperators

section ColumnDecomp

variable {F : Type*} [Field F]

/-- The `j`-th quotient column of `f : F[X]` modulo `h`:
`(col h f j).coeff m = f.coeff (j + m * h)` for `0 < h`. -/
noncomputable def col (h : ℕ) (f : F[X]) (j : Fin h) : F[X] :=
  (Finset.range (f.natDegree + 1)).sum fun m =>
    Polynomial.monomial m (f.coeff (j.1 + m * h))

lemma coeff_col {h : ℕ} (hh : 0 < h) (f : F[X]) (j : Fin h) (m : ℕ) :
    (col h f j).coeff m = f.coeff (j.1 + m * h) := by
  unfold col
  have hsum : (∑ x ∈ Finset.range (f.natDegree + 1),
      Polynomial.monomial x (f.coeff (j.1 + x * h))).coeff m =
      ∑ x ∈ Finset.range (f.natDegree + 1),
        (Polynomial.monomial x (f.coeff (j.1 + x * h))).coeff m :=
    map_sum (Polynomial.lcoeff F m) _ _
  rw [hsum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · have hge : f.natDegree + 1 ≤ m := by
      simp only [Finset.mem_range, not_lt] at hm; exact hm
    have hmul : m ≤ m * h := Nat.le_mul_of_pos_right m hh
    have hlt : f.natDegree < j.1 + m * h := by omega
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm

lemma col_zero {h : ℕ} (hh : 0 < h) (j : Fin h) : col h (0 : F[X]) j = 0 := by
  ext m; simp [coeff_col hh]

lemma col_add {h : ℕ} (hh : 0 < h) (f g : F[X]) (j : Fin h) :
    col h (f + g) j = col h f j + col h g j := by
  ext m; simp [coeff_col hh]

lemma col_smul {h : ℕ} (hh : 0 < h) (c : F) (f : F[X]) (j : Fin h) :
    col h (c • f) j = c • col h f j := by
  ext m; simp [coeff_col hh]

/-- `col h · j` as an `F`-linear map `F[X] →ₗ[F] F[X]`. -/
noncomputable def colLin {h : ℕ} (hh : 0 < h) (j : Fin h) : F[X] →ₗ[F] F[X] where
  toFun f := col h f j
  map_add' f g := col_add hh f g j
  map_smul' c f := col_smul hh c f j

lemma coeff_comp_X_pow {h : ℕ} (hh : 0 < h) (g : F[X]) (k : ℕ) :
    (g.comp (X ^ h)).coeff k = if h ∣ k then g.coeff (k / h) else 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial m a =>
    rw [Polynomial.monomial_comp]
    simp only [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases hdiv : h ∣ k
    · obtain ⟨t, rfl⟩ := hdiv
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hh]
      by_cases hmt : m = t
      · subst hmt; simp
      · have hne : h * t ≠ h * m := fun heq => hmt (Nat.eq_of_mul_eq_mul_left hh heq).symm
        simp only [hne, hmt, Finsupp.single_apply, ↓reduceIte, mul_zero]
    · simp only [hdiv, ↓reduceIte]
      have hne : k ≠ h * m := fun heq => hdiv ⟨m, heq⟩
      simp only [hne, ↓reduceIte, mul_zero]

lemma coeff_X_pow_mul_comp {h : ℕ} (hh : 0 < h) (j : ℕ) (hj : j < h)
    (g : F[X]) (k : ℕ) :
    (X ^ j * g.comp (X ^ h)).coeff k =
      if k % h = j then g.coeff (k / h) else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hjk : j ≤ k
  · simp only [hjk, ↓reduceIte, coeff_comp_X_pow hh]
    by_cases hmod : k % h = j
    · have hdiv : h ∣ k - j := by
        have h1 := Nat.div_add_mod k h
        exact ⟨k / h, by omega⟩
      have hq : (k - j) / h = k / h := by
        have h1 := Nat.div_add_mod k h
        have h2 : k - j = h * (k / h) := by omega
        rw [h2, Nat.mul_div_cancel_left _ hh]
      simp [hmod, hdiv, hq]
    · have hndiv : ¬ h ∣ k - j := by
        rintro ⟨t, ht⟩
        have h1 : k = j + h * t := by omega
        have h2 : k % h = j % h := by
          rw [h1, Nat.add_mul_mod_self_left]
        rw [Nat.mod_eq_of_lt hj] at h2
        exact hmod h2
      simp [hmod, hndiv]
  · simp only [hjk, ↓reduceIte]
    have hne : k % h ≠ j := by
      have : k % h ≤ k := Nat.mod_le k h
      omega
    simp [hne]

lemma eq_sum_X_pow_mul_col_comp {h : ℕ} (hh : 0 < h) (f : F[X]) :
    f = ∑ j : Fin h, X ^ j.1 * (col h f j).comp (X ^ h) := by
  ext k
  have hsum : (∑ j : Fin h, X ^ j.1 * (col h f j).comp (X ^ h)).coeff k =
      ∑ j : Fin h, (X ^ j.1 * (col h f j).comp (X ^ h)).coeff k :=
    map_sum (Polynomial.lcoeff F k) _ _
  rw [hsum]
  have hrhs : (∑ j : Fin h, (X ^ j.1 * (col h f j).comp (X ^ h)).coeff k) =
      ∑ j : Fin h, if k % h = j.1 then (col h f j).coeff (k / h) else 0 :=
    Finset.sum_congr rfl fun j _ => coeff_X_pow_mul_comp hh j.1 j.2 _ k
  rw [hrhs]
  let j0 : Fin h := ⟨k % h, Nat.mod_lt k hh⟩
  have hsingle : (∑ j : Fin h, if k % h = j.1 then (col h f j).coeff (k / h) else 0) =
      (col h f j0).coeff (k / h) := by
    rw [Finset.sum_eq_single j0]
    · simp [j0]
    · intro b _ hb
      have hne : k % h ≠ b.1 := fun heq => hb (Fin.ext heq.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ j0) hnot
  rw [hsingle, coeff_col hh]
  congr 1
  exact (Nat.mod_add_div' k h).symm

lemma eq_zero_of_col_eq_zero {h : ℕ} (hh : 0 < h) {f : F[X]}
    (hf : ∀ j : Fin h, col h f j = 0) : f = 0 := by
  rw [eq_sum_X_pow_mul_col_comp hh f]
  simp [hf]

lemma col_sum_X_pow_mul_comp {h : ℕ} (hh : 0 < h) (g : Fin h → F[X]) (j : Fin h) :
    col h (∑ i : Fin h, X ^ i.1 * (g i).comp (X ^ h)) j = g j := by
  ext m
  rw [coeff_col hh]
  have hsum : (∑ i : Fin h, X ^ i.1 * (g i).comp (X ^ h)).coeff (j.1 + m * h) =
      ∑ i : Fin h, (X ^ i.1 * (g i).comp (X ^ h)).coeff (j.1 + m * h) :=
    map_sum (Polynomial.lcoeff F (j.1 + m * h)) _ _
  rw [hsum]
  have hrhs : (∑ i : Fin h, (X ^ i.1 * (g i).comp (X ^ h)).coeff (j.1 + m * h)) =
      ∑ i : Fin h, if (j.1 + m * h) % h = i.1 then (g i).coeff ((j.1 + m * h) / h) else 0 :=
    Finset.sum_congr rfl fun i _ => coeff_X_pow_mul_comp hh i.1 i.2 _ _
  rw [hrhs]
  have hmod : (j.1 + m * h) % h = j.1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  have hdiv : (j.1 + m * h) / h = m := by
    rw [Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt j.2, zero_add]
  rw [hmod, hdiv, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have hne : j.1 ≠ b.1 := fun heq => hb (Fin.ext heq.symm)
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

lemma natDegree_col_lt {h d : ℕ} (hh : 0 < h) (hd : 0 < d) {f : F[X]}
    (hf : f.natDegree < d * h) (j : Fin h) :
    (col h f j).natDegree < d := by
  by_contra hge
  push Not at hge
  have hne : col h f j ≠ 0 := by
    intro hz; simp [hz] at hge; omega
  have hlc : (col h f j).coeff (col h f j).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hne
  rw [coeff_col hh] at hlc
  have hlt : f.natDegree < j.1 + (col h f j).natDegree * h := by
    have : d * h ≤ (col h f j).natDegree * h := Nat.mul_le_mul_right h hge
    omega
  exact hlc (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)

lemma eval_eq_sum_col_eval {h : ℕ} (hh : 0 < h) (f : F[X]) {x z : F} (hx : x ^ h = z) :
    f.eval x = ∑ j : Fin h, x ^ j.1 * (col h f j).eval z := by
  conv_lhs => rw [eq_sum_X_pow_mul_col_comp hh f]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, hx]

end ColumnDecomp

section RationalRankAndFibreRank

variable {F : Type*} [Field F]

/-- Quotient-column vector of `f` viewed over the rational function field `F⟮X⟯`. -/
noncomputable def colRat (h : ℕ) (f : F[X]) : Fin h → RatFunc F :=
  fun j => algebraMap F[X] (RatFunc F) (col h f j)

lemma colRat_add {h : ℕ} (hh : 0 < h) (f g : F[X]) :
    colRat h (f + g) = colRat h f + colRat h g := by
  ext j; simp [colRat, col_add hh, map_add]

lemma colRat_smul {h : ℕ} (hh : 0 < h) (c : F) (f : F[X]) :
    colRat h (c • f) = algebraMap F (RatFunc F) c • colRat h f := by
  ext j
  change algebraMap F[X] (RatFunc F) (col h (c • f) j) =
    algebraMap F (RatFunc F) c * algebraMap F[X] (RatFunc F) (col h f j)
  rw [col_smul hh, Polynomial.smul_eq_C_mul, map_mul]
  congr 1

/-- The `RatFunc F`-span of the quotient columns of `U ≤ F[X]`. -/
noncomputable def colRatSpan (U : Submodule F F[X]) (h : ℕ) :
    Submodule (RatFunc F) (Fin h → RatFunc F) :=
  Submodule.span (RatFunc F) (colRat h '' (U : Set F[X]))

/-- The exact rational rank `R` of `U ≤ F[X]` over `F(X ^ h)`. -/
noncomputable def ratRank (U : Submodule F F[X]) (h : ℕ) : ℕ :=
  Module.finrank (RatFunc F) (colRatSpan U h)

lemma colRat_mem_colRatSpan {U : Submodule F F[X]} {h : ℕ} {f : F[X]} (hf : f ∈ U) :
    colRat h f ∈ colRatSpan U h :=
  Submodule.subset_span ⟨f, hf, rfl⟩

lemma ratRank_le_h (U : Submodule F F[X]) (h : ℕ) : ratRank U h ≤ h := by
  calc ratRank U h
      = Module.finrank (RatFunc F) (colRatSpan U h) := rfl
    _ ≤ Module.finrank (RatFunc F) (Fin h → RatFunc F) := Submodule.finrank_le _
    _ = h := Module.finrank_fin_fun (RatFunc F)

lemma ratRank_le_finrank {U : Submodule F F[X]} {h : ℕ} (hh : 0 < h)
    [FiniteDimensional F U] : ratRank U h ≤ Module.finrank F U := by
  let b := Module.finBasis F U
  let s : Set (Fin h → RatFunc F) := Set.range (fun k => colRat h (b k).1)
  have hspan : colRatSpan U h ≤ Submodule.span (RatFunc F) s := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    have hf_eq : (⟨f, hf⟩ : U) = ∑ k, b.repr ⟨f, hf⟩ k • b k := (b.sum_repr ⟨f, hf⟩).symm
    have hval : f = ∑ k, b.repr ⟨f, hf⟩ k • (b k).1 := by
      have h1 := congr_arg Subtype.val hf_eq
      rw [Submodule.coe_sum] at h1
      exact h1
    rw [hval]
    have hsum : colRat h (∑ k, b.repr ⟨f, hf⟩ k • (b k).1) =
        ∑ k, algebraMap F (RatFunc F) (b.repr ⟨f, hf⟩ k) • colRat h (b k).1 := by
      induction (Finset.univ : Finset (Fin (Module.finrank F U))) using Finset.induction_on with
      | empty =>
        ext j; simp [colRat, col_zero hh]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, colRat_add hh, colRat_smul hh, ih]
    rw [hsum]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨k, rfl⟩
  classical
  have hs_le : (Finset.univ.image (fun k => colRat h (b k).1)).card ≤ Module.finrank F U := by
    calc (Finset.univ.image (fun k => colRat h (b k).1)).card
        ≤ (Finset.univ : Finset (Fin (Module.finrank F U))).card := Finset.card_image_le
      _ = Module.finrank F U := Finset.card_fin _
  have hs_eq : (↑(Finset.univ.image (fun k => colRat h (b k).1)) :
      Set (Fin h → RatFunc F)) = s := by
    ext x; simp [s]
  calc ratRank U h
      = Module.finrank (RatFunc F) (colRatSpan U h) := rfl
    _ ≤ Module.finrank (RatFunc F) (Submodule.span (RatFunc F) s) :=
        Submodule.finrank_mono hspan
    _ ≤ (Finset.univ.image (fun k => colRat h (b k).1)).card := by
        rw [← hs_eq]
        exact finrank_span_finset_le_card _
    _ ≤ Module.finrank F U := hs_le

/-- `ratRank U h ≤ R` implies the denominator-free predicate `HasRatRankLE U h R`. -/
theorem hasRatRankLE_of_ratRank_le {U : Submodule F F[X]} {h R : ℕ} (hh : 0 < h)
    (hR : ratRank U h ≤ R) : HasRatRankLE U h R := by
  intro b hb
  let v : Fin (R + 1) → colRatSpan U h := fun j => ⟨colRat h (b j), colRat_mem_colRatSpan (hb j)⟩
  have hdep : ¬ LinearIndependent (RatFunc F) v := by
    intro hind
    have hle := hind.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact absurd (hle.trans hR) (by omega)
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hsum, j0, hj0⟩ := hdep
  let q : Fin (R + 1) → F[X] := fun j =>
    (g j).num * ∏ k ∈ Finset.univ.erase j, (g k).denom
  have hq_ne : q j0 ≠ 0 := by
    have hnum_ne : (g j0).num ≠ 0 := by
      intro hz
      have hdiv := RatFunc.num_div_denom (g j0)
      rw [hz, map_zero, zero_div] at hdiv
      exact hj0 hdiv.symm
    refine mul_ne_zero hnum_ne (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
    exact RatFunc.denom_ne_zero (g k)
  let D : F[X] := ∏ k : Fin (R + 1), (g k).denom
  have hq_alg : ∀ j, algebraMap F[X] (RatFunc F) (q j) =
      algebraMap F[X] (RatFunc F) D * g j := by
    intro j
    have hD_split : D = (g j).denom * ∏ k ∈ Finset.univ.erase j, (g k).denom := by
      exact (Finset.mul_prod_erase Finset.univ (fun k => (g k).denom) (Finset.mem_univ j)).symm
    have hden_ne : algebraMap F[X] (RatFunc F) (g j).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (g j))
    have hdiv_eq : algebraMap F[X] (RatFunc F) (g j).num /
        algebraMap F[X] (RatFunc F) (g j).denom = g j := RatFunc.num_div_denom (g j)
    rw [hD_split, map_mul, map_mul]
    calc algebraMap F[X] (RatFunc F) (g j).num *
            algebraMap F[X] (RatFunc F) (∏ k ∈ Finset.univ.erase j, (g k).denom)
        = (algebraMap F[X] (RatFunc F) (g j).denom *
            (algebraMap F[X] (RatFunc F) (g j).num /
              algebraMap F[X] (RatFunc F) (g j).denom)) *
            algebraMap F[X] (RatFunc F) (∏ k ∈ Finset.univ.erase j, (g k).denom) := by
          rw [mul_div_cancel₀ _ hden_ne]
      _ = (algebraMap F[X] (RatFunc F) (g j).denom *
            algebraMap F[X] (RatFunc F) (∏ k ∈ Finset.univ.erase j, (g k).denom)) * g j := by
          rw [hdiv_eq]; ring
  have hcol_zero : ∀ i : Fin h, ∑ j : Fin (R + 1), q j * col h (b j) i = 0 := by
    intro i
    apply RatFunc.algebraMap_injective F
    rw [map_zero, map_sum]
    have hterm : (∑ j : Fin (R + 1), algebraMap F[X] (RatFunc F) (q j * col h (b j) i)) =
        algebraMap F[X] (RatFunc F) D * ∑ j : Fin (R + 1), g j * colRat h (b j) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hq_alg j, mul_assoc]; rfl
    rw [hterm]
    have hval : (∑ j : Fin (R + 1), g j * colRat h (b j) i) = 0 := by
      have hv := congr_fun (congr_arg Subtype.val hsum) i
      change (∑ j : Fin (R + 1), g j • v j).1 i = 0 at hv
      simpa [Submodule.coe_sum, v, smul_eq_mul] using hv
    rw [hval, mul_zero]
  refine ⟨q, ⟨j0, hq_ne⟩, ?_⟩
  have hpoly : ∑ j : Fin (R + 1), (q j).comp (X ^ h) * b j =
      ∑ i : Fin h, X ^ i.1 * (∑ j : Fin (R + 1), q j * col h (b j) i).comp (X ^ h) := by
    have h1 : ∀ j, (q j).comp (X ^ h) * b j =
        ∑ i : Fin h, X ^ i.1 * (q j * col h (b j) i).comp (X ^ h) := by
      intro j
      conv_lhs => rw [eq_sum_X_pow_mul_col_comp hh (b j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm ((q j).comp (X ^ h)) (X ^ i.1)]
      congr 1
      exact (Polynomial.mul_comp _ _ _).symm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomp_sum : (∑ j : Fin (R + 1), q j * col h (b j) i).comp (X ^ h) =
        ∑ j : Fin (R + 1), (q j * col h (b j) i).comp (X ^ h) := by
      induction (Finset.univ : Finset (Fin (R + 1))) using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]
    rw [hcomp_sum, Finset.mul_sum]
  rw [hpoly]
  simp [hcol_zero]

/-- Column evaluation map `f ↦ (fun j => (col h f j).eval (z a))` on `U`. -/
noncomputable def colEvalMap {h N : ℕ} (hh : 0 < h) (U : Submodule F F[X])
    (z : Fin N → F) (a : Fin N) : U →ₗ[F] (Fin h → F) where
  toFun f j := (col h f.1 j).eval (z a)
  map_add' f g := by ext j; simp [col_add hh]
  map_smul' c f := by ext j; simp [col_smul hh]

/-- Fibre evaluation map `f ↦ (fun j => f.eval (S a j))` on `U`. -/
noncomputable def evalFibreMap {h N : ℕ} (U : Submodule F F[X])
    (S : Fin N → Fin h → F) (a : Fin N) : U →ₗ[F] (Fin h → F) where
  toFun f j := f.1.eval (S a j)
  map_add' f g := by ext j; simp
  map_smul' c f := by ext j; simp

/-- The restriction rank `ρ_a` of `U` on fibre `a`. -/
noncomputable def fibreRank {h N : ℕ} (U : Submodule F F[X])
    (S : Fin N → Fin h → F) (a : Fin N) : ℕ :=
  Module.finrank F (LinearMap.range (evalFibreMap U S a))

/-- Vandermonde identity: `fibreRank` equals the rank of evaluated quotient columns. -/
theorem fibreRank_eq_colEvalRank {h N : ℕ} (hh : 0 < h) (U : Submodule F F[X])
    (S : Fin N → Fin h → F) (z : Fin N → F) (a : Fin N)
    (hpow : ∀ j : Fin h, (S a j) ^ h = z a)
    (hinj : Function.Injective (S a)) :
    fibreRank U S a = Module.finrank F (LinearMap.range (colEvalMap hh U z a)) := by
  let V : Matrix (Fin h) (Fin h) F := Matrix.vandermonde (S a)
  have hcomp : evalFibreMap U S a = (Matrix.mulVecLin V).comp (colEvalMap hh U z a) := by
    ext f j
    simp only [evalFibreMap, LinearMap.coe_comp, Function.comp_apply, colEvalMap,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, V,
      Matrix.vandermonde_apply]
    exact eval_eq_sum_col_eval hh f.1 (hpow j)
  have hdet_ne : V.det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff).mpr hinj
  have hVinj : Function.Injective (Matrix.mulVecLin V) := by
    have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet_ne
    intro x y hxy
    have h := congr_arg V⁻¹.mulVec hxy
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul V hunit] using h
  unfold fibreRank
  rw [hcomp, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective (Matrix.mulVecLin V) hVinj _).finrank_eq.symm

/-- If a square matrix over a field has linearly independent rows, its determinant is a unit. -/
private lemma isUnit_det_of_li_rows {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (hli : LinearIndependent K M) : IsUnit M.det := by
  have hinj : Function.Injective (Matrix.mulVecLin Mᵀ) := by
    intro x y hxy
    have hsub : Mᵀ.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    have hdep : ∑ i : Fin m, (x - y) i • M i = 0 := by
      ext k
      have hk := congr_fun hsub k
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hk
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hli (x - y) hdep))
  have hsurj : Function.Surjective (Matrix.mulVecLin Mᵀ) :=
    LinearMap.injective_iff_surjective.mp hinj
  let eM : (Fin m → K) ≃ₗ[K] (Fin m → K) :=
    LinearEquiv.ofBijective (Matrix.mulVecLin Mᵀ) ⟨hinj, hsurj⟩
  let N : Matrix (Fin m) (Fin m) K := fun i j => eM.symm (Pi.single j 1) i
  have hmul : Mᵀ * N = 1 := by
    ext i j
    have h := congr_fun (eM.apply_symm_apply (Pi.single j 1)) i
    change ∑ k : Fin m, Mᵀ i k * eM.symm (Pi.single j 1) k =
      (Pi.single j (1 : K) : Fin m → K) i at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    convert h using 1
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdet1 : Mᵀ.det * N.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
  rw [Matrix.det_transpose] at hdet1
  exact isUnit_iff_exists_inv.mpr ⟨N.det, hdet1⟩

private lemma range_mulVecLin_eq_span_cols {K : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) :
    LinearMap.range M.mulVecLin =
      Submodule.span K (Set.range fun j : Fin n => fun i : Fin m => M i j) := by
  ext v; constructor
  · rintro ⟨x, rfl⟩
    have hx : M.mulVec x = ∑ j : Fin n, x j • (fun i : Fin m => M i j) := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    change M.mulVec x ∈ _
    rw [hx]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hv
    refine Submodule.span_induction (fun y hy => ?_) ⟨0, by simp⟩
      (fun y₁ y₂ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩)
      (fun c y _ ⟨x, hx⟩ => ⟨c • x, by rw [map_smul, hx]⟩) hv
    rcases hy with ⟨j, rfl⟩
    exact ⟨Pi.single j 1, by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩

/-- Every fibre rank satisfies `ρ_a ≤ R`, including bad fibres where a basis minor vanishes. -/
theorem fibreRank_le_ratRank {h N : ℕ} (hh : 0 < h) (U : Submodule F F[X])
    (S : Fin N → Fin h → F) (z : Fin N → F) (a : Fin N)
    (hpow : ∀ j : Fin h, (S a j) ^ h = z a)
    (hinj : Function.Injective (S a)) :
    fibreRank U S a ≤ ratRank U h := by
  classical
  rw [fibreRank_eq_colEvalRank hh U S z a hpow hinj]
  set R := ratRank U h
  by_contra hgt
  push Not at hgt
  have hcard : R + 1 ≤ Module.finrank F (LinearMap.range (colEvalMap hh U z a)) := hgt
  let b := Module.finBasis F (LinearMap.range (colEvalMap hh U z a))
  have hchoose : ∀ i : Fin (R + 1), ∃ u : U,
      colEvalMap hh U z a u = (b ⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩).1 := fun i =>
    (b ⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩).2
  choose u hu using hchoose
  let rowsF : Fin (R + 1) → (Fin h → F) := fun i => colEvalMap hh U z a (u i)
  have hli_rows : LinearIndependent F rowsF := by
    have hsub : LinearIndependent F
        (fun i : Fin (R + 1) => b ⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩) :=
      b.linearIndependent.comp (fun i : Fin (R + 1) => ⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩)
        (fun i j hij => Fin.ext (by simpa using congr_arg Fin.val hij))
    have hval := hsub.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    have heq_fn : rowsF = (Submodule.subtype _ ∘
        fun i : Fin (R + 1) => b ⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩) := by
      ext i j; exact congr_fun (hu i) j
    rw [heq_fn]; exact hval
  -- Find R + 1 columns making the (R+1)×(R+1) evaluated matrix nonsingular.
  let M_F : Matrix (Fin (R + 1)) (Fin h) F := fun i j => rowsF i j
  have hrank_MF : M_F.rank = R + 1 := by
    rw [← Matrix.rank_transpose]
    change Module.finrank F (LinearMap.range M_Fᵀ.mulVecLin) = R + 1
    rw [range_mulVecLin_eq_span_cols M_Fᵀ]
    have hrange_eq : (Set.range fun i : Fin (R + 1) => fun j : Fin h => M_Fᵀ j i) =
        Set.range rowsF := rfl
    rw [hrange_eq, finrank_span_eq_card hli_rows, Fintype.card_fin]
  let colVecs : Fin h → (Fin (R + 1) → F) := fun j i => M_F i j
  have hspan_col : Module.finrank F (Submodule.span F (Set.range colVecs)) = R + 1 := by
    rw [← range_mulVecLin_eq_span_cols M_F]; exact hrank_MF
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ :=
    exists_linearIndependent F (Set.range colVecs)
  haveI : Finite s := hli_s.finite
  letI : Fintype s := Fintype.ofFinite s
  have hs_fcard : Fintype.card s = R + 1 := by
    have h1 := finrank_span_eq_card hli_s
    rw [Subtype.range_coe, hspan_s, hspan_col] at h1
    exact h1.symm
  let e : Fin (R + 1) ≃ s := (Fintype.equivFinOfCardEq hs_fcard).symm
  have hpick : ∀ k : Fin (R + 1), ∃ j : Fin h, colVecs j = (e k).1 := fun k => hs_sub (e k).2
  choose cols hcols using hpick
  -- Form the (R+1)×(R+1) polynomial matrix.
  let M_P : Matrix (Fin (R + 1)) (Fin (R + 1)) F[X] := fun i k => col h (u i).1 (cols k)
  -- Over F, M_P evaluated at z a has linearly independent columns, hence nonzero det.
  let M_E : Matrix (Fin (R + 1)) (Fin (R + 1)) F := M_P.map (Polynomial.evalRingHom (z a))
  have hME_li : LinearIndependent F M_E.transpose := by
    have hcomp : M_E.transpose = fun k => (e k).1 := by
      ext k i
      exact congr_fun (hcols k) i
    rw [hcomp]
    exact hli_s.comp e e.injective
  have hdetE_ne : M_E.det ≠ 0 := by
    have hunit : IsUnit M_E.transpose.det := isUnit_det_of_li_rows M_E.transpose hME_li
    rw [Matrix.det_transpose] at hunit
    exact isUnit_iff_ne_zero.mp hunit
  -- Over RatFunc F, the rows of M_P lie in colRatSpan U h (dim R < R + 1), so det = 0.
  let M_K : Matrix (Fin (R + 1)) (Fin (R + 1)) (RatFunc F) :=
    M_P.map (algebraMap F[X] (RatFunc F))
  have hrow_dep : ¬ LinearIndependent (RatFunc F) (fun i : Fin (R + 1) =>
      (⟨colRat h (u i).1, colRat_mem_colRatSpan (u i).2⟩ : colRatSpan U h)) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact absurd hle (Nat.not_succ_le_self R)
  rw [Fintype.not_linearIndependent_iff] at hrow_dep
  obtain ⟨g, hgsum, i0, hi0⟩ := hrow_dep
  have hvec_zero : M_Kᵀ.mulVec g = 0 := by
    ext k
    have hv := congr_fun (congr_arg Subtype.val hgsum) (cols k)
    rw [Submodule.coe_sum] at hv
    simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      ZeroMemClass.coe_zero, Pi.zero_apply] at hv
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_K, M_P, Pi.zero_apply]
    convert hv using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change algebraMap F[X] (RatFunc F) (col h (u i).1 (cols k)) * g i =
      g i * algebraMap F[X] (RatFunc F) (col h (u i).1 (cols k))
    exact mul_comm _ _
  have hdetK_zero : M_K.det = 0 := by
    by_contra hne
    have hunit : IsUnit M_Kᵀ.det := by
      rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hne
    have hg0 : g = 0 := by
      have h := congr_arg M_Kᵀ⁻¹.mulVec hvec_zero
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_Kᵀ hunit] using h
    exact hi0 (congr_fun hg0 i0)
  have hdetP_zero : M_P.det = 0 := by
    apply RatFunc.algebraMap_injective F
    rw [map_zero]
    have hmap : ((algebraMap F[X] (RatFunc F)).mapMatrix M_P).det = M_K.det := rfl
    rw [← hdetK_zero, ← hmap, RingHom.map_det]
  have hdetE_zero : M_E.det = 0 := by
    have h1 := RingHom.map_det (Polynomial.evalRingHom (z a)) M_P
    rw [hdetP_zero, map_zero] at h1
    exact h1.symm
  exact hdetE_ne hdetE_zero

/-- The subspace of polynomials in `F[X]` of degree strictly less than `d`. -/
noncomputable def polyLT (F : Type*) [Field F] (d : ℕ) : Submodule F F[X] where
  carrier := {p | p = 0 ∨ p.natDegree < d}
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

private noncomputable def polyLTEquiv (F : Type*) [Field F] (d : ℕ) :
    (Fin d → F) ≃ₗ[F] polyLT F d where
  toFun c :=
    ⟨∑ j : Fin d, Polynomial.monomial j.1 (c j), by
      by_cases hd : d = 0
      · subst hd; left; simp
      · right
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨Nat.pos_of_ne_zero hd, fun j _ => ?_⟩
        exact lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) j.2⟩
  invFun p j := p.1.coeff j.1
  left_inv c := by
    ext j
    have hsum : (∑ x : Fin d, Polynomial.monomial x.1 (c x)).coeff j.1 =
        ∑ x : Fin d, (Polynomial.monomial x.1 (c x)).coeff j.1 :=
      map_sum (Polynomial.lcoeff F j.1) _ _
    change (∑ x : Fin d, Polynomial.monomial x.1 (c x)).coeff j.1 = c j
    rw [hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [show b.1 ≠ j.1 from fun h => hb (Fin.ext h)]
    · intro hn; exact absurd (Finset.mem_univ j) hn
  right_inv p := by
    ext k
    have hsum : (∑ x : Fin d, Polynomial.monomial x.1 (p.1.coeff x.1)).coeff k =
        ∑ x : Fin d, (Polynomial.monomial x.1 (p.1.coeff x.1)).coeff k :=
      map_sum (Polynomial.lcoeff F k) _ _
    change (∑ x : Fin d, Polynomial.monomial x.1 (p.1.coeff x.1)).coeff k = p.1.coeff k
    rw [hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hk : k < d
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ k from fun h => hb (Fin.ext h)]
      · intro hn; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin d)) hn
    · rw [Finset.sum_eq_zero]
      · rcases p.2 with h0 | hlt
        · simp [h0]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro b _; simp [show b.1 ≠ k by omega]
  map_add' c₁ c₂ := by
    ext; simp [Finset.sum_add_distrib, map_add]
  map_smul' r c := by
    ext n
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      Finset.smul_sum, Polynomial.smul_eq_C_mul]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_assoc]

lemma finrank_polyLT (d : ℕ) : Module.finrank F (polyLT F d) = d := by
  rw [← (polyLTEquiv F d).finrank_eq, Module.finrank_fin_fun]

instance instModuleFinitePolyLT (d : ℕ) : Module.Finite F (polyLT F d) :=
  Module.Finite.equiv (polyLTEquiv F d)

/-- **Specialization inequality (1)** from `fibre-difference-rank.md`:
for `U ≤ F[X]` with all elements of degree `< d * h` on `N` distinct full size-`h`
fibres of `X ^ h`, writing `r = finrank F U` and `R = ratRank U h`:
`R ≤ r` and `r + ∑ a, (R - fibreRank U S a) ≤ d * R`. -/
theorem specialization_inequality {h d N : ℕ} (hh : 0 < h) (hd : 0 < d)
    (U : Submodule F F[X]) [FiniteDimensional F U]
    (hdeg : ∀ f ∈ U, f.natDegree < d * h)
    (S : Fin N → Fin h → F) (z : Fin N → F)
    (hz_inj : Function.Injective z)
    (hpow : ∀ a j, (S a j) ^ h = z a)
    (hS_inj : ∀ a, Function.Injective (S a)) :
    ratRank U h ≤ Module.finrank F U ∧
    Module.finrank F U + ∑ a : Fin N, (ratRank U h - fibreRank U S a) ≤ d * ratRank U h := by
  refine ⟨ratRank_le_finrank hh, ?_⟩
  set R := ratRank U h
  by_cases hR0 : R = 0
  · have hU0 : Module.finrank F U = 0 := by
      have hbot : U = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro f hf
        apply eq_zero_of_col_eq_zero hh
        intro j
        have hmem : colRat h f ∈ colRatSpan U h := colRat_mem_colRatSpan hf
        have hsp0 : colRatSpan U h = ⊥ :=
          Submodule.finrank_eq_zero.mp hR0
        rw [hsp0, Submodule.mem_bot] at hmem
        apply RatFunc.algebraMap_injective F
        simpa [colRat] using congr_fun hmem j
      rw [hbot, finrank_bot]
    simp [hR0, hU0]
  have hR_pos : 0 < R := Nat.pos_of_ne_zero hR0
  classical
  -- Choose R elements u : Fin R → U whose quotient columns form a RatFunc F-basis of colRatSpan.
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ :=
    exists_linearIndependent (RatFunc F) (colRat h '' (U : Set F[X]))
  haveI : Finite s := hli_s.finite
  letI : Fintype s := Fintype.ofFinite s
  have hs_fcard : Fintype.card s = R := by
    have h1 := finrank_span_eq_card hli_s
    rw [Subtype.range_coe, hspan_s] at h1
    exact h1.symm
  let es : Fin R ≃ s := (Fintype.equivFinOfCardEq hs_fcard).symm
  have hpick_u : ∀ k : Fin R, ∃ u : U, colRat h u.1 = (es k).1 := fun k => by
    obtain ⟨f, hf, heq⟩ := hs_sub (es k).2
    exact ⟨⟨f, hf⟩, heq⟩
  choose u hu using hpick_u
  have hli_u : LinearIndependent (RatFunc F) (fun k : Fin R => colRat h (u k).1) := by
    have h1 := hli_s.comp es es.injective
    have heq_fn : (fun k : Fin R => colRat h (u k).1) = (Subtype.val ∘ es) := by
      ext k j; exact congr_fun (hu k) j
    rw [heq_fn]; exact h1
  have hspan_u : Submodule.span (RatFunc F) (Set.range (fun k : Fin R => colRat h (u k).1)) =
      colRatSpan U h := by
    have hrange : Set.range (fun k : Fin R => colRat h (u k).1) = s := by
      ext x; constructor
      · rintro ⟨k, rfl⟩
        show colRat h (u k).1 ∈ s
        rw [hu k]; exact (es k).2
      · intro hx; exact ⟨es.symm ⟨x, hx⟩, by simp [hu]⟩
    rw [hrange, hspan_s]; rfl
  -- Choose R rows so the R×R matrix B i k = col h (u k) (rows i) is invertible over RatFunc F.
  let A_K : Matrix (Fin h) (Fin R) (RatFunc F) := fun j k => colRat h (u k).1 j
  have hrank_AK : A_K.rank = R := by
    change Module.finrank (RatFunc F) (LinearMap.range A_K.mulVecLin) = R
    rw [range_mulVecLin_eq_span_cols A_K]
    have hrange_eq : (Set.range fun k : Fin R => fun j : Fin h => A_K j k) =
        Set.range (fun k : Fin R => colRat h (u k).1) := rfl
    rw [hrange_eq, finrank_span_eq_card hli_u, Fintype.card_fin]
  have hrank_AKt : A_Kᵀ.rank = R := by rw [Matrix.rank_transpose, hrank_AK]
  let rowVecs : Fin h → (Fin R → RatFunc F) := fun j k => A_K j k
  obtain ⟨t, ht_sub, hspan_t, hli_t⟩ :=
    exists_linearIndependent (RatFunc F) (Set.range rowVecs)
  haveI : Finite t := hli_t.finite
  letI : Fintype t := Fintype.ofFinite t
  have ht_fcard : Fintype.card t = R := by
    have h1 := finrank_span_eq_card hli_t
    have hrow_eq : Set.range rowVecs = Set.range (fun j : Fin h => fun i : Fin R => A_Kᵀ i j) := rfl
    rw [Subtype.range_coe, hspan_t, hrow_eq, ← range_mulVecLin_eq_span_cols A_Kᵀ] at h1
    exact h1.symm.trans hrank_AKt
  let et : Fin R ≃ t := (Fintype.equivFinOfCardEq ht_fcard).symm
  have hpick_r : ∀ i : Fin R, ∃ j : Fin h, rowVecs j = (et i).1 := fun i => ht_sub (et i).2
  choose rows hrows using hpick_r
  let B : Matrix (Fin R) (Fin R) F[X] := fun i k => col h (u k).1 (rows i)
  let B_K : Matrix (Fin R) (Fin R) (RatFunc F) := B.map (algebraMap F[X] (RatFunc F))
  have hBK_li : LinearIndependent (RatFunc F) B_K := by
    have : B_K = fun i => (et i).1 := by
      ext i k
      exact congr_fun (hrows i) k
    rw [this]
    exact hli_t.comp et et.injective
  have hBK_unit : IsUnit B_K.det := isUnit_det_of_li_rows B_K hBK_li
  -- Projection π : U →ₗ[F] (Fin R → polyLT F d).
  let π : U →ₗ[F] (Fin R → polyLT F d) :=
    { toFun := fun f i => ⟨col h f.1 (rows i),
        Or.inr (natDegree_col_lt hh hd (hdeg f.1 f.2) (rows i))⟩
      map_add' := fun f g => by ext i; simp [col_add hh]
      map_smul' := fun c f => by ext i; simp [col_smul hh] }
  -- π is injective on U because row projection is injective on colRatSpan U h.
  have hπ_inj : Function.Injective π := by
    intro f g hfg
    have hsub : π (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    have hmem : colRat h (f - g).1 ∈ colRatSpan U h := colRat_mem_colRatSpan (f - g).2
    rw [← hspan_u] at hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (RatFunc F)).mp hmem
    have hmul0 : B_K.mulVec c = 0 := by
      ext i
      have hci := congr_fun hc (rows i)
      simp only [Matrix.mulVec, dotProduct, B_K, B]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colRat] at hci
      have h0 : (col h (f - g).1 (rows i)) = 0 := by
        have := congr_fun (congr_arg (fun x => fun j => (x j).1) hsub) i
        simpa [π] using this
      rw [h0, map_zero] at hci
      convert hci using 1
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hc0 : c = 0 := by
      have h := congr_arg B_K⁻¹.mulVec hmul0
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B_K hBK_unit] using h
    rw [hc0] at hc
    have hf0 : (f - g).1 = 0 := by
      apply eq_zero_of_col_eq_zero hh
      intro j
      apply RatFunc.algebraMap_injective F
      have := congr_fun hc j
      simpa [colRat] using this.symm
    exact Subtype.ext (sub_eq_zero.mp hf0)
  -- Projected evaluation subspaces W a ≤ Fin R → F.
  let projEval (a : Fin N) : (Fin h → F) →ₗ[F] (Fin R → F) :=
    { toFun := fun v i => v (rows i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W (a : Fin N) : Submodule F (Fin R → F) :=
    LinearMap.range ((projEval a).comp (colEvalMap hh U z a))
  have hW_le : ∀ a : Fin N, Module.finrank F (W a) ≤ fibreRank U S a := by
    intro a
    rw [fibreRank_eq_colEvalRank hh U S z a (hpow a) (hS_inj a)]
    change Module.finrank F (LinearMap.range ((projEval a).comp (colEvalMap hh U z a))) ≤ _
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le (projEval a) _
  -- Quotient evaluation map Φ : (Fin R → polyLT F d) →ₗ[F] (∀ a, (Fin R → F) ⧸ W a).
  let Φ : (Fin R → polyLT F d) →ₗ[F] (∀ a : Fin N, (Fin R → F) ⧸ W a) :=
    { toFun := fun v a => Submodule.Quotient.mk (fun i => (v i).1.eval (z a))
      map_add' := fun v w => by
        ext a; simp [← Submodule.Quotient.mk_add, Pi.add_def]
      map_smul' := fun c v => by
        ext a; simp [← Submodule.Quotient.mk_smul, Pi.smul_def] }
  -- π(U) ⊆ ker Φ.
  have hrange_le_ker : LinearMap.range π ≤ LinearMap.ker Φ := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    ext a
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨f, rfl⟩
  -- Φ is surjective via Lagrange interpolation + Euclidean division of B_K⁻¹ * v.
  have hΦ_surj : Function.Surjective Φ := by
    intro t
    have hlift : ∀ a : Fin N, ∃ y : Fin R → F, Submodule.Quotient.mk y = t a := fun a =>
      Submodule.Quotient.mk_surjective (W a) (t a)
    choose y hy using hlift
    let v : Fin R → F[X] := fun i =>
      Lagrange.interpolate Finset.univ z (fun a => y a i)
    have hv_eval : ∀ (a : Fin N) (i : Fin R), (v i).eval (z a) = y a i := fun a i =>
      Lagrange.eval_interpolate_at_node (r := fun a => y a i)
        hz_inj.injOn (Finset.mem_univ a)
    let v_K : Fin R → RatFunc F := fun i => algebraMap F[X] (RatFunc F) (v i)
    let w : Fin R → RatFunc F := B_K⁻¹.mulVec v_K
    let m : Fin R → F[X] := fun k => (w k).num / (w k).denom
    let s_rem : Fin R → F[X] := fun k => (w k).num % (w k).denom
    let r_poly : Fin R → F[X] := fun i => v i - ∑ k : Fin R, B i k * m k
    have hr_deg : ∀ i : Fin R, r_poly i = 0 ∨ (r_poly i).natDegree < d := by
      intro i
      by_cases hzero : r_poly i = 0
      · exact Or.inl hzero
      right
      let Q : F[X] := ∏ k : Fin R, (w k).denom
      have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => RatFunc.denom_ne_zero (w k)
      have hQ_r_eq : Q * r_poly i =
          ∑ k : Fin R, B i k * s_rem k * ∏ k' ∈ Finset.univ.erase k, (w k').denom := by
        apply RatFunc.algebraMap_injective F
        have h1 : B_K.mulVec w = v_K := by
          simp [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B_K hBK_unit]
        have h2 : algebraMap F[X] (RatFunc F) (r_poly i) =
            ∑ k : Fin R, B_K i k * (algebraMap F[X] (RatFunc F) (s_rem k) /
              algebraMap F[X] (RatFunc F) (w k).denom) := by
          dsimp only [r_poly]
          rw [map_sub, map_sum]
          have hv_eq : algebraMap F[X] (RatFunc F) (v i) =
              ∑ k : Fin R, B_K i k * w k := (congr_fun h1 i).symm
          rw [hv_eq, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul]
          have hBK_eq : algebraMap F[X] (RatFunc F) (B i k) = B_K i k := rfl
          rw [hBK_eq, ← mul_sub]
          congr 1
          have hden_ne : algebraMap F[X] (RatFunc F) (w k).denom ≠ 0 :=
            RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (w k))
          have hwk_eq : algebraMap F[X] (RatFunc F) (w k).num /
              algebraMap F[X] (RatFunc F) (w k).denom = w k := RatFunc.num_div_denom (w k)
          have hdiv_mod : (w k).denom * m k + s_rem k = (w k).num :=
            EuclideanDomain.div_add_mod (w k).num (w k).denom
          conv_lhs => rw [← hwk_eq, ← hdiv_mod]
          rw [map_add, map_mul]
          field_simp [hden_ne]
          ring
        rw [map_mul, h2, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hQ_split : Q = (w k).denom * ∏ k' ∈ Finset.univ.erase k, (w k').denom :=
          (Finset.mul_prod_erase Finset.univ (fun k' => (w k').denom) (Finset.mem_univ k)).symm
        have hden_ne : algebraMap F[X] (RatFunc F) (w k).denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (w k))
        rw [hQ_split, map_mul, map_mul, map_mul]
        have hBK_eq : B_K i k = algebraMap F[X] (RatFunc F) (B i k) := rfl
        rw [hBK_eq]
        field_simp [hden_ne]
      have hsum_lt : (Q * r_poly i).natDegree < d + Q.natDegree := by
        rw [hQ_r_eq]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun k _ => ?_⟩
        change (B i k * s_rem k * ∏ k' ∈ Finset.univ.erase k, (w k').denom).natDegree <
          d + Q.natDegree
        by_cases hsk : s_rem k = 0
        · simp [hsk]; omega
        by_cases hBik : B i k = 0
        · simp [hBik]; omega
        have hprod_ne : ∏ k' ∈ Finset.univ.erase k, (w k').denom ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k' _ => RatFunc.denom_ne_zero (w k')
        have hB_lt : (B i k).natDegree < d :=
          natDegree_col_lt hh hd (hdeg (u k).1 (u k).2) (rows i)
        have hrem_lt : (s_rem k).natDegree < (w k).denom.natDegree := by
          have hdeg_lt := EuclideanDomain.mod_lt (w k).num (RatFunc.denom_ne_zero (w k))
          exact Polynomial.natDegree_lt_natDegree hsk hdeg_lt
        have hQ_deg : Q.natDegree = (w k).denom.natDegree +
            (∏ k' ∈ Finset.univ.erase k, (w k').denom).natDegree := by
          have hQ_split : Q = (w k).denom * ∏ k' ∈ Finset.univ.erase k, (w k').denom :=
            (Finset.mul_prod_erase Finset.univ (fun k' => (w k').denom) (Finset.mem_univ k)).symm
          rw [hQ_split, Polynomial.natDegree_mul (RatFunc.denom_ne_zero (w k)) hprod_ne]
        rw [Polynomial.natDegree_mul (mul_ne_zero hBik hsk) hprod_ne,
          Polynomial.natDegree_mul hBik hsk]
        omega
      rw [Polynomial.natDegree_mul hQ_ne hzero] at hsum_lt
      omega
    refine ⟨fun i => ⟨r_poly i, hr_deg i⟩, ?_⟩
    ext a
    rw [← hy a]
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    symm
    rw [Submodule.Quotient.eq]
    have hdiff : y a - (fun i => (r_poly i).eval (z a)) =
        ∑ k : Fin R, (m k).eval (z a) •
          ((projEval a).comp (colEvalMap hh U z a)) (u k) := by
      ext i
      simp only [Pi.sub_apply, r_poly, Polynomial.eval_sub,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.coe_comp, Function.comp_apply, projEval, colEvalMap,
        LinearMap.coe_mk, AddHom.coe_mk, B, hv_eval a i]
      rw [Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, sub_sub_cancel]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hdiff]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ⟨u k, rfl⟩
  -- Apply rank-nullity to Φ.
  have hrn : Module.finrank F (LinearMap.range Φ) + Module.finrank F (LinearMap.ker Φ) =
      Module.finrank F (Fin R → polyLT F d) :=
    LinearMap.finrank_range_add_finrank_ker Φ
  have hdom : Module.finrank F (Fin R → polyLT F d) = d * R := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_polyLT, mul_comm]
  have hcod : Module.finrank F (LinearMap.range Φ) = ∑ a : Fin N, (R - Module.finrank F (W a)) := by
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hq := Submodule.finrank_quotient_add_finrank (W a)
    rw [Module.finrank_fin_fun] at hq
    omega
  have hU_le_ker : Module.finrank F U ≤ Module.finrank F (LinearMap.ker Φ) := by
    have h1 : Module.finrank F U = Module.finrank F (LinearMap.range π) :=
      (LinearMap.finrank_range_of_inj hπ_inj).symm
    exact h1.trans_le (Submodule.finrank_mono hrange_le_ker)
  have hsum_le : ∑ a : Fin N, (R - fibreRank U S a) ≤
      ∑ a : Fin N, (R - Module.finrank F (W a)) :=
    Finset.sum_le_sum fun a _ => Nat.sub_le_sub_left (hW_le a) R
  omega

end RationalRankAndFibreRank

section UniformChecks

variable {F : Type*} [Field F]

/-- **Uniform-checks corollary** from `fibre-difference-rank.md`:
if `L` has at least `2` distinct degree-`< d * h` polynomials with `≥ A` agreements on
`N` full size-`h` fibres of `X ^ h`, and at least `q ≥ d` fibres have `fibreRank ≤ b`,
then there is `R` with `1 ≤ R ≤ min h (q * b / (q - d + 1))` such that
`(L.card : ℚ) ≤ PR n A D h R (d * R - q * (R - min R b))`. -/
theorem card_le_PR_of_many_low_rank_fibres [DecidableEq F] {n A D h d N q b : ℕ}
    (hh : 0 < h) (hd : 0 < d) (hDA : D < A) (hAn : A ≤ n) (hDk : D < d * h)
    (hqd : d ≤ q) (_hb : 0 < b)
    (α : Fin n ↪ F) (w : Fin n → F) (L : Finset F[X])
    (hdeg : ∀ f ∈ L, f.natDegree ≤ D)
    (hhits : ∀ f ∈ L, A ≤ (Finset.univ.filter fun i : Fin n => f.eval (α i) = w i).card)
    (hcard : 2 ≤ L.card)
    (S : Fin N → Fin h → F) (z : Fin N → F)
    (hz_inj : Function.Injective z)
    (hpow : ∀ a j, (S a j) ^ h = z a)
    (hS_inj : ∀ a, Function.Injective (S a))
    (hlow : q ≤ (Finset.univ.filter fun a : Fin N => fibreRank (diffSpan L) S a ≤ b).card) :
    ∃ R : ℕ, 1 ≤ R ∧ R ≤ min h (q * b / (q - d + 1)) ∧
      (L.card : ℚ) ≤ PR n A D h R (d * R - q * (R - min R b)) := by
  let U := diffSpan L
  have hU_deg : ∀ f ∈ U, f.natDegree < d * h := by
    intro f hf
    have hle : f.natDegree ≤ D := by
      refine Submodule.span_induction
        (fun p hp => ?_) (by simp)
        (fun x y _ _ hx hy => le_trans (Polynomial.natDegree_add_le x y) (max_le hx hy))
        (fun c x _ hx => by
          by_cases hc : c = 0
          · simp [hc]
          · simpa [Polynomial.natDegree_smul _ hc] using hx) hf
      rcases hp with ⟨p1, hp1, p2, hp2, rfl⟩
      exact le_trans (Polynomial.natDegree_sub_le p1 p2) (max_le (hdeg p1 hp1) (hdeg p2 hp2))
    exact lt_of_le_of_lt hle hDk
  haveI : FiniteDimensional F U := by
    have hle : U ≤ polyLT F (D + 1) := by
      intro f hf
      right
      have := hU_deg f hf
      -- Use tighter bound D + 1 directly:
      have hD : f.natDegree ≤ D := by
        refine Submodule.span_induction
          (fun p hp => ?_) (by simp)
          (fun x y _ _ hx hy => le_trans (Polynomial.natDegree_add_le x y) (max_le hx hy))
          (fun c x _ hx => by
            by_cases hc : c = 0
            · simp [hc]
            · simpa [Polynomial.natDegree_smul _ hc] using hx) hf
        rcases hp with ⟨p1, hp1, p2, hp2, rfl⟩
        exact le_trans (Polynomial.natDegree_sub_le p1 p2) (max_le (hdeg p1 hp1) (hdeg p2 hp2))
      omega
    have : FiniteDimensional F (polyLT F (D + 1)) := inferInstance
    exact Submodule.finiteDimensional_of_le hle
  set R := ratRank U h
  set r := Module.finrank F U
  have ⟨hRr, hspec⟩ := specialization_inequality hh hd U hU_deg S z hz_inj hpow hS_inj
  have hr_pos : 0 < r := by
    obtain ⟨f, hf, g, hg, hfg⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
    have hmem : f - g ∈ U := sub_mem_diffSpan hf hg
    have hne : (⟨f - g, hmem⟩ : U) ≠ 0 := fun hz =>
      hfg (sub_eq_zero.mp (congr_arg Subtype.val hz))
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨f - g, hmem⟩, 0, hne⟩⟩
  have hR_pos : 1 ≤ R := by
    by_contra h0
    have hR0 : ratRank U h = 0 := by omega
    rw [hR0, mul_zero] at hspec
    omega
  have hR_le_h : R ≤ h := ratRank_le_h U h
  -- Lower bound ∑ a, (R - fibreRank U S a) ≥ q * (R - min R b).
  let Qset := Finset.univ.filter fun a : Fin N => fibreRank U S a ≤ b
  have hsum_low : q * (R - min R b) ≤ ∑ a : Fin N, (R - fibreRank U S a) := by
    calc q * (R - min R b)
        ≤ Qset.card * (R - min R b) := Nat.mul_le_mul_right _ hlow
      _ = ∑ _a ∈ Qset, (R - min R b) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ Qset, (R - fibreRank U S a) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hfa : fibreRank U S a ≤ b := (Finset.mem_filter.mp ha).2
          have hfr : fibreRank U S a ≤ R := fibreRank_le_ratRank hh U S z a (hpow a) (hS_inj a)
          exact Nat.sub_le_sub_left (le_min hfr hfa) R
      _ ≤ ∑ a : Fin N, (R - fibreRank U S a) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hspec_q : r + q * (R - min R b) ≤ d * R := (Nat.add_le_add_left hsum_low r).trans hspec
  have hR_cap : R ≤ q * b / (q - d + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < q - d + 1)]
    by_cases hRb : R ≤ b
    · have : R * (q - d + 1) ≤ b * (q - d + 1) := Nat.mul_le_mul_right _ hRb
      -- Wait: if R ≤ b then R * (q - d + 1) ≤ b * q directly since d ≥ 1!
      have : q - d + 1 ≤ q := by omega
      calc R * (q - d + 1) ≤ b * q := Nat.mul_le_mul hRb this
        _ = q * b := mul_comm b q
    · push Not at hRb
      have hmin : min R b = b := Nat.min_eq_right (le_of_lt hRb)
      rw [hmin] at hspec_q
      have : R * (q - d + 1) ≤ q * b := by
        zify [show d ≤ q by omega, show b ≤ R by omega] at hspec_q hRr ⊢
        nlinarith
      exact this
  have hr_le : r ≤ d * R - q * (R - min R b) := by omega
  have hrat : HasRatRankLE U h R := hasRatRankLE_of_ratRank_le hh (le_refl R)
  have hcard_le : (L.card : ℚ) ≤ PR n A D h R (d * R - q * (R - min R b)) :=
    card_le_PR_of_le_dim hh hR_pos hDA hAn α w (d * R - q * (R - min R b)) L hdeg hhits hrat hr_le
  exact ⟨R, hR_pos, le_min hR_le_h hR_cap, hcard_le⟩

end UniformChecks

section ExactWitnesses

/-- Pure-`Prop` scaled check for `PR n A D h R r < B`, fast under `norm_num`. -/
def checkPRProp (n A D h R B : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, num, den => num < B * den
  | j + 1, num, den =>
    let t := h * (j / R)
    checkPRProp n A D h R B j (num * (n - D + t)) (den * (A - D + t))

private lemma checkPRProp_sound {n A D h R B : ℕ} (hDA : D < A) (j num den : ℕ) (hden : 0 < den) :
    checkPRProp n A D h R B j num den →
    (num : ℚ) * (∏ k ∈ Finset.range j,
      (((n - D + h * (k / R) : ℕ) : ℚ) / ((A - D + h * (k / R) : ℕ) : ℚ))) <
      (B : ℚ) * (den : ℚ) := by
  induction j generalizing num den with
  | zero =>
    intro hgo
    simp only [checkPRProp] at hgo
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    exact_mod_cast hgo
  | succ j' ih =>
    intro hgo
    simp only [checkPRProp] at hgo
    have hpos : 0 < A - D + h * (j' / R) := by omega
    have hden' : 0 < den * (A - D + h * (j' / R)) := Nat.mul_pos hden hpos
    have hih := ih (num * (n - D + h * (j' / R))) (den * (A - D + h * (j' / R))) hden' hgo
    rw [Finset.prod_range_succ]
    have hlhs : (num : ℚ) * ((∏ k ∈ Finset.range j',
        (((n - D + h * (k / R) : ℕ) : ℚ) / ((A - D + h * (k / R) : ℕ) : ℚ))) *
        (((n - D + h * (j' / R) : ℕ) : ℚ) / ((A - D + h * (j' / R) : ℕ) : ℚ))) =
        ((num * (n - D + h * (j' / R)) : ℕ) : ℚ) * (∏ k ∈ Finset.range j',
          (((n - D + h * (k / R) : ℕ) : ℚ) / ((A - D + h * (k / R) : ℕ) : ℚ))) /
        ((A - D + h * (j' / R) : ℕ) : ℚ) := by
      push_cast; ring
    rw [hlhs, div_lt_iff₀ (by exact_mod_cast hpos)]
    calc ((num * (n - D + h * (j' / R)) : ℕ) : ℚ) * (∏ k ∈ Finset.range j',
            (((n - D + h * (k / R) : ℕ) : ℚ) / ((A - D + h * (k / R) : ℕ) : ℚ)))
        < (B : ℚ) * ((den * (A - D + h * (j' / R)) : ℕ) : ℚ) := hih
      _ = (B : ℚ) * (den : ℚ) * ((A - D + h * (j' / R) : ℕ) : ℚ) := by push_cast; ring

theorem PR_lt_of_checkPRProp {n A D h R r B : ℕ} (hDA : D < A) (hAn : A ≤ n)
    (hok : checkPRProp n A D h R B r 1 1) :
    PR n A D h R r < (B : ℚ) := by
  have hgo := checkPRProp_sound hDA r 1 1 Nat.one_pos hok
  have heq : PR n A D h R r = ∏ k ∈ Finset.range r,
      (((n - D + h * (k / R) : ℕ) : ℚ) / ((A - D + h * (k / R) : ℕ) : ℚ)) := by
    unfold PR
    refine Finset.prod_congr rfl fun k _ => ?_
    have hD_le_n : D ≤ n := by omega
    have hD_le_A : D ≤ A := by omega
    simp [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hD_le_n, Nat.cast_sub hD_le_A]
  simpa [heq] using hgo

/-- BLS list budget `⌊P_BLS / 2^128⌋`. -/
def B_BLS : ℕ := 154095187621958656428822154526901524485

/-- Exact BLS headline bound (`N = 128, h = 2^23, D = 2^29 - 1, A = 549453955, q = 85, b = 1`):
for all `1 ≤ R ≤ 3`, `⌊PR⌋ ≤ 146016723499094069932801591671397588091 < B_BLS`. -/
theorem bls_q85_bound (R : ℕ) (hR1 : 1 ≤ R) (hR3 : R ≤ 3) :
    PR (2 ^ 30) 549453955 (2 ^ 29 - 1) (2 ^ 23) R (64 * R - 85 * (R - 1)) <
      (146016723499094069932801591671397588092 : ℚ) := by
  have hcase : R = 1 ∨ R = 2 ∨ R = 3 := by omega
  rcases hcase with rfl | rfl | rfl
  · exact PR_lt_of_checkPRProp (by norm_num) (by norm_num)
      (by simp only [checkPRProp]; norm_num)
  · exact PR_lt_of_checkPRProp (by norm_num) (by norm_num)
      (by simp only [checkPRProp]; norm_num)
  · exact PR_lt_of_checkPRProp (by norm_num) (by norm_num)
      (by simp only [checkPRProp]; norm_num)

/-- **End-to-end headline theorem of `fibre-difference-rank.md`:**
At half rate (`k = 2^29, D = 2^29 - 1`) and `A = 549453955` agreements on `n = 2^30`
distinct sites partitioned into `128` full size-`2^23` fibres of `X^{2^23}`, every list
with `B_BLS < L.card` has difference rank at least `2` on **at least 44 of the 128 fibres**. -/
theorem bls_over_budget_has_44_high_rank_fibres {F : Type*} [Field F] [DecidableEq F]
    (α : Fin (2 ^ 30) ↪ F) (w : Fin (2 ^ 30) → F) (L : Finset F[X])
    (hdeg : ∀ f ∈ L, f.natDegree ≤ 2 ^ 29 - 1)
    (hhits : ∀ f ∈ L, 549453955 ≤
      (Finset.univ.filter fun i : Fin (2 ^ 30) => f.eval (α i) = w i).card)
    (S : Fin 128 → Fin (2 ^ 23) → F) (z : Fin 128 → F)
    (hz_inj : Function.Injective z)
    (hpow : ∀ a j, (S a j) ^ (2 ^ 23) = z a)
    (hS_inj : ∀ a, Function.Injective (S a))
    (hover : B_BLS < L.card) :
    44 ≤ (Finset.univ.filter fun a : Fin 128 => 2 ≤ fibreRank (diffSpan L) S a).card := by
  by_contra hlt
  push Not at hlt
  let lowSet := Finset.univ.filter fun a : Fin 128 => fibreRank (diffSpan L) S a ≤ 1
  let hiSet := Finset.univ.filter fun a : Fin 128 => 2 ≤ fibreRank (diffSpan L) S a
  have hhi : hiSet.card < 44 := hlt
  have hpart : lowSet.card + hiSet.card = 128 := by
    have hcomp : lowSet = hiSetᶜ := by
      ext a; simp only [lowSet, hiSet, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
        true_and]; omega
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ hiSet
    rw [Fintype.card_fin] at this
    omega
  have hlow : 85 ≤ lowSet.card := by omega
  have h2 : 2 ≤ L.card := by unfold B_BLS at hover; omega
  obtain ⟨R, hR1, hR_cap, hbound⟩ := card_le_PR_of_many_low_rank_fibres
    (n := 2 ^ 30) (A := 549453955) (D := 2 ^ 29 - 1) (h := 2 ^ 23) (d := 64)
    (N := 128) (q := 85) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) α w L hdeg hhits h2 S z hz_inj hpow hS_inj hlow
  have hR3 : R ≤ 3 := le_trans hR_cap (by norm_num)
  rw [Nat.min_eq_right hR1] at hbound
  have hpr := bls_q85_bound R hR1 hR3
  have hltQ : (L.card : ℚ) < (B_BLS : ℚ) := by
    have := lt_of_le_of_lt hbound hpr
    refine lt_of_lt_of_le this ?_
    unfold B_BLS; norm_num
  have hle : L.card < B_BLS := by exact_mod_cast hltQ
  omega

/-- Row 1 of the uniform-checks table: rate `1/2`, `A = 549453858`, `N = 64`, `q = 33`, `b = 1`. -/
theorem table_rate2_N64_q33_max :
    PR (2 ^ 30) 549453858 (2 ^ 29 - 1) (2 ^ 24) 8 25 <
      (894760385091186704673222244366595 : ℚ) :=
  PR_lt_of_checkPRProp (by norm_num) (by norm_num)
    (by simp only [checkPRProp]; norm_num)

/-- Row 2 of the uniform-checks table: rate `1/2`, `A = 549453858`, `N = 128`, `q = 85`, `b = 1`. -/
theorem table_rate2_N128_q85_max :
    PR (2 ^ 30) 549453858 (2 ^ 29 - 1) (2 ^ 23) 2 43 <
      (146027113999708403420080665188637295384 : ℚ) :=
  PR_lt_of_checkPRProp (by norm_num) (by norm_num)
    (by simp only [checkPRProp]; norm_num)

/-- Row 3 of the uniform-checks table: rate `1/4`, `A = 278921216`, `N = 128`, `q = 34`, `b = 1`. -/
theorem table_rate4_N128_q34_max :
    PR (2 ^ 30) 278921216 (2 ^ 28 - 1) (2 ^ 23) 4 26 <
      (51976826649836919177417349726392490426 : ℚ) :=
  PR_lt_of_checkPRProp (by norm_num) (by norm_num)
    (by simp only [checkPRProp]; norm_num)

/-- Row 4 of the uniform-checks table: rate `1/8`, `A = 142606336`, `N = 128`, `q = 16`, `b = 1`. -/
theorem table_rate8_N128_q16_max :
    PR (2 ^ 30) 142606336 (2 ^ 27 - 1) (2 ^ 23) 16 16 <
      (613038206198156621094177354701414 : ℚ) :=
  PR_lt_of_checkPRProp (by norm_num) (by norm_num)
    (by simp only [checkPRProp]; norm_num)

/-- Row 5 of the uniform-checks table: rate `1/16`, `A = 71303168`, `N = 256`, `q = 16`, `b = 1`. -/
theorem table_rate16_N256_q16_max :
    PR (2 ^ 30) 71303168 (2 ^ 26 - 1) (2 ^ 22) 16 16 <
      (121165287625610887854378913786434520382 : ℚ) :=
  PR_lt_of_checkPRProp (by norm_num) (by norm_num)
    (by simp only [checkPRProp]; norm_num)

/-- Row 6 of the uniform-checks table: rate `1/16`, `A = 71303168`, `N = 128`, `q = 9`, `b = 2`. -/
theorem table_rate16_N128_q9_b2_max :
    PR (2 ^ 30) 71303168 (2 ^ 26 - 1) (2 ^ 23) 4 14 <
      (983952594919469606769022306 : ℚ) :=
  PR_lt_of_checkPRProp (by norm_num) (by norm_num)
    (by simp only [checkPRProp]; norm_num)

end ExactWitnesses

end ProximityGap.FibreSpecialization
