/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Lane 22 (swarm 2026-12-16): necessity audit, what a list-decoding bound does and does not force

This file is an **audit** result. It proves nothing about the production targets (list decoding or
mutual correlated agreement of Reed-Solomon codes on `μ_n`, `n = 2^30`, or square-root cancellation
of Gauss periods). It records, as kernel-checked statements valid over every field and every
evaluation domain, the two facts the lane-22 report
(`docs/kb/swarm-2026-12-16/reports/lane-22.md`) rests on.

## Part 1. What a list bound forces: fibres of the top coefficients, nothing additive

A list bound at agreement `t` is **equivalent**, on words that are monic polynomials of degree `t`,
to a bound on the fibres of the map sending a `t`-subset `T` of the domain to the top `t - k`
coefficients of its locator `∏_{x ∈ T} (X - x)`.

* `card_topFibre_le`: for every polynomial `W`, the `t`-subsets `T ⊆ D` with
  `deg (W - loc T) < k` inject into the codewords of degree `< k` agreeing with `W` on at least
  `t` points of `D`. So a list bound `B` at agreement `t` bounds every such fibre by `B`.
* `listBoundAt_iff_card_topFibre_le`: if `W` is monic of degree `t ≥ k` the injection is a
  bijection: the list of `W` at agreement `t` has at most `B` elements iff the fibre has.
* `card_sumFibre_le`: the case `t = k + 1` (one condition). A list bound `B` at agreement `k + 1`
  forces every fibre of the subset-sum map on `(k+1)`-subsets of `D` to have at most `B` elements.
  (For the fibre over `0` this is the in-tree `MonomialZeroSumIdentity`; the statement here is the
  necessity direction for every fibre.)
* `card_pullbackFibre_le`: quotient amplification. If `Q` has degree `d ≥ 1` and every point of
  `Y` has at least `c` preimages in `D` under `Q`, a list bound at dimension `m·d + 1` and agreement
  `t·c` bounds the fibres of the top-coefficient map on `t`-subsets of `Y` at degree `m`.
  For `D = μ_n`, `Q = X^d`, `Y = μ_{n/d}`, `c = d`: `j` top-coefficient conditions on
  `(m + j)`-subsets of `μ_{n/d}` are forced at dimension `k = m·d` and agreement `k + j·d`.

These are statements about **simultaneous windows of elementary symmetric functions on large
subsets** (`t - k` conditions on `t`-subsets, `t ≥ k`). None of them is a statement about a
Gauss period `∑_{x ∈ μ_n} ψ(b x)` or about an additive energy `E_r` (`2r`-term additive relations
with `r` of order `log p`): the only case with a single additive condition, `t = k + 1`, sits at
relative distance `1/n` from capacity, outside every bracket of the campaign.

## Part 2. A list bound survives base change; a Gauss-period bound does not

Let `K ⊆ L` be finite fields and `D ⊆ K`.

* `listCount_le_baseChange`: a word over `K` has at least as many close codewords over `L`.
* `listCount_baseChange_le`: if every word over `K` has at most `B` close codewords of degree `< k`
  at agreement `a`, and `B·(B+1) < |K|`, then every word over `L` has at most `B` close codewords
  over `L`. (Proof: a `K`-linear functional `L → K` separating `B + 1` codewords projects an
  `L`-list injectively into a `K`-list; `exists_separating_functional` finds one by counting.)
* `exists_ne_zero_period_eq_card`: if `|K| < |L|`, for every additive character `ψ` of `L` there is
  a frequency `b ≠ 0` with `∑_{x ∈ D} ψ(b x) = |D|`: no cancellation at all.
* `listBound_survives_baseChange_period_bound_does_not`: both at once.

Consequence (the audit's negative answer in its general form): "the Reed-Solomon code over `𝔽` on
the domain `D` is `(a, B)`-list-decodable" does **not** imply any nontrivial bound on the Gauss
periods of `D` in `𝔽`. Over `L = 𝔽_{p^2} ⊇ 𝔽_p ⊇ μ_n` the code has exactly the list sizes it has
over `𝔽_p` (for `B(B+1) < p`), and the Gauss periods of `μ_n` are trivial. This is the situation of
deployed systems (domain in the base field, code over an extension field). The statement does not
separate the two sides over a **prime** field, where no proper subfield exists; there the audit's
evidence is the exact small-case sweep `scripts/probes/s16_l22_small_cases.cpp`.

## Part 3. The one-condition consequence through a quotient, in energy form

* `card_sumFibre_pullback_le`: with `Q` of degree `d`, every point of `Y` with `≥ c` preimages,
  a list bound `B` at the code's own dimension `k = m·d` and agreement `(m+1)·c` bounds every
  subset-sum fibre of the `(m+1)`-subsets of `Y`. For `D = μ_n`, `Q = X^d`, `Y = μ_{n/d}`: a list
  bound for `RS[μ_n, k]` at `e = n - k - d` errors bounds the subset sums of `μ_{n/d}`.
* `card_sumFibre_rootsOfUnity_le`: the same, stated for a primitive `d·n'`-th root of unity `ζ`,
  `D = {ζ^i}`, `Y = {ζ^{d i}}` (the fibre hypothesis is proved, `le_card_pow_fibre`).
* `card_equalSumPairs_le`, `card_equalSumPairs_le_of_listBound`: hence the number of ordered pairs
  of `(m+1)`-subsets of `Y` with equal sums is at most `B·C(|Y|, m+1)`.
This is a restricted additive energy of the **small** group `μ_{n/d}` at depth `m + 1`. It is
nontrivial only when `C(n/d, m+1) > B`; the report evaluates where that happens at production
parameters (`scripts/probes/s16_l22_quotient_necessity.py`).

## Part 4. Moebius invariance (prime fields included)

* `forall_listBoundAt_image_add_iff`, `forall_listBoundAt_image_inv_iff`,
  `forall_listBoundAt_moebius_iff`: for `k ≥ 1` and `c ∉ D`, the RS code on `D` and on
  `{1/(x - c) : x ∈ D}` satisfy exactly the same uniform list bounds at every agreement.
So whatever a uniform list bound implies about a domain, it implies equally about every Moebius
image of that domain; additive energies and Gauss periods are not constant on these classes
(`scripts/probes/s16_l22_moebius_orbit.py`).

No `sorry`, no new axioms.
-/

open Polynomial Finset

open scoped Classical

noncomputable section

namespace S16L22

/-! ## Part 1: lists of polynomial words are fibres of the top-coefficient map -/

section Fibre

variable {F : Type*} [Field F]

/-- The locator polynomial `∏_{x ∈ T} (X - x)` of a finite set of points. -/
def loc (T : Finset F) : F[X] := ∏ x ∈ T, (X - C x)

lemma loc_injective : Function.Injective (loc : Finset F → F[X]) := by
  intro S T h
  have h' := congrArg Polynomial.roots h
  simp only [loc, roots_prod_X_sub_C] at h'
  exact Finset.val_inj.1 h'

lemma eval_loc_of_mem {T : Finset F} {x : F} (hx : x ∈ T) : (loc T).eval x = 0 := by
  simp only [loc, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero hx (sub_self x)

lemma loc_monic (T : Finset F) : (loc T).Monic := monic_prod_X_sub_C _ _

lemma natDegree_loc (T : Finset F) : (loc T).natDegree = #T := by
  simp [loc]

/-- `f` is a codeword of degree `< k` agreeing with the word `w` on at least `a` points of `D`. -/
def IsClose (D : Finset F) (k a : ℕ) (w : F → F) (f : F[X]) : Prop :=
  f.degree < k ∧ a ≤ #{x ∈ D | f.eval x = w x}

/-- The list bound at one word: every finite set of codewords of degree `< k` agreeing with `w`
on at least `a` points of `D` has at most `B` elements. -/
def ListBoundAt (D : Finset F) (k a B : ℕ) (w : F → F) : Prop :=
  ∀ S : Finset F[X], (∀ f ∈ S, IsClose D k a w f) → #S ≤ B

/-- The fibre of the top-coefficient map: the `t`-subsets `T` of `D` whose locator has the same
coefficients as `W` in every degree `≥ k`. -/
def topFibre (D : Finset F) (k t : ℕ) (W : F[X]) : Finset (Finset F) :=
  {T ∈ D.powersetCard t | (W - loc T).degree < k}

lemma isClose_sub_loc {D : Finset F} {k t : ℕ} {W : F[X]} {T : Finset F}
    (hT : T ∈ topFibre D k t W) : IsClose D k t (fun x => W.eval x) (W - loc T) := by
  simp only [topFibre, mem_filter, mem_powersetCard] at hT
  obtain ⟨⟨hTD, hTc⟩, hdeg⟩ := hT
  refine ⟨hdeg, ?_⟩
  rw [← hTc]
  refine Finset.card_le_card (fun x hx => ?_)
  simp [mem_filter, hTD hx, eval_loc_of_mem hx]

/-- **Necessity, general form.** A list bound `B` at agreement `t` for the word `W` bounds the
fibre of the top-coefficient map through `W` by `B`. Any field, any domain, any polynomial `W`. -/
theorem card_topFibre_le (D : Finset F) (k t B : ℕ) (W : F[X])
    (h : ListBoundAt D k t B (fun x => W.eval x)) : #(topFibre D k t W) ≤ B := by
  have hinj : Function.Injective (fun T : Finset F => W - loc T) := by
    intro S T hST
    exact loc_injective (sub_right_injective hST)
  have := h ((topFibre D k t W).image (fun T => W - loc T)) (by
    intro f hf
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hf
    exact isClose_sub_loc hT)
  rwa [Finset.card_image_of_injective _ hinj] at this

/-- For a monic word of degree `t ≥ k`, every close codeword at agreement `t` is `W - loc T` for a
`T` in the fibre. -/
lemma exists_mem_topFibre_of_isClose {D : Finset F} {k t : ℕ} {W : F[X]} (hW : W.Monic)
    (hWt : W.natDegree = t) (hkt : k ≤ t) {f : F[X]}
    (hf : IsClose D k t (fun x => W.eval x) f) : ∃ T ∈ topFibre D k t W, f = W - loc T := by
  obtain ⟨hdeg, hagree⟩ := hf
  obtain ⟨T, hTsub, hTc⟩ := Finset.exists_subset_card_eq hagree
  have hWdeg : W.degree = (t : WithBot ℕ) := by
    rw [degree_eq_natDegree hW.ne_zero, hWt]
  have hfW : f.degree < W.degree := by
    rw [hWdeg]
    exact lt_of_lt_of_le hdeg (by exact_mod_cast hkt)
  have hgm : (W - f).Monic := hW.sub_of_left hfW
  have hgdeg : (W - f).degree = (t : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt hfW, hWdeg]
  have hlocdeg : (loc T).degree = (t : WithBot ℕ) := by
    rw [degree_eq_natDegree (loc_monic T).ne_zero, natDegree_loc, hTc]
  have hlt : ((W - f) - loc T).degree < #T := by
    rw [hTc, ← hgdeg]
    exact degree_sub_lt_left (hgdeg.trans hlocdeg.symm) hgm.ne_zero
      (hgm.leadingCoeff.trans (loc_monic T).leadingCoeff.symm)
  have heq : W - f = loc T := by
    refine eq_of_degree_sub_lt_of_eval_finset_eq T hlt (fun x hx => ?_)
    have hx' := hTsub hx
    simp only [mem_filter] at hx'
    rw [eval_sub, hx'.2, sub_self, eval_loc_of_mem hx]
  have hf' : f = W - loc T := by rw [← heq]; ring
  refine ⟨T, ?_, hf'⟩
  simp only [topFibre, mem_filter, mem_powersetCard]
  refine ⟨⟨fun x hx => (mem_filter.1 (hTsub hx)).1, hTc⟩, ?_⟩
  rw [← hf']
  exact hdeg

/-- **Exact dictionary.** For a monic word `W` of degree `t ≥ k`, the list of `W` at agreement `t`
has at most `B` elements iff the fibre of the top-coefficient map through `W` has. -/
theorem listBoundAt_iff_card_topFibre_le (D : Finset F) (k t B : ℕ) (W : F[X]) (hW : W.Monic)
    (hWt : W.natDegree = t) (hkt : k ≤ t) :
    ListBoundAt D k t B (fun x => W.eval x) ↔ #(topFibre D k t W) ≤ B := by
  refine ⟨card_topFibre_le D k t B W, fun hB S hS => ?_⟩
  have hsub : S ⊆ (topFibre D k t W).image (fun T => W - loc T) := by
    intro f hf
    obtain ⟨T, hT, rfl⟩ := exists_mem_topFibre_of_isClose hW hWt hkt (hS f hf)
    exact Finset.mem_image.2 ⟨T, hT, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hB)

/-- **One additive condition (agreement `k + 1`).** A list bound `B` at agreement `k + 1` for the
word `X^(k+1) - s·X^k` bounds the number of `(k+1)`-subsets of `D` with sum `s` by `B`. -/
theorem card_sumFibre_le (D : Finset F) (k B : ℕ) (s : F)
    (h : ListBoundAt D k (k + 1) B (fun x => (X ^ (k + 1) - C s * X ^ k : F[X]).eval x)) :
    #{T ∈ D.powersetCard (k + 1) | ∑ x ∈ T, x = s} ≤ B := by
  refine (Finset.card_le_card ?_).trans (card_topFibre_le D k (k + 1) B _ h)
  intro T hT
  simp only [mem_filter, mem_powersetCard] at hT
  obtain ⟨⟨hTD, hTc⟩, hsum⟩ := hT
  simp only [topFibre, mem_filter, mem_powersetCard]
  refine ⟨⟨hTD, hTc⟩, ?_⟩
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  have hnat : (loc T).natDegree = k + 1 := by rw [natDegree_loc, hTc]
  have hlead : (loc T).coeff (k + 1) = 1 := by
    have := (loc_monic T).coeff_natDegree
    rwa [hnat] at this
  have hnext : (loc T).coeff k = -s := by
    have := prod_X_sub_C_coeff_card_pred T (fun x : F => x) (by rw [hTc]; exact Nat.succ_pos k)
    rw [hTc, Nat.add_sub_cancel, hsum] at this
    exact this
  rcases Nat.lt_or_ge (k + 1) m with hgt | hle
  · have h3 : (loc T).coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hnat]; exact hgt)
    simp only [coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, h3]
    have h1 : m ≠ k + 1 := by omega
    have h2 : m ≠ k := by omega
    simp [h1, h2]
  · rcases Nat.eq_or_lt_of_le hle with heq | hlt'
    · subst heq
      simp only [coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, hlead]
      simp
    · have hmk : m = k := by omega
      subst hmk
      simp only [coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, hnext]
      simp

/-- **Quotient amplification.** Let `Q` have degree `d ≥ 1` and let every `y ∈ Y` have at least
`c` preimages in `D` under `Q`. A list bound `B` for the pulled-back word `W₀ ∘ Q` at dimension
`m·d + 1` and agreement `t·c` bounds by `B` the number of `t`-subsets `X` of `Y` with
`natDegree (W₀ - loc X) ≤ m`. -/
theorem card_pullbackFibre_le (D Y : Finset F) (Q W₀ : F[X]) (c m t B : ℕ)
    (hQ : 0 < Q.natDegree) (hfib : ∀ y ∈ Y, c ≤ #{x ∈ D | Q.eval x = y})
    (h : ListBoundAt D (m * Q.natDegree + 1) (t * c) B (fun x => (W₀.comp Q).eval x)) :
    #{X ∈ Y.powersetCard t | (W₀ - loc X).natDegree ≤ m} ≤ B := by
  have hinj : Function.Injective (fun X : Finset F => (W₀ - loc X).comp Q) := by
    intro S T hST
    have h0 : (loc T - loc S).comp Q = 0 := by
      have : (W₀ - loc S).comp Q - (W₀ - loc T).comp Q = 0 := sub_eq_zero.2 hST
      rw [← sub_comp] at this
      rw [← this]
      congr 1
      ring
    rcases comp_eq_zero_iff.1 h0 with h1 | ⟨_, h2⟩
    · exact (loc_injective (sub_eq_zero.1 h1)).symm
    · rw [h2, natDegree_C] at hQ
      exact absurd hQ (lt_irrefl 0)
  have := h (({X ∈ Y.powersetCard t | (W₀ - loc X).natDegree ≤ m}).image
      (fun X => (W₀ - loc X).comp Q)) (by
    intro f hf
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hf
    simp only [mem_filter, mem_powersetCard] at hX
    obtain ⟨⟨hXY, hXc⟩, hdeg⟩ := hX
    refine ⟨?_, ?_⟩
    · have h1 : ((W₀ - loc X).comp Q).natDegree ≤ m * Q.natDegree :=
        natDegree_comp_le.trans (Nat.mul_le_mul_right _ hdeg)
      have h2 : ((W₀ - loc X).comp Q).degree ≤ ((m * Q.natDegree : ℕ) : WithBot ℕ) :=
        degree_le_natDegree.trans (by exact_mod_cast h1)
      exact lt_of_le_of_lt h2 (by exact_mod_cast Nat.lt_succ_self _)
    · have hsub : {x ∈ D | Q.eval x ∈ X} ⊆
          {x ∈ D | ((W₀ - loc X).comp Q).eval x = (W₀.comp Q).eval x} := by
        intro x hx
        simp only [mem_filter] at hx ⊢
        refine ⟨hx.1, ?_⟩
        simp [eval_comp, eval_loc_of_mem hx.2]
      refine le_trans ?_ (Finset.card_le_card hsub)
      have hcard : #{x ∈ D | Q.eval x ∈ X} = ∑ y ∈ X, #{x ∈ D | Q.eval x = y} := by
        have hfw := Finset.card_eq_sum_card_fiberwise (f := fun x => Q.eval x)
          (s := {x ∈ D | Q.eval x ∈ X}) (t := X)
          (fun x hx => Finset.mem_coe.2 (mem_filter.1 (Finset.mem_coe.1 hx)).2)
        rw [hfw]
        refine Finset.sum_congr rfl (fun y hy => ?_)
        congr 1
        ext x
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨hxD, _⟩, hxy⟩
          exact ⟨hxD, hxy⟩
        · rintro ⟨hxD, hxy⟩
          exact ⟨⟨hxD, hxy ▸ hy⟩, hxy⟩
      rw [hcard, ← hXc]
      calc #X * c = ∑ _y ∈ X, c := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ X, #{x ∈ D | Q.eval x = y} := Finset.sum_le_sum (fun y hy => hfib y (hXY hy)))
  rwa [Finset.card_image_of_injective _ hinj] at this

end Fibre

/-! ## Part 2: base change -/

section BaseChange

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]

/-- The number of coefficient vectors `c` (polynomials of degree `< k` over `L`) whose evaluations
agree with the word `w : D → L` on at least `a` points of the domain `D ⊆ K`. -/
def listCount (D : Finset K) (k a : ℕ) (w : K → L) : ℕ :=
  #{c : Fin k → L | a ≤ #{x ∈ D | ∑ i, c i * (algebraMap K L x) ^ (i : ℕ) = w x}}

/-- A `K`-linear functional on `L` that does not vanish on a given set of fewer than `|K|` nonzero
elements. -/
lemma exists_separating_functional (V : Finset L) (h0 : (0 : L) ∉ V)
    (hV : #V < Fintype.card K) : ∃ φ : L →ₗ[K] K, ∀ v ∈ V, φ v ≠ 0 := by
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : L →ₗ[K] K, φ₀ 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff K (1 : L)).1 hcon)
  -- the scalars `s` for which `x ↦ φ₀ (s * x)` kills `v`
  let bad : L → Finset L := fun v => {s : L | φ₀ (s * v) = 0}
  have hbad : ∀ v ∈ V, #(bad v) * Fintype.card K ≤ Fintype.card L := by
    intro v hv
    have hv0 : v ≠ 0 := fun h => h0 (h ▸ hv)
    have hmaps : Set.MapsTo (fun p : L × K => p.1 + p.2 • v⁻¹)
        ((bad v ×ˢ (Finset.univ : Finset K) : Finset (L × K)) : Set (L × K))
        ((Finset.univ : Finset L) : Set L) := fun _ _ => by simp
    have hinj : Set.InjOn (fun p : L × K => p.1 + p.2 • v⁻¹)
        ((bad v ×ˢ (Finset.univ : Finset K) : Finset (L × K)) : Set (L × K)) := by
      rintro ⟨s, a⟩ hs ⟨s', a'⟩ hs' heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, bad, mem_filter, mem_univ,
        true_and, and_true] at hs hs'
      simp only at heq
      have key : ∀ (u : L) (b : K), φ₀ ((u + b • v⁻¹) * v) = φ₀ (u * v) + b * φ₀ 1 := by
        intro u b
        rw [add_mul, smul_mul_assoc, inv_mul_cancel₀ hv0, map_add, map_smul, smul_eq_mul]
      have h1 := congrArg (fun z => φ₀ (z * v)) heq
      simp only [key, hs, hs', zero_add] at h1
      have ha : a = a' := mul_right_cancel₀ hφ₀ h1
      subst ha
      have hs2 : s = s' := add_right_cancel heq
      rw [hs2]
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    rwa [Finset.card_product, Finset.card_univ, Finset.card_univ] at this
  have hKpos : 0 < Fintype.card K := Fintype.card_pos
  have hsum : (∑ v ∈ V, #(bad v)) * Fintype.card K ≤ #V * Fintype.card L := by
    rw [Finset.sum_mul]
    calc ∑ v ∈ V, #(bad v) * Fintype.card K ≤ ∑ _v ∈ V, Fintype.card L := Finset.sum_le_sum hbad
      _ = #V * Fintype.card L := by rw [Finset.sum_const, smul_eq_mul]
  have hlt : ∑ v ∈ V, #(bad v) < Fintype.card L := by
    by_contra hcon
    push Not at hcon
    have h1 : Fintype.card L * Fintype.card K ≤ #V * Fintype.card L :=
      (Nat.mul_le_mul_right _ hcon).trans hsum
    have h2 : #V * Fintype.card L < Fintype.card K * Fintype.card L :=
      Nat.mul_lt_mul_of_pos_right hV Fintype.card_pos
    rw [Nat.mul_comm (Fintype.card L)] at h1
    exact absurd h1 (not_le.2 h2)
  obtain ⟨s, hs⟩ : ∃ s : L, s ∉ V.biUnion bad := by
    by_contra hcon
    push Not at hcon
    have huniv : V.biUnion bad = Finset.univ := Finset.eq_univ_iff_forall.2 hcon
    have hle := Finset.card_biUnion_le (s := V) (t := bad)
    rw [huniv, Finset.card_univ] at hle
    exact absurd hle (not_le.2 hlt)
  refine ⟨φ₀.comp (LinearMap.mulLeft K s), fun v hv hzero => hs ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨v, hv, ?_⟩
  simpa [bad, LinearMap.mulLeft_apply] using hzero

/-- A word over `K` has at least as many close codewords over `L` as over `K`. -/
theorem listCount_le_baseChange (D : Finset K) (k a : ℕ) (w : K → K) :
    listCount (L := K) D k a w ≤ listCount (L := L) D k a (fun x => algebraMap K L (w x)) := by
  unfold listCount
  refine Finset.card_le_card_of_injOn (fun c i => algebraMap K L (c i)) ?_ ?_
  · intro c hc
    simp only [Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    refine hc.trans (Finset.card_le_card (fun x hx => ?_))
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [← hx.2]
    simp [map_sum, map_mul, map_pow]
  · intro c _ c' _ h
    funext i
    exact (algebraMap K L).injective (congrFun h i)

/-- **List bounds survive base change.** If every word over `K` has at most `B` close codewords
(degree `< k`, agreement `a` on `D ⊆ K`) and `B·(B+1) < |K|`, every word over `L` has at most `B`
close codewords over `L`. -/
theorem listCount_baseChange_le (D : Finset K) (k a B : ℕ)
    (hB : ∀ w : K → K, listCount (L := K) D k a w ≤ B) (hK : B * (B + 1) < Fintype.card K)
    (w : K → L) : listCount (L := L) D k a w ≤ B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcon)
  -- one nonzero coordinate difference for every ordered pair of distinct members
  let d : (Fin k → L) × (Fin k → L) → L := fun p =>
    if h : ∃ i, p.1 i ≠ p.2 i then p.1 (Classical.choose h) - p.2 (Classical.choose h) else 1
  have hd0 : ∀ p, d p ≠ 0 := by
    intro p
    by_cases h : ∃ i, p.1 i ≠ p.2 i
    · simp only [d, h, ↓reduceDIte]
      exact sub_ne_zero.2 (Classical.choose_spec h)
    · simp only [d, h, ↓reduceDIte]
      exact one_ne_zero
  let V : Finset L := S.offDiag.image d
  have hV0 : (0 : L) ∉ V := by
    intro h
    obtain ⟨p, _, hp⟩ := Finset.mem_image.1 h
    exact hd0 p hp
  have hVc : #V < Fintype.card K := by
    refine lt_of_le_of_lt (Finset.card_image_le.trans ?_) hK
    rw [Finset.offDiag_card, hSc]
    apply le_of_eq
    rw [Nat.succ_eq_add_one, Nat.mul_comm B (B + 1), ← Nat.mul_sub_one]
    simp
  obtain ⟨φ, hφ⟩ := exists_separating_functional (K := K) V hV0 hVc
  let proj : (Fin k → L) → (Fin k → K) := fun c i => φ (c i)
  have hprojinj : Set.InjOn proj (S : Set (Fin k → L)) := by
    intro c hc c' hc' heq
    by_contra hne
    have hex : ∃ i, c i ≠ c' i := Function.ne_iff.1 hne
    have hmem : d (c, c') ∈ V :=
      Finset.mem_image.2 ⟨(c, c'), Finset.mem_offDiag.2 ⟨hc, hc', hne⟩, rfl⟩
    have hval : d (c, c') = c (Classical.choose hex) - c' (Classical.choose hex) := by
      simp only [d, hex, ↓reduceDIte]
    have := hφ _ hmem
    rw [hval, map_sub, sub_ne_zero] at this
    exact this (congrFun heq (Classical.choose hex))
  have hmaps : Set.MapsTo proj (S : Set (Fin k → L))
      (({c : Fin k → K | a ≤ #{x ∈ D | ∑ i, c i * (algebraMap K K x) ^ (i : ℕ) = φ (w x)}} :
        Finset (Fin k → K)) : Set (Fin k → K)) := by
    intro c hc
    have hc' := hSsub hc
    simp only [mem_filter, mem_univ, true_and] at hc'
    simp only [Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine hc'.trans (Finset.card_le_card (fun x hx => ?_))
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [← hx.2, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : c i * (algebraMap K L x) ^ (i : ℕ) = (x ^ (i : ℕ)) • c i := by
      rw [Algebra.smul_def, map_pow, mul_comm]
    rw [this, map_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
  have hle := Finset.card_le_card_of_injOn proj hmaps hprojinj
  have hBw := hB (fun x => φ (w x))
  unfold listCount at hBw
  rw [hSc] at hle
  exact absurd (hle.trans hBw) (Nat.not_succ_le_self B)

/-- **Gauss periods do not survive base change.** If `K` is a proper subfield of the finite field
`L`, then for every additive character `ψ` of `L` there is a nonzero frequency `b` at which `ψ(b·)`
is trivial on `K`. -/
theorem exists_ne_zero_forall_addChar_eq_one (hKL : Fintype.card K < Fintype.card L)
    (ψ : AddChar L ℂ) : ∃ b : L, b ≠ 0 ∧ ∀ x : K, ψ (b * algebraMap K L x) = 1 := by
  let Φ : L → AddChar K ℂ := fun b =>
    (ψ.mulShift b).compAddMonoidHom (algebraMap K L).toAddMonoidHom
  obtain ⟨b₁, b₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ (by
    rw [AddChar.card_eq]; exact hKL)
  refine ⟨b₁ - b₂, sub_ne_zero.2 hne, fun x => ?_⟩
  have h1 : ψ (b₁ * algebraMap K L x) = ψ (b₂ * algebraMap K L x) := by
    have := DFunLike.congr_fun heq x
    simpa [Φ] using this
  have hne0 : ψ (b₂ * algebraMap K L x) ≠ 0 := by
    have h2 : ψ (b₂ * algebraMap K L x) * ψ (-(b₂ * algebraMap K L x)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    exact left_ne_zero_of_mul_eq_one h2
  rw [sub_mul, AddChar.map_sub_eq_div, h1, div_self hne0]

/-- The Gauss period of any `D ⊆ K` in a proper finite extension `L` has no cancellation at some
nonzero frequency. -/
theorem exists_ne_zero_period_eq_card (hKL : Fintype.card K < Fintype.card L) (ψ : AddChar L ℂ)
    (D : Finset K) : ∃ b : L, b ≠ 0 ∧ ∑ x ∈ D, ψ (b * algebraMap K L x) = (#D : ℂ) := by
  obtain ⟨b, hb, h⟩ := exists_ne_zero_forall_addChar_eq_one hKL ψ
  refine ⟨b, hb, ?_⟩
  simp [h]

/-- **The audit's separation.** Over a proper finite extension `L` of `K` the Reed-Solomon code on
a domain `D ⊆ K` keeps every list bound `B` with `B·(B+1) < |K|` that it has over `K`, at the same
dimension and agreement, while the Gauss periods of `D` in `L` have a nonzero frequency with no
cancellation. So a list-decoding bound for the code over a field does not imply a nontrivial bound
on the Gauss periods of its evaluation domain in that field. -/
theorem listBound_survives_baseChange_period_bound_does_not (D : Finset K) (k a B : ℕ)
    (hB : ∀ w : K → K, listCount (L := K) D k a w ≤ B) (hK : B * (B + 1) < Fintype.card K)
    (hKL : Fintype.card K < Fintype.card L) (ψ : AddChar L ℂ) :
    (∀ w : K → L, listCount (L := L) D k a w ≤ B) ∧
      ∃ b : L, b ≠ 0 ∧ ∑ x ∈ D, ψ (b * algebraMap K L x) = (#D : ℂ) :=
  ⟨listCount_baseChange_le D k a B hB hK, exists_ne_zero_period_eq_card hKL ψ D⟩

end BaseChange

/-! ## Part 3: the one-condition consequence of a list bound, through a quotient -/

section QuotientEnergy

variable {F : Type*} [Field F]

/-- A list bound at dimension `k` is also one at every smaller dimension. -/
lemma listBoundAt_mono {D : Finset F} {k k' a B : ℕ} {w : F → F} (hk : k' ≤ k)
    (h : ListBoundAt D k a B w) : ListBoundAt D k' a B w := fun S hS =>
  h S (fun f hf => ⟨lt_of_lt_of_le (hS f hf).1 (by exact_mod_cast hk), (hS f hf).2⟩)

/-- If `#T = k + 1` and `∑ T = s`, the locator of `T` agrees with `X^(k+1) - s·X^k` in every
degree `≥ k`. -/
lemma coeff_sumWord_sub_loc {k : ℕ} {s : F} {T : Finset F} (hTc : #T = k + 1)
    (hsum : ∑ x ∈ T, x = s) {j : ℕ} (hj : k ≤ j) :
    ((X ^ (k + 1) - C s * X ^ k : F[X]) - loc T).coeff j = 0 := by
  have hnat : (loc T).natDegree = k + 1 := by rw [natDegree_loc, hTc]
  have hlead : (loc T).coeff (k + 1) = 1 := by
    have := (loc_monic T).coeff_natDegree
    rwa [hnat] at this
  have hnext : (loc T).coeff k = -s := by
    have := prod_X_sub_C_coeff_card_pred T (fun x : F => x) (by rw [hTc]; exact Nat.succ_pos k)
    rw [hTc, Nat.add_sub_cancel, hsum] at this
    exact this
  rcases Nat.lt_or_ge (k + 1) j with hgt | hle
  · have h3 : (loc T).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hnat]; exact hgt)
    simp only [coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, h3]
    have h1 : j ≠ k + 1 := by omega
    have h2 : j ≠ k := by omega
    simp [h1, h2]
  · rcases Nat.eq_or_lt_of_le hle with heq | hlt'
    · subst heq
      simp only [coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, hlead]
      simp
    · have hjk : j = k := by omega
      subst hjk
      simp only [coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, hnext]
      simp

/-- **One additive condition on a quotient, at the code's own dimension.** Let `Q` have degree
`d ≥ 1` and let every `y ∈ Y` have at least `c` preimages in `D` under `Q`. A list bound `B` at
dimension `m·d` and agreement `(m+1)·c` for the word `(X^(m+1) - s·X^m) ∘ Q` bounds by `B` the
number of `(m+1)`-subsets of `Y` with sum `s`.

For `D = μ_n`, `Q = X^d`, `Y = μ_{n/d}`, `c = d`, `k = m·d`: a list bound for `RS[μ_n, k]` at
`e = n - k - d` errors bounds every subset-sum fibre of the `(k/d + 1)`-subsets of `μ_{n/d}`. -/
theorem card_sumFibre_pullback_le (D Y : Finset F) (Q : F[X]) (c m B : ℕ) (s : F)
    (hm : 1 ≤ m) (hQ : 0 < Q.natDegree) (hfib : ∀ y ∈ Y, c ≤ #{x ∈ D | Q.eval x = y})
    (h : ListBoundAt D (m * Q.natDegree) ((m + 1) * c) B
      (fun x => ((X ^ (m + 1) - C s * X ^ m : F[X]).comp Q).eval x)) :
    #{T ∈ Y.powersetCard (m + 1) | ∑ x ∈ T, x = s} ≤ B := by
  have h' : ListBoundAt D ((m - 1) * Q.natDegree + 1) ((m + 1) * c) B
      (fun x => ((X ^ (m + 1) - C s * X ^ m : F[X]).comp Q).eval x) := by
    refine listBoundAt_mono ?_ h
    have hsplit : (m - 1) * Q.natDegree + Q.natDegree = m * Q.natDegree := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    rw [← hsplit]
    exact Nat.add_le_add_left hQ _
  refine (Finset.card_le_card ?_).trans
    (card_pullbackFibre_le D Y Q (X ^ (m + 1) - C s * X ^ m) c (m - 1) (m + 1) B hQ hfib h')
  intro T hT
  simp only [mem_filter, mem_powersetCard] at hT ⊢
  obtain ⟨⟨hTY, hTc⟩, hsum⟩ := hT
  refine ⟨⟨hTY, hTc⟩, ?_⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  exact coeff_sumWord_sub_loc hTc hsum (by omega)

/-- Subset-sum fibres bounded by `B` give a subset-sum energy at most `B` times the diagonal:
the number of ordered pairs of `t`-subsets of `Y` with equal sums is at most `B·C(|Y|, t)`. -/
theorem card_equalSumPairs_le (Y : Finset F) (t B : ℕ)
    (h : ∀ s : F, #{T ∈ Y.powersetCard t | ∑ x ∈ T, x = s} ≤ B) :
    #{p ∈ Y.powersetCard t ×ˢ Y.powersetCard t | ∑ x ∈ p.1, x = ∑ x ∈ p.2, x}
      ≤ B * (#Y).choose t := by
  set P := Y.powersetCard t with hP
  have hsub : {p ∈ P ×ˢ P | ∑ x ∈ p.1, x = ∑ x ∈ p.2, x} ⊆
      P.biUnion (fun T => ({T' ∈ P | ∑ x ∈ T', x = ∑ x ∈ T, x}).image (fun T' => (T, T'))) := by
    intro p hp
    simp only [mem_filter, mem_product] at hp
    rw [Finset.mem_biUnion]
    refine ⟨p.1, hp.1.1, Finset.mem_image.2 ⟨p.2, ?_, rfl⟩⟩
    simp only [mem_filter]
    exact ⟨hp.1.2, hp.2.symm⟩
  calc #{p ∈ P ×ˢ P | ∑ x ∈ p.1, x = ∑ x ∈ p.2, x}
      ≤ #(P.biUnion (fun T =>
          ({T' ∈ P | ∑ x ∈ T', x = ∑ x ∈ T, x}).image (fun T' => (T, T')))) :=
        Finset.card_le_card hsub
    _ ≤ ∑ T ∈ P, #(({T' ∈ P | ∑ x ∈ T', x = ∑ x ∈ T, x}).image (fun T' => (T, T'))) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ P, B := Finset.sum_le_sum (fun T _ => Finset.card_image_le.trans (h _))
    _ = B * (#Y).choose t := by
        rw [Finset.sum_const, smul_eq_mul, hP, Finset.card_powersetCard, mul_comm]

/-- **What a list bound forces on a quotient, in energy form.** Under the hypotheses of
`card_sumFibre_pullback_le`, a list bound `B` for every word at dimension `m·d` and agreement
`(m+1)·c` gives: the number of ordered pairs of `(m+1)`-subsets of `Y` with equal sums is at
most `B·C(|Y|, m+1)`. This is the only additive-energy statement the quotient families yield,
and it concerns the small group `Y = μ_{n/d}`, not `μ_n`. -/
theorem card_equalSumPairs_le_of_listBound (D Y : Finset F) (Q : F[X]) (c m B : ℕ)
    (hm : 1 ≤ m) (hQ : 0 < Q.natDegree) (hfib : ∀ y ∈ Y, c ≤ #{x ∈ D | Q.eval x = y})
    (h : ∀ w : F → F, ListBoundAt D (m * Q.natDegree) ((m + 1) * c) B w) :
    #{p ∈ Y.powersetCard (m + 1) ×ˢ Y.powersetCard (m + 1) | ∑ x ∈ p.1, x = ∑ x ∈ p.2, x}
      ≤ B * (#Y).choose (m + 1) :=
  card_equalSumPairs_le Y (m + 1) B
    (fun s => card_sumFibre_pullback_le D Y Q c m B s hm hQ hfib (h _))

/-- Every point of `μ_{n'}` has at least `d` preimages in `μ_{d·n'}` under `x ↦ x^d`. -/
lemma le_card_pow_fibre {ζ : F} {d n' : ℕ} (hζ : IsPrimitiveRoot ζ (d * n')) {y : F}
    (hy : y ∈ (range n').image ((ζ ^ d) ^ ·)) :
    d ≤ #{x ∈ (range (d * n')).image (ζ ^ ·) | (X ^ d : F[X]).eval x = y} := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.mem_range] at hj
  have hlt : ∀ l < d, j + l * n' < d * n' := fun l hl =>
    calc j + l * n' < n' + l * n' := Nat.add_lt_add_right hj _
      _ = (l + 1) * n' := by ring
      _ ≤ d * n' := Nat.mul_le_mul_right _ hl
  have hsub : (range d).image (fun l => ζ ^ (j + l * n')) ⊆
      {x ∈ (range (d * n')).image (ζ ^ ·) | (X ^ d : F[X]).eval x = (ζ ^ d) ^ j} := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hl
    simp only [mem_filter, Finset.mem_image, Finset.mem_range, eval_pow, eval_X]
    refine ⟨⟨j + l * n', hlt l hl, rfl⟩, ?_⟩
    rw [← pow_mul, show (j + l * n') * d = d * j + d * n' * l by ring, pow_add, pow_mul ζ (d * n'),
      hζ.pow_eq_one, one_pow, mul_one, pow_mul]
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro l hl l' hl' h
  simp only [Finset.coe_range, Set.mem_Iio] at hl hl'
  have h1 := hζ.pow_inj (hlt l hl) (hlt l' hl') h
  have hn' : 0 < n' := lt_of_le_of_lt (Nat.zero_le j) hj
  exact Nat.eq_of_mul_eq_mul_right hn' (Nat.add_left_cancel h1)

/-- **Explicit instance on roots of unity.** Let `ζ` be a primitive `d·n'`-th root of unity, so
`μ_{d·n'} = {ζ^i}` and `μ_{n'} = {ζ^{d i}}`. A list bound `B` for `RS[μ_{d·n'}, m·d]` at agreement
`(m+1)·d` (that is, `e = n - k - d` errors with `n = d·n'`, `k = m·d`) for the word
`(X^{m+1} - s X^m)(X^d)` bounds by `B` the number of `(m+1)`-subsets of `μ_{n'}` with sum `s`. -/
theorem card_sumFibre_rootsOfUnity_le {ζ : F} {d n' m B : ℕ} (hζ : IsPrimitiveRoot ζ (d * n'))
    (hd : 1 ≤ d) (hm : 1 ≤ m) (s : F)
    (h : ListBoundAt ((range (d * n')).image (ζ ^ ·)) (m * d) ((m + 1) * d) B
      (fun x => ((X ^ (m + 1) - C s * X ^ m : F[X]).comp (X ^ d)).eval x)) :
    #{T ∈ ((range n').image ((ζ ^ d) ^ ·)).powersetCard (m + 1) | ∑ x ∈ T, x = s} ≤ B := by
  have hQ : (X ^ d : F[X]).natDegree = d := natDegree_X_pow d
  refine card_sumFibre_pullback_le _ _ (X ^ d) d m B s hm (by rw [hQ]; exact hd)
    (fun y hy => le_card_pow_fibre hζ hy) ?_
  rwa [hQ]

end QuotientEnergy

/-! ## Part 4: list bounds are invariants of the Moebius class of the domain -/

section Moebius

variable {F : Type*} [Field F]

/-- Transport of a list bound along an injective degree-preserving map of codewords that does
not decrease agreement. -/
lemma listBoundAt_transport {D D' : Finset F} {k a B : ℕ} {w w' : F → F} (Φ : F[X] → F[X])
    (hinj : Function.Injective Φ) (hdeg : ∀ f : F[X], f.degree < k → (Φ f).degree < k)
    (hagree : ∀ f : F[X], f.degree < k →
      #{x ∈ D' | f.eval x = w x} ≤ #{x ∈ D | (Φ f).eval x = w' x})
    (h : ListBoundAt D k a B w') : ListBoundAt D' k a B w := by
  intro S hS
  have := h (S.image Φ) (by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨hdeg f (hS f hf).1, (hS f hf).2.trans (hagree f (hS f hf).1)⟩)
  rwa [Finset.card_image_of_injective _ hinj] at this

/-- Translation of the domain. -/
lemma listBoundAt_image_add {D : Finset F} {k a B : ℕ} (c : F) (w : F → F)
    (h : ListBoundAt D k a B (fun x => w (x + c))) :
    ListBoundAt (D.image (· + c)) k a B w := by
  refine listBoundAt_transport (taylor c) (taylor_injective c)
    (fun f hf => by rwa [degree_taylor]) (fun f _ => le_of_eq ?_) h
  rw [Finset.filter_image, Finset.card_image_of_injective _ (add_left_injective c)]
  congr 1
  refine Finset.filter_congr (fun x _ => ?_)
  simp [taylor_eval]

lemma eval_reflect_of_ne_zero {N : ℕ} {f : F[X]} (hf : f.natDegree ≤ N) {x : F} (hx : x ≠ 0) :
    (reflect N f).eval x = x ^ N * f.eval x⁻¹ := by
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reflect_mul_pow (RingHom.id F) x⁻¹ N f hf
  rw [invOf_eq_inv, inv_inv] at h
  simp only [eval₂_id] at h
  rw [← h, inv_pow, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one]

/-- Inversion of the domain (`0 ∉ D`): a codeword `f` becomes `X^(k-1)·f(1/X)`. -/
lemma listBoundAt_image_inv {D : Finset F} {k a B : ℕ} (hk : 1 ≤ k) (hD : (0 : F) ∉ D)
    (w : F → F) (h : ListBoundAt D k a B (fun x => x ^ (k - 1) * w x⁻¹)) :
    ListBoundAt (D.image (·⁻¹)) k a B w := by
  have hnat : ∀ f : F[X], f.degree < k → f.natDegree ≤ k - 1 := by
    intro f hf
    by_cases hf0 : f = 0
    · simp [hf0]
    · have := (natDegree_lt_iff_degree_lt hf0).2 hf
      omega
  refine listBoundAt_transport (reflect (k - 1)) ?_ ?_ ?_ h
  · intro f g hfg
    simpa using congrArg (reflect (k - 1)) hfg
  · intro f hf
    have h1 : (reflect (k - 1) f).natDegree ≤ k - 1 :=
      natDegree_reflect_le.trans (max_le le_rfl (hnat f hf))
    refine lt_of_le_of_lt (degree_le_of_natDegree_le h1) ?_
    exact_mod_cast (show k - 1 < k by omega)
  · intro f hf
    rw [Finset.filter_image, Finset.card_image_of_injective _ inv_injective]
    refine Finset.card_le_card (fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    have hx0 : x ≠ 0 := fun h0 => hD (h0 ▸ hx.1)
    refine ⟨hx.1, ?_⟩
    rw [eval_reflect_of_ne_zero (hnat f hf) hx0]
    exact congrArg (x ^ (k - 1) * ·) hx.2

/-- Uniform list bounds are invariant under translation of the domain. -/
theorem forall_listBoundAt_image_add_iff (D : Finset F) (k a B : ℕ) (c : F) :
    (∀ w, ListBoundAt (D.image (· + c)) k a B w) ↔ ∀ w, ListBoundAt D k a B w := by
  constructor
  · intro h w
    have := listBoundAt_image_add (D := D.image (· + c)) (-c) w (h _)
    rwa [Finset.image_image,
      show ((· + -c) ∘ (· + c) : F → F) = id from funext (fun x => by simp),
      Finset.image_id] at this
  · intro h w
    exact listBoundAt_image_add c w (h _)

/-- Uniform list bounds are invariant under inversion of a domain not containing `0`. -/
theorem forall_listBoundAt_image_inv_iff (D : Finset F) (k a B : ℕ) (hk : 1 ≤ k)
    (hD : (0 : F) ∉ D) :
    (∀ w, ListBoundAt (D.image (·⁻¹)) k a B w) ↔ ∀ w, ListBoundAt D k a B w := by
  have hD' : (0 : F) ∉ D.image (·⁻¹) := by
    intro h0
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1 h0
    exact hD (inv_eq_zero.1 hx0 ▸ hx)
  constructor
  · intro h w
    have := listBoundAt_image_inv (D := D.image (·⁻¹)) hk hD' w (h _)
    rwa [Finset.image_image,
      show ((·⁻¹) ∘ (·⁻¹) : F → F) = id from funext (fun x => by simp),
      Finset.image_id] at this
  · intro h w
    exact listBoundAt_image_inv hk hD w (h _)

/-- **Moebius invariance.** For `c ∉ D`, Reed-Solomon codes of every dimension `k ≥ 1` on `D` and
on its Moebius image `{1/(x - c) : x ∈ D}` satisfy exactly the same uniform list bounds, at every
agreement. (Additive energies and Gauss periods of the two domains differ in general:
`scripts/probes/s16_l22_moebius_orbit.py`.) -/
theorem forall_listBoundAt_moebius_iff (D : Finset F) (k a B : ℕ) (hk : 1 ≤ k) (c : F)
    (hc : c ∉ D) :
    (∀ w, ListBoundAt ((D.image (· + -c)).image (·⁻¹)) k a B w) ↔
      ∀ w, ListBoundAt D k a B w := by
  have h0 : (0 : F) ∉ D.image (· + -c) := by
    intro h0
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1 h0
    have : x = c := by simpa [add_neg_eq_zero] using hx0
    exact hc (this ▸ hx)
  exact (forall_listBoundAt_image_inv_iff _ k a B hk h0).trans
    (forall_listBoundAt_image_add_iff D k a B (-c))

end Moebius

end S16L22

#print axioms S16L22.card_topFibre_le
#print axioms S16L22.listBoundAt_iff_card_topFibre_le
#print axioms S16L22.card_sumFibre_le
#print axioms S16L22.card_pullbackFibre_le
#print axioms S16L22.listCount_le_baseChange
#print axioms S16L22.listCount_baseChange_le
#print axioms S16L22.exists_ne_zero_period_eq_card
#print axioms S16L22.listBound_survives_baseChange_period_bound_does_not
#print axioms S16L22.card_sumFibre_pullback_le
#print axioms S16L22.card_equalSumPairs_le
#print axioms S16L22.card_equalSumPairs_le_of_listBound
#print axioms S16L22.forall_listBoundAt_image_add_iff
#print axioms S16L22.forall_listBoundAt_image_inv_iff
#print axioms S16L22.forall_listBoundAt_moebius_iff
#print axioms S16L22.card_sumFibre_rootsOfUnity_le
