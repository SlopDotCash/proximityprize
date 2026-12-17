/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Data.CodingTheory.ProximityGap.FarCosetExplosion
import ArkLib.Data.CodingTheory.HammingBallVolume
import ArkLib.Data.CodingTheory.ReedSolomon
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum.Prime

/-!
# Swarm 2026-12-16, lane 21: the pole-line MCA lower bound for a base-field domain

**Field.** A finite field `F` with a subfield-like `K`-algebra structure (`[Algebra K F]`), the
evaluation domain lying in the image of `K`. The numerical corollary is at
`|K| = p₀ = 3·2^30 + 1`, `|F| = p₀^6` (so `F = 𝔽_{p₀^6}` with base-field domain), `n = 2^30`,
all four prize rates.

**Statement (Crites–Stewart 2025, Theorem 3 = ABF26 Theorem 4.18, deterministic form).**
Let `a ∈ F` avoid the domain and put `u₀ = u/(x − a)`, `u₁ = −1/(x − a)` for a word `u` over `K`.
For every base polynomial `P` of degree `≤ k` agreeing with `u` on `S`, the line point
`u₀ + P(a)·u₁` agrees on `S` with the degree-`< k` polynomial `(P − P(a))/(X − a)`; and `u₁` is far
from `RS[F, D, k]` (it agrees with a degree-`< k` polynomial on at most `k` points). So every value
`P(a)` with `P` in the base list is a bad MCA scalar.

This file proves the count in the form the kernel can use at prize sizes:

* `exists_word_many_close` — averaging: some base word `u` has at least
  `|K|^(k+1)·C(n,t)·(|K|−1)^t / |K|^n` base polynomials (coefficient vectors) at distance exactly
  `t` (the Hamming-shell count is the in-tree `CodingTheory.card_filter_hammingDist_eq`);
* `pole_line_bad_scalar` / `pole_line_far` — the two facts above;
* `epsMCA_ge_pole_line` — if that count is at least `m` and `n + m²k < |F|`, a pole `a` separates
  `m` labels and `m/|F| ≤ ε_MCA(RS[F, D, k], δ)`;
* `choose_pow_le` — block superadditivity `C(b,c)^N ≤ C(Nb, Nc)` (from Vandermonde), which turns
  the `2^30`-length binomial into a single `4096`-length block checked by `decide`;
* `epsMCA_pole_ceiling_p0_sextic` (+ `_quarter`, `_eighth`, `_sixteenth`) — at `|K| = p₀`,
  `|F| = p₀^6`, `n = 2^30`: `2^-128 < ε_MCA(RS[F, D, k], t/2^30)` at
  `(k, t) = (2^29, 503054336), (2^28, 776470528), (2^27, 919601152), (2^26, 993787904)`.
  Kernel-checked (`decide` on one `4096`-block per rate); no `native_decide`;
* `epsMCA_pole_ceiling_galoisField` — non-vacuity at `GaloisField p₀ 6`.

The certified sharp values of this argument are `502,973,390 / 776,367,361 / 919,326,371 /
993,614,487` errors (probe `scripts/probes/s16_l21_certified_ceilings.py`, criterion A2); the
block form loses `80,946 / 103,167 / 274,781 / 173,417` errors.
This is an evaluation of the published theorem at parameters the repository had not tabulated, not
a new bound; it is a ceiling (MCA fails there), not a floor.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Finset
open scoped NNReal ENNReal

namespace ArkLib.ProximityGap.Frontier.S16L21Pole

/-! ## Block superadditivity of binomials -/

theorem choose_mul_choose_le (m₁ m₂ r₁ r₂ : ℕ) :
    m₁.choose r₁ * m₂.choose r₂ ≤ (m₁ + m₂).choose (r₁ + r₂) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => m₁.choose ij.1 * m₂.choose ij.2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_antidiagonal.mpr rfl : (r₁, r₂) ∈ _)

theorem choose_pow_le (b c : ℕ) : ∀ N : ℕ, b.choose c ^ N ≤ (N * b).choose (N * c)
  | 0 => by simp
  | N + 1 => by
    rw [pow_succ, add_one_mul, add_one_mul]
    exact (Nat.mul_le_mul_right _ (choose_pow_le b c N)).trans (choose_mul_choose_le _ _ _ _)

/-- The numerical heart in symbolic form: one block inequality `2·q^h ≤ C(b,c)(q−1)^c` and
`m − 1 < 2^N` give the averaging count at length `N·h + k = N·b`, `t = N·c`. -/
theorem count_of_blocks (q b c h N m k : ℕ) (hq : 1 ≤ q)
    (hX : 2 * q ^ h ≤ b.choose c * (q - 1) ^ c) (hm : m - 1 < 2 ^ N) :
    (m - 1) * q ^ (N * h + k) < q ^ (k + 1) * ((N * b).choose (N * c) * (q - 1) ^ (N * c)) := by
  have hqpos : 0 < q ^ (N * h) := pow_pos hq _
  have hqk : 0 < q ^ k := pow_pos hq _
  have h1 : (m - 1) * q ^ (N * h) < 2 ^ N * q ^ (N * h) :=
    Nat.mul_lt_mul_of_pos_right hm hqpos
  have h2 : 2 ^ N * q ^ (N * h) ≤ (N * b).choose (N * c) * (q - 1) ^ (N * c) := by
    calc 2 ^ N * q ^ (N * h) = (2 * q ^ h) ^ N := by rw [mul_pow, ← pow_mul, mul_comm h N]
      _ ≤ (b.choose c * (q - 1) ^ c) ^ N := Nat.pow_le_pow_left hX N
      _ = b.choose c ^ N * (q - 1) ^ (N * c) := by rw [mul_pow, ← pow_mul, mul_comm c N]
      _ ≤ (N * b).choose (N * c) * (q - 1) ^ (N * c) :=
          Nat.mul_le_mul_right _ (choose_pow_le b c N)
  have h3 : q ^ k ≤ q ^ (k + 1) := Nat.pow_le_pow_right hq (Nat.le_succ k)
  calc (m - 1) * q ^ (N * h + k) = ((m - 1) * q ^ (N * h)) * q ^ k := by rw [pow_add]; ring
    _ < (2 ^ N * q ^ (N * h)) * q ^ k := Nat.mul_lt_mul_of_pos_right h1 hqk
    _ ≤ ((N * b).choose (N * c) * (q - 1) ^ (N * c)) * q ^ (k + 1) :=
        Nat.mul_le_mul h2 h3
    _ = _ := mul_comm _ _

/-! ## Base polynomials and averaging -/

section Base

variable {I K F : Type} [Fintype I] [DecidableEq I]
variable [Field K] [Fintype K] [DecidableEq K] [Field F] [Fintype F] [DecidableEq F]
variable [Algebra K F]

/-- The base polynomial with coefficient vector `c`, mapped into `F[X]`. -/
noncomputable def liftPoly (k : ℕ) (c : Fin (k + 1) → K) : F[X] :=
  ∑ j : Fin (k + 1), C (algebraMap K F (c j)) * X ^ (j : ℕ)

/-- Its evaluations over `K` on the domain `d`. -/
def baseEval (k : ℕ) (d : I → K) (c : Fin (k + 1) → K) : I → K :=
  fun i => ∑ j : Fin (k + 1), c j * d i ^ (j : ℕ)

theorem liftPoly_natDegree_le (k : ℕ) (c : Fin (k + 1) → K) :
    (liftPoly (F := F) k c).natDegree ≤ k := by
  unfold liftPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.2)

theorem liftPoly_coeff (k : ℕ) (c : Fin (k + 1) → K) (j : Fin (k + 1)) :
    (liftPoly (F := F) k c).coeff j = algebraMap K F (c j) := by
  unfold liftPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    exact if_neg fun h => hb (Fin.ext h.symm)
  · simp

theorem liftPoly_injective (k : ℕ) : Function.Injective (liftPoly (F := F) (K := K) k) := by
  intro c c' h
  funext j
  have := congrArg (fun P : F[X] => P.coeff (j : ℕ)) h
  simp only [liftPoly_coeff] at this
  exact (algebraMap K F).injective this

theorem liftPoly_eval_algebraMap (k : ℕ) (c : Fin (k + 1) → K) (x : K) :
    (liftPoly (F := F) k c).eval (algebraMap K F x) =
      algebraMap K F (∑ j : Fin (k + 1), c j * x ^ (j : ℕ)) := by
  unfold liftPoly
  rw [eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- **Averaging.** Some base word has at least `|K|^(k+1)·C(n,t)(|K|−1)^t / |K|^n` coefficient
vectors at Hamming distance exactly `t`. -/
theorem exists_word_many_close [Nonempty I] (k t : ℕ) (d : I → K) :
    ∃ u : I → K, Fintype.card K ^ (k + 1) *
        ((Fintype.card I).choose t * (Fintype.card K - 1) ^ t)
      ≤ (univ.filter (fun c : Fin (k + 1) → K => hammingDist (baseEval k d c) u = t)).card
          * Fintype.card K ^ Fintype.card I := by
  classical
  set V := (Fintype.card I).choose t * (Fintype.card K - 1) ^ t with hV
  have h1 : ∀ c : Fin (k + 1) → K,
      (univ.filter (fun u : I → K => hammingDist (baseEval k d c) u = t)).card = V :=
    fun c => CodingTheory.card_filter_hammingDist_eq _ t
  have hsum : ∑ u : I → K,
      (univ.filter (fun c : Fin (k + 1) → K => hammingDist (baseEval k d c) u = t)).card
        = Fintype.card K ^ (k + 1) * V := by
    calc _ = ∑ u : I → K, ∑ c : Fin (k + 1) → K,
            (if hammingDist (baseEval k d c) u = t then 1 else 0) := by
          simp only [Finset.card_filter]
      _ = ∑ c : Fin (k + 1) → K, ∑ u : I → K,
            (if hammingDist (baseEval k d c) u = t then 1 else 0) := Finset.sum_comm
      _ = ∑ _c : Fin (k + 1) → K, V := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← h1 c, Finset.card_filter]
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            smul_eq_mul]
  by_contra hcon
  push Not at hcon
  have hlt : ∑ u : I → K,
      (univ.filter (fun c : Fin (k + 1) → K => hammingDist (baseEval k d c) u = t)).card
        * Fintype.card K ^ Fintype.card I
      < ∑ _u : I → K, Fintype.card K ^ (k + 1) * V :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun u _ => hcon u)
  rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    smul_eq_mul] at hlt
  exact lt_irrefl _ (hlt.trans_le (le_of_eq (mul_comm _ _)))

end Base

/-! ## The pole line -/

section Pole

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- **Bad scalar.** If `P` (natDegree `≤ k`, `1 ≤ k`) agrees with `U` on `S`, then the pole-line
point at `γ = P(a)` agrees on `S` with a codeword of `RS[F, D, k]`. -/
theorem pole_line_bad_scalar (D : I ↪ F) (k : ℕ) (hk : 1 ≤ k) (a : F)
    (ha : ∀ i, D i ≠ a) (U : I → F) (P : F[X]) (hP : P.natDegree ≤ k) (S : Finset I)
    (hS : ∀ i ∈ S, P.eval (D i) = U i) :
    ∃ w ∈ (ReedSolomon.code D k : Set (I → F)), ∀ i ∈ S,
      w i = U i / (D i - a) + P.eval a • (-(D i - a)⁻¹) := by
  set Q := (P - C (P.eval a)) /ₘ (X - C a) with hQ
  have hroot : IsRoot (P - C (P.eval a)) a := by simp [IsRoot]
  have hmul : (X - C a) * Q = P - C (P.eval a) := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hdeg : Q.natDegree < k := by
    rw [hQ, natDegree_divByMonic _ (monic_X_sub_C a), natDegree_sub_C, natDegree_X_sub_C]
    omega
  have hQmem : Q ∈ Polynomial.degreeLT F k := by
    rw [mem_degreeLT]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast hdeg)
  refine ⟨ReedSolomon.evalOnPoints D Q, Submodule.mem_map_of_mem hQmem, fun i hi => ?_⟩
  have hne : D i - a ≠ 0 := sub_ne_zero.mpr (ha i)
  have hev := congrArg (Polynomial.eval (D i)) hmul
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
  rw [hS i hi] at hev
  have hQi : Q.eval (D i) = (U i - P.eval a) / (D i - a) := by
    rw [eq_div_iff hne, mul_comm]; exact hev
  show Q.eval (D i) = _
  rw [smul_eq_mul, hQi]
  ring

/-- **Far direction.** `u₁ = −1/(x − a)` agrees with a codeword of `RS[F, D, k]` on at most `k`
points. -/
theorem pole_line_far (D : I ↪ F) (k : ℕ) (a : F) (ha : ∀ i, D i ≠ a) (δ : ℝ≥0)
    (hfar : (k : ℝ≥0) < (1 - δ) * Fintype.card I) :
    ProximityGap.FarCosetExplosion.FarFromCode (ReedSolomon.code D k : Set (I → F)) δ
      (fun i => -(D i - a)⁻¹) := by
  intro c hc S hS
  by_contra hall
  push Not at hall
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.mp hc
  set T : F[X] := (X - C a) * R + 1 with hT
  have hTa : T.eval a = 1 := by simp [hT]
  have hT0 : T ≠ 0 := fun h => by simp [h] at hTa
  have hTdeg : T.natDegree ≤ k := by
    rcases eq_or_ne R 0 with h0 | h0
    · simp [hT, h0]
    · have hRk : R.natDegree < k :=
        (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp hR)
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_mul_le).trans ?_
      have := natDegree_X_sub_C_le a
      omega
  have hroots : (S.image D).val ⊆ T.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [mem_roots hT0, IsRoot.def]
    have hci := hall i hi
    have hne : D i - a ≠ 0 := sub_ne_zero.mpr (ha i)
    simp only [ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk] at hci
    rw [hT, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, hci, mul_neg,
      mul_inv_cancel₀ hne, neg_add_cancel]
  have hcard := card_le_degree_of_subset_roots hroots
  rw [Finset.card_image_of_injective _ D.injective] at hcard
  have : (S.card : ℝ≥0) ≤ k := by exact_mod_cast hcard.trans hTdeg
  exact absurd (hS.trans this) (not_le.mpr hfar)

end Pole

/-! ## The count -/

section Count

variable {I K F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field K] [Fintype K] [DecidableEq K] [Field F] [Fintype F] [DecidableEq F]
variable [Algebra K F]

/-- **CS25 Theorem 3 (pole line), deterministic form.** For a domain `D = algebraMap ∘ d` inside
the image of `K`: if the averaging count beats `m − 1` and `n + m²k < |F|`, then
`m / |F| ≤ ε_MCA(RS[F, D, k], δ)` for any `δ` with `(1−δ)n ≤ n − t` and `k < (1−δ)n`. -/
theorem epsMCA_ge_pole_line (D : I ↪ F) (d : I → K) (hD : ∀ i, D i = algebraMap K F (d i))
    (k t m : ℕ) (hk : 1 ≤ k) (δ : ℝ≥0)
    (hS : (1 - δ) * (Fintype.card I : ℝ≥0) ≤ ((Fintype.card I - t : ℕ) : ℝ≥0))
    (hfar : (k : ℝ≥0) < (1 - δ) * Fintype.card I)
    (hsep : Fintype.card I + m ^ 2 * k < Fintype.card F)
    (hcount : (m - 1) * Fintype.card K ^ Fintype.card I <
      Fintype.card K ^ (k + 1) * ((Fintype.card I).choose t * (Fintype.card K - 1) ^ t)) :
    (m : ℝ≥0∞) / Fintype.card F ≤
      ProximityGap.epsMCA (F := F) (A := F) (ReedSolomon.code D k : Set (I → F)) δ := by
  classical
  -- 1. a base word with at least `m` close base polynomials
  obtain ⟨u, hu⟩ := exists_word_many_close (K := K) k t d
  set L := univ.filter (fun c : Fin (k + 1) → K => hammingDist (baseEval k d c) u = t) with hL
  have hLm : m ≤ L.card := by
    by_contra h
    push Not at h
    have : L.card * Fintype.card K ^ Fintype.card I ≤ (m - 1) * Fintype.card K ^ Fintype.card I :=
      Nat.mul_le_mul_right _ (by omega)
    exact absurd (hcount.trans_le (hu.trans this)) (lt_irrefl _)
  obtain ⟨L', hL'L, hL'card⟩ := Finset.exists_subset_card_eq hLm
  -- 2. a pole separating the labels of `L'`
  set bad : Finset F := univ.image D ∪ L'.offDiag.biUnion
    (fun pr => (liftPoly (F := F) k pr.1 - liftPoly k pr.2).roots.toFinset) with hbad
  have hbadcard : bad.card < (univ : Finset F).card := by
    rw [Finset.card_univ]
    refine lt_of_le_of_lt ?_ hsep
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by rw [Finset.card_univ])
    · refine (Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ k fun pr _ => ?_).trans ?_
      · refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
        exact (natDegree_sub_le _ _).trans
          (max_le (liftPoly_natDegree_le k _) (liftPoly_natDegree_le k _))
      · rw [smul_eq_mul, Finset.offDiag_card, hL'card, sq]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadcard
  have haD : ∀ i, D i ≠ a := fun i h =>
    ha (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
  have hsepa : ∀ c ∈ L', ∀ c' ∈ L', c ≠ c' →
      (liftPoly (F := F) k c).eval a ≠ (liftPoly (F := F) k c').eval a := by
    intro c hc c' hc' hne heq
    have hp0 : liftPoly (F := F) k c - liftPoly k c' ≠ 0 :=
      sub_ne_zero.mpr fun h => hne (liftPoly_injective k h)
    apply ha
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(c, c'), ?_, ?_⟩)
    · exact Finset.mem_offDiag.mpr ⟨hc, hc', hne⟩
    · rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, eval_sub, heq, sub_self]
  -- 3. every label is a bad scalar of the pole line
  have hsub : L'.image (fun c => (liftPoly (F := F) k c).eval a) ⊆
      univ.filter (fun γ : F => ∃ S : Finset I,
        (S.card : ℝ≥0) ≥ (1 - δ) * Fintype.card I ∧
          ∃ w ∈ (ReedSolomon.code D k : Set (I → F)), ∀ i ∈ S,
            w i = algebraMap K F (u i) / (D i - a) + γ • (-(D i - a)⁻¹)) := by
    intro γ hγ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hγ
    have hcL := (Finset.mem_filter.mp (hL'L hc)).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨univ.filter (fun i => baseEval k d c i = u i), ?_, ?_⟩
    · refine le_trans hS ?_
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset I)) (fun i => baseEval k d c i = u i)
      have hdist : (univ.filter (fun i => ¬ baseEval k d c i = u i)).card = t := hcL
      rw [Finset.card_univ] at hsplit
      have : Fintype.card I - t = (univ.filter (fun i => baseEval k d c i = u i)).card := by
        omega
      rw [this]
    · refine pole_line_bad_scalar D k hk a haD _ _ (liftPoly_natDegree_le k c) _ ?_
      intro i hi
      rw [hD i, liftPoly_eval_algebraMap]
      exact congrArg _ (Finset.mem_filter.mp hi).2
  have hcardimg : (L'.image (fun c => (liftPoly (F := F) k c).eval a)).card = m := by
    rw [Finset.card_image_of_injOn, hL'card]
    intro c hc c' hc' h
    by_contra hne
    exact hsepa c hc c' hc' hne h
  have hfarL := pole_line_far D k a haD δ hfar
  have hmain := ProximityGap.FarCosetExplosion.epsMCA_ge_far_incidence
    (F := F) (A := F) (ReedSolomon.code D k : Set (I → F)) δ
    (u₀ := fun i => algebraMap K F (u i) / (D i - a)) hfarL
  refine le_trans ?_ hmain
  gcongr
  rw [← hcardimg]
  exact_mod_cast Finset.card_le_card hsub

end Count

/-! ## The kernel-checked ceiling at `𝔽_{(3·2^30+1)^6}`, `n = 2^30`, rate `1/2` -/

set_option maxRecDepth 100000 in
/-- The prime `p₀ = 3·2^30 + 1`, the smallest prime with `2^30 ∣ p − 1`. -/
theorem p0_prime : Nat.Prime 3221225473 := by norm_num

/-- **Generic `p₀^6` ceiling from one `4096`-block.** With `N = 2^18` blocks, `n = 2^30 = N·h + k`,
`t = N·c` and the single-block inequality `2·p₀^h ≤ C(4096,c)·(p₀−1)^c`, the pole line gives
`2^-128 < ε_MCA(RS[F, D, k], t/2^30)` for every `K`-algebra `F` with `|K| = p₀`, `|F| = p₀^6`
and every length-`2^30` domain inside the image of `K`. -/
theorem epsMCA_pole_ceiling_p0_sextic_of_block {I K F : Type} [Fintype I] [Nonempty I]
    [DecidableEq I] [Field K] [Fintype K] [DecidableEq K] [Field F] [Fintype F] [DecidableEq F]
    [Algebra K F] (D : I ↪ F) (d : I → K) (hD : ∀ i, D i = algebraMap K F (d i))
    (hK : Fintype.card K = 3221225473) (hF : Fintype.card F = 3221225473 ^ 6)
    (hn : Fintype.card I = 2 ^ 30) (k h c t : ℕ) (hk : 1 ≤ k) (hkh : 2 ^ 18 * h + k = 2 ^ 30)
    (ht : 2 ^ 18 * c = t) (hkt : k + t < 2 ^ 30)
    (hblock : 2 * 3221225473 ^ h ≤ Nat.choose 4096 c * (3221225473 - 1) ^ c) :
    ((2 : ℝ≥0∞) ^ 128)⁻¹ <
      ProximityGap.epsMCA (F := F) (A := F) (ReedSolomon.code D k : Set (I → F))
        ((t : ℝ≥0) / (2 ^ 30 : ℝ≥0)) := by
  set m : ℕ := 3221225473 ^ 6 / 2 ^ 128 + 1 with hm
  have htn : t ≤ 2 ^ 30 := by omega
  have hk30 : k ≤ 2 ^ 30 := by omega
  have hδ : (1 - (t : ℝ≥0) / (2 ^ 30 : ℝ≥0)) * ((2 ^ 30 : ℕ) : ℝ≥0) = ((2 ^ 30 - t : ℕ) : ℝ≥0) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, tsub_mul, one_mul, div_mul_cancel₀ _ (by positivity),
      Nat.cast_tsub, Nat.cast_pow, Nat.cast_ofNat]
  have hle := epsMCA_ge_pole_line (K := K) D d hD k t m hk ((t : ℝ≥0) / (2 ^ 30 : ℝ≥0))
    (by rw [hn, hδ])
    (by rw [hn, hδ]; exact Nat.cast_lt.mpr (by omega))
    (by
      rw [hn, hF]
      calc 2 ^ 30 + m ^ 2 * k ≤ 2 ^ 30 + m ^ 2 * 2 ^ 30 := by gcongr
        _ < 3221225473 ^ 6 := by rw [hm]; norm_num)
    (by
      rw [hn, hK]
      have key := count_of_blocks 3221225473 4096 c h (2 ^ 18) m k (by norm_num) hblock (by
          rw [hm, Nat.add_sub_cancel]
          calc 3221225473 ^ 6 / 2 ^ 128 < 2 ^ 62 := by norm_num
            _ ≤ 2 ^ (2 ^ 18) := Nat.pow_le_pow_right (by norm_num) (by norm_num))
      rwa [hkh, show 2 ^ 18 * 4096 = 2 ^ 30 by norm_num, ht] at key)
  refine lt_of_lt_of_le ?_ hle
  rw [hF, ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [← ENNReal.div_eq_inv_mul,
    ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by simp)))]
  have hnat : 3221225473 ^ 6 < m * 2 ^ 128 := by rw [hm]; norm_num
  exact_mod_cast hnat

/-! The four rates. Each block inequality is checked by `decide` through the factorial formula
(the kernel's GMP-backed `Nat` arithmetic; no `native_decide`). Sharp certified values of the same
argument (probe criterion A2): `502,973,390 / 776,367,361 / 919,326,371 / 993,614,487`. -/

set_option maxRecDepth 100000 in
theorem block_rate_half :
    2 * 3221225473 ^ 2048 ≤ Nat.choose 4096 1919 * (3221225473 - 1) ^ 1919 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide

set_option maxRecDepth 100000 in
theorem block_rate_quarter :
    2 * 3221225473 ^ 3072 ≤ Nat.choose 4096 2962 * (3221225473 - 1) ^ 2962 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide

set_option maxRecDepth 100000 in
theorem block_rate_eighth :
    2 * 3221225473 ^ 3584 ≤ Nat.choose 4096 3508 * (3221225473 - 1) ^ 3508 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide

set_option maxRecDepth 100000 in
theorem block_rate_sixteenth :
    2 * 3221225473 ^ 3840 ≤ Nat.choose 4096 3791 * (3221225473 - 1) ^ 3791 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide

section Rates

variable {I K F : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Field K] [Fintype K]
  [DecidableEq K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]

/-- **Ceiling, `𝔽_{(3·2^30+1)^6}`, base-field domain, `n = 2^30`, rate `1/2`:**
`2^-128 < ε_MCA(RS[F, D, 2^29], 503054336/2^30)` (`≈ 0.468502`). The prime-field production
ceiling is `520,093,680/2^30` (`McaPoleFailure.production_all`). -/
theorem epsMCA_pole_ceiling_p0_sextic (D : I ↪ F) (d : I → K)
    (hD : ∀ i, D i = algebraMap K F (d i)) (hK : Fintype.card K = 3221225473)
    (hF : Fintype.card F = 3221225473 ^ 6) (hn : Fintype.card I = 2 ^ 30) :
    ((2 : ℝ≥0∞) ^ 128)⁻¹ <
      ProximityGap.epsMCA (F := F) (A := F) (ReedSolomon.code D (2 ^ 29) : Set (I → F))
        (((503054336 : ℕ) : ℝ≥0) / (2 ^ 30 : ℝ≥0)) :=
  epsMCA_pole_ceiling_p0_sextic_of_block D d hD hK hF hn (2 ^ 29) 2048 1919 503054336
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) block_rate_half

/-- Rate `1/4`: `2^-128 < ε_MCA(RS[F, D, 2^28], 776470528/2^30)` (`≈ 0.723138`). -/
theorem epsMCA_pole_ceiling_p0_sextic_quarter (D : I ↪ F) (d : I → K)
    (hD : ∀ i, D i = algebraMap K F (d i)) (hK : Fintype.card K = 3221225473)
    (hF : Fintype.card F = 3221225473 ^ 6) (hn : Fintype.card I = 2 ^ 30) :
    ((2 : ℝ≥0∞) ^ 128)⁻¹ <
      ProximityGap.epsMCA (F := F) (A := F) (ReedSolomon.code D (2 ^ 28) : Set (I → F))
        (((776470528 : ℕ) : ℝ≥0) / (2 ^ 30 : ℝ≥0)) :=
  epsMCA_pole_ceiling_p0_sextic_of_block D d hD hK hF hn (2 ^ 28) 3072 2962 776470528
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) block_rate_quarter

/-- Rate `1/8`: `2^-128 < ε_MCA(RS[F, D, 2^27], 919601152/2^30)` (`≈ 0.856445`). -/
theorem epsMCA_pole_ceiling_p0_sextic_eighth (D : I ↪ F) (d : I → K)
    (hD : ∀ i, D i = algebraMap K F (d i)) (hK : Fintype.card K = 3221225473)
    (hF : Fintype.card F = 3221225473 ^ 6) (hn : Fintype.card I = 2 ^ 30) :
    ((2 : ℝ≥0∞) ^ 128)⁻¹ <
      ProximityGap.epsMCA (F := F) (A := F) (ReedSolomon.code D (2 ^ 27) : Set (I → F))
        (((919601152 : ℕ) : ℝ≥0) / (2 ^ 30 : ℝ≥0)) :=
  epsMCA_pole_ceiling_p0_sextic_of_block D d hD hK hF hn (2 ^ 27) 3584 3508 919601152
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) block_rate_eighth

/-- Rate `1/16`: `2^-128 < ε_MCA(RS[F, D, 2^26], 993787904/2^30)` (`≈ 0.925537`). -/
theorem epsMCA_pole_ceiling_p0_sextic_sixteenth (D : I ↪ F) (d : I → K)
    (hD : ∀ i, D i = algebraMap K F (d i)) (hK : Fintype.card K = 3221225473)
    (hF : Fintype.card F = 3221225473 ^ 6) (hn : Fintype.card I = 2 ^ 30) :
    ((2 : ℝ≥0∞) ^ 128)⁻¹ <
      ProximityGap.epsMCA (F := F) (A := F) (ReedSolomon.code D (2 ^ 26) : Set (I → F))
        (((993787904 : ℕ) : ℝ≥0) / (2 ^ 30 : ℝ≥0)) :=
  epsMCA_pole_ceiling_p0_sextic_of_block D d hD hK hF hn (2 ^ 26) 3840 3791 993787904
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) block_rate_sixteenth

end Rates

/-! ## Non-vacuity: the hypotheses are met by `GaloisField p₀ 6` over `ZMod p₀` -/

section Instance

local instance : Fact (Nat.Prime 3221225473) := ⟨p0_prime⟩

noncomputable local instance : Fintype (GaloisField 3221225473 6) := Fintype.ofFinite _

open Classical in
/-- At `F = GaloisField p₀ 6 = 𝔽_{(3·2^30+1)^6}` there is a length-`2^30` domain inside the prime
subfield `𝔽_{p₀}` for which the rate-`1/2` ceiling holds. (The theorems above hold for every such
domain, in particular the smooth `μ_{2^30} ⊂ 𝔽_{p₀}^×`; this instance uses `{0, …, 2^30 − 1}`.) -/
theorem epsMCA_pole_ceiling_galoisField :
    ∃ D : Fin (2 ^ 30) ↪ GaloisField 3221225473 6,
      (∀ i, ∃ x : ZMod 3221225473, D i = algebraMap (ZMod 3221225473) _ x) ∧
      ((2 : ℝ≥0∞) ^ 128)⁻¹ <
        ProximityGap.epsMCA (F := GaloisField 3221225473 6) (A := GaloisField 3221225473 6)
          (ReedSolomon.code D (2 ^ 29) : Set (Fin (2 ^ 30) → GaloisField 3221225473 6))
          (((503054336 : ℕ) : ℝ≥0) / (2 ^ 30 : ℝ≥0)) := by
  let d : Fin (2 ^ 30) → ZMod 3221225473 := fun i => (i.val : ZMod 3221225473)
  have hd : Function.Injective d := by
    intro i j hij
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hij
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext this
  let D : Fin (2 ^ 30) ↪ GaloisField 3221225473 6 :=
    ⟨fun i => algebraMap _ _ (d i),
      (algebraMap (ZMod 3221225473) (GaloisField 3221225473 6)).injective.comp hd⟩
  refine ⟨D, fun i => ⟨d i, rfl⟩, ?_⟩
  exact epsMCA_pole_ceiling_p0_sextic (K := ZMod 3221225473) D d (fun _ => rfl)
    (ZMod.card _) (by rw [Fintype.card_eq_nat_card, GaloisField.card _ _ (by norm_num)])
    (Fintype.card_fin _)

end Instance

end ArkLib.ProximityGap.Frontier.S16L21Pole

#print axioms ArkLib.ProximityGap.Frontier.S16L21Pole.epsMCA_ge_pole_line
#print axioms ArkLib.ProximityGap.Frontier.S16L21Pole.epsMCA_pole_ceiling_p0_sextic
#print axioms ArkLib.ProximityGap.Frontier.S16L21Pole.epsMCA_pole_ceiling_p0_sextic_quarter
#print axioms ArkLib.ProximityGap.Frontier.S16L21Pole.epsMCA_pole_ceiling_p0_sextic_eighth
#print axioms ArkLib.ProximityGap.Frontier.S16L21Pole.epsMCA_pole_ceiling_p0_sextic_sixteenth
#print axioms ArkLib.ProximityGap.Frontier.S16L21Pole.epsMCA_pole_ceiling_galoisField
