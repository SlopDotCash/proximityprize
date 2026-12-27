/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ReedSolomon
import ArkLib.Data.CodingTheory.ListDecodability.SymbolMap
import ArkLib.Data.CodingTheory.InterleavedCode
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.Basic

/-! # Off-domain pole exponential Reed–Solomon lists (all `h = 2^a ≥ 1`)

Formalizes the off-domain-pole obstruction family of
`docs/research/proximity-gap/list-volume-obstruction.md` (§3–§4) and generalizes it
from `r ∈ {1, 2, 3}` (`h = 1`) to every dyadic coset pullback `h = 2^a ≥ 2`
(`D(X) = X^{2h} - θ^h` or `X (X^{2h} - θ^h)`, covering every `1 ≤ r ≤ 2h + 1`).
-/

set_option autoImplicit false

namespace ProximityGap.OffDomainPoleList

open Finset Polynomial Code
open scoped ENNReal

section PolyLoc

/-- Monic locator polynomial of a finite subset of field elements. -/
noncomputable def polyLoc {F : Type*} [CommRing F] (S : Finset F) : F[X] :=
  ∏ x ∈ S, (X - C x)

lemma polyLoc_monic {F : Type*} [CommRing F] (S : Finset F) : (polyLoc S).Monic :=
  monic_prod_X_sub_C _ _

lemma polyLoc_natDegree {F : Type*} [CommRing F] [IsDomain F] (S : Finset F) :
    (polyLoc S).natDegree = S.card := by
  unfold polyLoc
  rw [natDegree_prod _ _ (fun x _ => (monic_X_sub_C x).ne_zero)]
  simp

lemma polyLoc_eval {F : Type*} [CommRing F] (S : Finset F) (y : F) :
    (polyLoc S).eval y = ∏ x ∈ S, (y - x) := by
  simp [polyLoc, eval_prod]

lemma polyLoc_eval_eq_zero_iff {F : Type*} [Field F] (S : Finset F) (y : F) :
    (polyLoc S).eval y = 0 ↔ y ∈ S := by
  simp [polyLoc_eval, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma polyLoc_union {F : Type*} [CommRing F] [DecidableEq F]
    {A B : Finset F} (h : Disjoint A B) :
    polyLoc (A ∪ B) = polyLoc A * polyLoc B := by
  simp [polyLoc, prod_union h]

lemma polyLoc_comp_X_pow {F : Type*} [CommRing F]
    (S : Finset F) (h : ℕ) :
    (polyLoc S).comp (X ^ h) = ∏ u ∈ S, (X ^ h - C u) := by
  unfold polyLoc
  rw [Polynomial.prod_comp]
  exact prod_congr rfl fun u _ => by simp

lemma flip_ratio_beta {K : Type*} [Field K] {β θ x : K} (hβ : β ^ 2 = θ) (hx : x ≠ 0) :
    β - θ / x = (-β / x) * (β - x) := by
  subst hβ; field_simp [hx]; ring

lemma flip_ratio_neg_beta {K : Type*} [Field K] {β θ x : K} (hβ : β ^ 2 = θ) (hx : x ≠ 0) :
    -β - θ / x = -(-β / x) * (-β - x) := by
  subst hβ; field_simp [hx]; ring

lemma flip_ratio_zero {K : Type*} [Field K] {β θ x : K} (hβ : β ^ 2 = θ) (hx : x ≠ 0) :
    (0 : K) - θ / x = (-β / x) ^ 2 * ((0 : K) - x) := by
  subst hβ; field_simp [hx]; ring

lemma pow_zmod_injective {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {θ : K}
    (hord : orderOf θ = n) : Function.Injective (fun j : ZMod n => θ ^ j.val) := by
  have : NeZero n := ⟨hn.ne'⟩
  intro a b h
  apply ZMod.val_injective
  exact pow_injOn_Iio_orderOf (x := θ) (by simpa [hord] using a.val_lt)
    (by simpa [hord] using b.val_lt) h

lemma root_half_eq_neg_one {K : Type*} [Field K] {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {θ : K} (hord : orderOf θ = n) : θ ^ (n / 2) = -1 := by
  have hθn : θ ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one θ
  have hhalf_mul : 2 * (n / 2) = n := by obtain ⟨m, hm⟩ := hn_even; omega
  have hsq : (θ ^ (n / 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hhalf_mul, hθn]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one h1); omega
  · exact hm1

lemma two_ne_zero_of_even_order {K : Type*} [Field K] {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {θ : K} (hord : orderOf θ = n) : (2 : K) ≠ 0 := by
  intro h2
  have hm1 : (-1 : K) = 1 := by
    have : (-1 : K) - 1 = 0 := by linear_combination -h2
    exact sub_eq_zero.mp this
  have h1 : θ ^ (n / 2) = 1 := by rw [root_half_eq_neg_one hn_even hn4 hord, hm1]
  have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one h1)
  omega

lemma monic_eq_one_of_dvd {F : Type*} [Field F] {A B : F[X]}
    (hA : A.Monic) (hB : B.Monic) (hdeg : A.natDegree = B.natDegree) (hd : A ∣ B) : A = B := by
  obtain ⟨c, hc⟩ := hd
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; exact hB.ne_zero hc
  have hcd : c.natDegree = 0 := by
    have := natDegree_mul hA.ne_zero hc_ne; rw [← hc, hdeg] at this; omega
  have hcl : c.leadingCoeff = 1 := by
    have := congrArg leadingCoeff hc
    rw [hB.leadingCoeff, leadingCoeff_mul, hA.leadingCoeff, one_mul] at this
    exact this.symm
  have hce : c = 1 := by
    rw [eq_C_of_natDegree_eq_zero hcd]
    have : c.coeff 0 = 1 := by rw [← hcd, ← leadingCoeff, hcl]
    simp [this]
  rw [hce, mul_one] at hc; exact hc.symm

lemma poly_X_pow_sub_one_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    (X ^ n - 1 : K[X]) ≠ 0 := by
  intro h0
  have := congrArg (fun p : K[X] => p.coeff n) h0
  rw [coeff_sub, coeff_X_pow_self, coeff_one, ite_eq_right hn.ne', sub_zero, coeff_zero] at this
  exact one_ne_zero this

end PolyLoc

section Engine

open scoped Classical in
/-- General RS list lower bound from a family of `t`-subsets whose locators are pairwise
congruent modulo a monic denominator `D` of degree `d ≥ r` (`t = k + r`) with no roots on `α`. -/
theorem rs_list_lower_of_common_mod
    {I κ F : Type} [Fintype I] [Nonempty I] [Nonempty κ]
    [Field F]
    (α : I ↪ F) {k r : ℕ} (hk : 0 < k) (_hkr : k + r ≤ Fintype.card I)
    (D : F[X]) (hDm : D.Monic) (hDd : r ≤ D.natDegree) (hDnz : ∀ i : I, D.eval (α i) ≠ 0)
    (ℱ : Finset (Finset I))
    (hcard : ∀ S ∈ ℱ, S.card = k + r)
    (hdiv : ∀ S ∈ ℱ, ∀ T ∈ ℱ, D ∣ (polyLoc (S.image α) - polyLoc (T.image α))) :
    (ℱ.card : ℕ∞) ≤
      Lambda (interleavedCodeSet (κ := κ) (ReedSolomon.code α k : Set (I → F)))
        (((Fintype.card I - (k + r) : ℕ) : ℝ) / (Fintype.card I : ℝ)) := by
  classical
  have hscalar : (ℱ.card : ℕ∞) ≤
      Lambda (ReedSolomon.code α k : Set (I → F))
        (((Fintype.card I - (k + r) : ℕ) : ℝ) / (Fintype.card I : ℝ)) := by
    by_cases hE : ℱ.Nonempty
    · obtain ⟨S₀, hS₀⟩ := hE
      let P₀ := polyLoc (S₀.image α)
      let w : I → F := fun i => P₀.eval (α i) / D.eval (α i)
      let polyOf (S : Finset I) : F[X] := (P₀ - polyLoc (S.image α)) /ₘ D
      let word (S : Finset I) : I → F := fun i => (polyOf S).eval (α i)
      have hmul {S : Finset I} (hS : S ∈ ℱ) : D * polyOf S = P₀ - polyLoc (S.image α) := by
        have hrem : (P₀ - polyLoc (S.image α)) %ₘ D = 0 :=
          (modByMonic_eq_zero_iff_dvd hDm).mpr (hdiv S₀ hS₀ S hS)
        have hdm := modByMonic_add_div (P₀ - polyLoc (S.image α)) D
        rw [hrem, zero_add] at hdm
        exact hdm
      have hdeg {S : Finset I} (hS : S ∈ ℱ) : (polyOf S).natDegree < k := by
        by_cases hzero : polyOf S = 0
        · simp [hzero, hk]
        · have hsub_ne : P₀ - polyLoc (S.image α) ≠ 0 := by
            intro h0; exact hzero (by simp [polyOf, h0])
          have hc₀ : (S₀.image α).card = k + r := by
            rw [card_image_of_injective _ α.injective, hcard S₀ hS₀]
          have hcS : (S.image α).card = k + r := by
            rw [card_image_of_injective _ α.injective, hcard S hS]
          have hd₀ : P₀.natDegree = k + r := by rw [polyLoc_natDegree, hc₀]
          have hdS : (polyLoc (S.image α)).natDegree = k + r := by rw [polyLoc_natDegree, hcS]
          have hsub_le : (P₀ - polyLoc (S.image α)).natDegree ≤ k + r :=
            le_trans (natDegree_sub_le _ _) (by rw [hd₀, hdS, max_self])
          have hsub_lt : (P₀ - polyLoc (S.image α)).natDegree < k + r := by
            apply lt_of_le_of_ne hsub_le
            intro heq
            have hcoeff : (P₀ - polyLoc (S.image α)).coeff (k + r) = 0 := by
              rw [coeff_sub]
              have m₀ := (polyLoc_monic (S₀.image α)).coeff_natDegree
              have mS := (polyLoc_monic (S.image α)).coeff_natDegree
              rw [hd₀] at m₀; rw [hdS] at mS
              rw [m₀, mS, sub_self]
            have hne := leadingCoeff_ne_zero.mpr hsub_ne
            rw [leadingCoeff, heq] at hne
            exact hne hcoeff
          have hdeg_mul : (D * polyOf S).natDegree = D.natDegree + (polyOf S).natDegree :=
            natDegree_mul hDm.ne_zero hzero
          rw [hmul hS] at hdeg_mul
          omega
      have hag {S : Finset I} (hS : S ∈ ℱ) (i : I) : word S i = w i ↔ i ∈ S := by
        have hm := congrArg (eval (α i)) (hmul hS)
        simp only [eval_mul, eval_sub] at hm
        dsimp [word, w]
        rw [eq_div_iff (hDnz i), mul_comm, hm, sub_eq_self, polyLoc_eval_eq_zero_iff,
          Finset.mem_image]
        exact ⟨fun ⟨j, hj, he⟩ => α.injective he ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
      have hinj : Set.InjOn word (↑ℱ : Set (Finset I)) := by
        intro S hS T hT heq
        ext i
        exact (hag hS i).symm.trans (congrFun heq i ▸ hag hT i)
      have hsub : (↑(ℱ.image word) : Set (I → F)) ⊆
          closeCodewordsRel (ReedSolomon.code α k : Set (I → F)) w
            (((Fintype.card I - (k + r) : ℕ) : ℝ) / (Fintype.card I : ℝ)) := by
        rw [← closeCodewords_eq_closeCodewordsRel]
        intro u hu
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hu
        refine ⟨ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval _
          (hdeg hS) (fun _ => rfl), ?_⟩
        rw [mem_hammingBall_iff]
        have heq_f : univ.filter (fun i => w i = word S i) = S := by
          ext i; simp only [mem_filter, mem_univ, true_and]; exact eq_comm.trans (hag hS i)
        have hh := card_filter_add_card_filter_not (s := (univ : Finset I))
          (p := fun i => w i = word S i)
        rw [heq_f, hcard S hS, card_univ] at hh
        have hdist : (univ.filter fun i => w i ≠ word S i).card = Fintype.card I - (k + r) :=
          Nat.eq_sub_of_add_eq' hh
        have hhd : hammingDist w (word S) = (univ.filter fun i => w i ≠ word S i).card := by
          unfold hammingDist; congr 1
        exact (hhd ▸ hdist).le
      have hb := encard_le_Lambda_of_subset_closeCodewordsRel hsub
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at hb
      exact hb
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE]; simp
  exact hscalar.trans (Lambda_le_of_injective_comp (e := fun x : F => fun _ : κ => x)
    (fun _ _ h => congrFun h (Classical.arbitrary κ)) (fun _ hc _ => hc) _)

end Engine

section Reflection

/-- Pairing map on `Fin (n / 2)` for even `n`: pair `p` is `{2p, 1 - 2p}` in `ZMod n`. -/
def pairA (n : ℕ) (p : Fin (n / 2)) : ZMod n := ((2 * p.val : ℕ) : ZMod n)
def pairB (n : ℕ) (p : Fin (n / 2)) : ZMod n := (1 : ZMod n) - ((2 * p.val : ℕ) : ZMod n)

lemma pairA_injective {n : ℕ} (hn_even : Even n) : Function.Injective (pairA n) := by
  intro p q h
  have hhalf : 2 * (n / 2) = n := by obtain ⟨m, hm⟩ := hn_even; omega
  have hp : 2 * p.val < n := by have := p.isLt; omega
  have hq : 2 * q.val < n := by have := q.isLt; omega
  have : NeZero n := ⟨by obtain ⟨m, hm⟩ := hn_even; have := p.isLt; omega⟩
  have hval := congrArg ZMod.val h
  rw [pairA, pairA, ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hq] at hval
  exact Fin.ext (by omega)

lemma pairB_injective {n : ℕ} (hn_even : Even n) : Function.Injective (pairB n) := by
  intro p q h
  exact pairA_injective hn_even (sub_right_inj.mp h)

lemma pairA_ne_pairB {n : ℕ} (hn_even : Even n) (p q : Fin (n / 2)) :
    pairA n p ≠ pairB n q := by
  intro h
  have h2 : 2 ∣ n := even_iff_two_dvd.mp hn_even
  have hcast := congrArg (ZMod.castHom h2 (ZMod 2)) h
  simp only [pairA, pairB, map_sub, map_one, map_natCast] at hcast
  have hz : ((2 * p.val : ℕ) : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact dvd_mul_right 2 _
  have hz2 : ((2 * q.val : ℕ) : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact dvd_mul_right 2 _
  rw [hz, hz2, sub_zero] at hcast
  exact (by decide : (0 : ZMod 2) ≠ 1) hcast

lemma pow_pairB {K : Type*} [Field K] {n : ℕ} (hn2 : 2 ≤ n) {θ : K}
    (hord : orderOf θ = n) (p : Fin (n / 2)) :
    θ ^ (pairB n p).val = θ / θ ^ (pairA n p).val := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hθn : θ ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one θ
  have hθ_ne : θ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : n ≠ 0)] at hθn; exact zero_ne_one hθn
  have hpow_mod (a : ℕ) : θ ^ (a % n) = θ ^ a := by
    conv_rhs => rw [← Nat.div_add_mod a n, pow_add, pow_mul, hθn, one_pow, one_mul]
  have hmul : θ ^ (pairB n p).val * θ ^ (pairA n p).val = θ := by
    rw [← pow_add, ← hpow_mod, ← ZMod.val_add]
    have hsum : pairB n p + pairA n p = 1 := by dsimp [pairA, pairB]; ring
    rw [hsum, ZMod.val_one, pow_one]
  exact eq_div_of_mul_eq (pow_ne_zero _ hθ_ne) hmul

/-- Exact reflection-pair pigeonhole theorem on a cyclic group `⟨θ⟩` of even order `n ≥ 4`. -/
theorem exists_reflection_bucket {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {β θ : K} (hβ : β ^ 2 = θ) (hord : orderOf θ = n)
    (avail : Finset (Fin (n / 2)))
    {t_q : ℕ} (ht : t_q ≤ 2 * avail.card) :
    let pts (j : ZMod n) : K := θ ^ j.val
    let nsing := min t_q (2 * avail.card - t_q)
    ∃ ℱ : Finset (Finset (ZMod n)),
      2 ^ nsing ≤ (2 * n) * ℱ.card ∧
      (∀ S ∈ ℱ, S.card = t_q) ∧
      (∀ S ∈ ℱ, S ⊆ avail.biUnion fun p => {pairA n p, pairB n p}) ∧
      (∀ S ∈ ℱ, ∀ T ∈ ℱ,
        (polyLoc (S.image pts)).eval β = (polyLoc (T.image pts)).eval β ∧
        (polyLoc (S.image pts)).eval (-β) = (polyLoc (T.image pts)).eval (-β) ∧
        (polyLoc (S.image pts)).eval 0 = (polyLoc (T.image pts)).eval 0) ∧
      (∀ S ∈ ℱ, (polyLoc (S.image pts)).eval β ≠ 0) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hθn : θ ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one θ
  have hθ_ne : θ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : n ≠ 0)] at hθn; exact zero_ne_one hθn
  have hhalf_mul : 2 * (n / 2) = n := by obtain ⟨m, hm⟩ := hn_even; omega
  have hθ_half : θ ^ (n / 2) = -1 := root_half_eq_neg_one hn_even hn4 hord
  have hβn : β ^ n = -1 := by rw [← hhalf_mul, pow_mul, hβ, hθ_half]
  let pts (j : ZMod n) : K := θ ^ j.val
  have hpts_inj : Function.Injective pts := pow_zmod_injective (by omega) hord
  have hpts_ne_beta (j : ZMod n) : β - pts j ≠ 0 := by
    intro h0
    have heq : β = pts j := sub_eq_zero.mp h0
    have h1 : β ^ n = 1 := by
      rw [heq]; dsimp [pts]; rw [← pow_mul, mul_comm, pow_mul, hθn, one_pow]
    rw [hβn] at h1
    have hsq : θ ^ (n / 2) = 1 := by rw [hθ_half, h1]
    have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one hsq)
    omega
  have hpts_ne_zero (j : ZMod n) : pts j ≠ 0 := pow_ne_zero _ hθ_ne
  let nsing := min t_q (2 * avail.card - t_q)
  let ndoub := (t_q - nsing) / 2
  have hsplit : 2 * ndoub + nsing = t_q ∧ ndoub + nsing ≤ avail.card := by
    dsimp [nsing, ndoub]; omega
  obtain ⟨doub, hdoub_sub, hdoub_card⟩ := Finset.exists_subset_card_eq
    (show ndoub ≤ avail.card by omega)
  obtain ⟨sing, hsing_sub, hsing_card⟩ := Finset.exists_subset_card_eq
    (show nsing ≤ (avail \ doub).card by rw [card_sdiff_of_subset hdoub_sub, hdoub_card]; omega)
  have hds_disj : Disjoint doub sing :=
    disjoint_sdiff_self_right.mono_right hsing_sub
  have hsing_avail : sing ⊆ avail := hsing_sub.trans sdiff_subset
  let doubPts : Finset (ZMod n) := doub.biUnion fun p => {pairA n p, pairB n p}
  have hpair_disj (p q : Fin (n / 2)) (hpq : p ≠ q) :
      Disjoint ({pairA n p, pairB n p} : Finset (ZMod n)) {pairA n q, pairB n q} := by
    simp only [disjoint_left, mem_insert, mem_singleton]
    rintro x (rfl | rfl) (h | h)
    · exact hpq (pairA_injective hn_even h)
    · exact pairA_ne_pairB hn_even p q h
    · exact pairA_ne_pairB hn_even q p h.symm
    · exact hpq (pairB_injective hn_even h)
  have hdoubPts_card : doubPts.card = 2 * ndoub := by
    rw [card_biUnion (fun p _ q _ h => hpair_disj p q h)]
    have h2 : ∀ p ∈ doub, ({pairA n p, pairB n p} : Finset (ZMod n)).card = 2 :=
      fun p _ => card_pair (pairA_ne_pairB hn_even p p)
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, hdoub_card, mul_comm]
  let pick (p : Fin (n / 2)) (b : Bool) : ZMod n := if b then pairB n p else pairA n p
  let mkSet (σ : sing → Bool) : Finset (ZMod n) :=
    doubPts ∪ univ.image (fun p : sing => pick p.val (σ p))
  have hpick_inj : ∀ σ : sing → Bool, Function.Injective (fun p : sing => pick p.val (σ p)) := by
    intro σ p q h
    by_cases hp : σ p <;> by_cases hq : σ q <;> simp only [pick, hp, hq, ↓reduceIte] at h
    · exact Subtype.ext (pairB_injective hn_even h)
    · exact False.elim (pairA_ne_pairB hn_even q.val p.val h.symm)
    · exact False.elim (pairA_ne_pairB hn_even p.val q.val h)
    · exact Subtype.ext (pairA_injective hn_even h)
  have hdisj_ds (σ : sing → Bool) :
      Disjoint doubPts (univ.image fun p : sing => pick p.val (σ p)) := by
    simp only [disjoint_left, doubPts, mem_biUnion, mem_insert, mem_singleton, mem_image,
      mem_univ, true_and]
    rintro x ⟨p, hp, hx⟩ ⟨q, rfl⟩
    have hpq : p ≠ q.val := fun h => Finset.disjoint_left.mp hds_disj hp (h ▸ q.property)
    have hmem : pick q.val (σ q) ∈ ({pairA n q.val, pairB n q.val} : Finset (ZMod n)) := by
      cases σ q <;> simp [pick]
    exact Finset.disjoint_left.mp (hpair_disj p q.val hpq)
      (by simpa [mem_insert, mem_singleton] using hx) hmem
  have hmk_card (σ : sing → Bool) : (mkSet σ).card = t_q := by
    rw [card_union_of_disjoint (hdisj_ds σ), hdoubPts_card,
      card_image_of_injective _ (hpick_inj σ), card_univ, Fintype.card_coe, hsing_card, hsplit.1]
  have hmk_sub (σ : sing → Bool) :
      mkSet σ ⊆ avail.biUnion fun p => {pairA n p, pairB n p} := by
    intro x hx
    rcases mem_union.mp hx with hd | hs
    · obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hd
      exact mem_biUnion.mpr ⟨p, hdoub_sub hp, hxp⟩
    · obtain ⟨q, _, rfl⟩ := mem_image.mp hs
      exact mem_biUnion.mpr ⟨q.val, hsing_avail q.property, by cases σ q <;> simp [pick]⟩
  have hmk_inj : Function.Injective mkSet := by
    intro σ τ h
    funext q
    have hmem : pick q.val (σ q) ∈ mkSet τ := by
      rw [← h]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ q))
    rcases mem_union.mp hmem with hd | hs
    · exact False.elim (Finset.disjoint_left.mp (hdisj_ds σ) hd
        (mem_image_of_mem _ (mem_univ q)))
    · obtain ⟨q', _, hq'⟩ := mem_image.mp hs
      have hsame : q' = q := by
        by_contra hne
        have hmem1 : pick q'.val (τ q') ∈ ({pairA n q'.val, pairB n q'.val} : Finset (ZMod n)) :=
          by cases τ q' <;> simp [pick]
        have hmem2 : pick q.val (σ q) ∈ ({pairA n q.val, pairB n q.val} : Finset (ZMod n)) :=
          by cases σ q <;> simp [pick]
        exact Finset.disjoint_left.mp (hpair_disj q'.val q.val (fun he => hne (Subtype.ext he)))
          hmem1 (hq' ▸ hmem2)
      subst hsame
      cases h1 : τ q' <;> cases h2 : σ q' <;> simp only [pick, h1, h2, ↓reduceIte] at hq'
      · rfl
      · exact False.elim (pairA_ne_pairB hn_even q'.val q'.val hq')
      · exact False.elim (pairA_ne_pairB hn_even q'.val q'.val hq'.symm)
      · rfl
  let R (σ : sing → Bool) : K :=
    ∏ p : sing, if σ p then (-β / pts (pairA n p.val)) else 1
  have hR_unit (p : sing) : (-β / pts (pairA n p.val)) ^ n = -1 := by
    rw [div_pow, hn_even.neg_pow, hβn]
    have hden : (pts (pairA n p.val)) ^ n = 1 := by
      dsimp [pts]; rw [← pow_mul, mul_comm, pow_mul, hθn, one_pow]
    rw [hden, div_one]
  have hR_pow (σ : sing → Bool) : R σ ^ (2 * n) = 1 := by
    dsimp [R]
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro p _
    by_cases hp : σ p
    · simp only [hp, ↓reduceIte]
      rw [mul_comm, pow_mul, hR_unit p]; ring
    · simp [hp]
  have hR_pow_n (σ : sing → Bool) :
      ∏ p : sing, (if σ p then -(-β / pts (pairA n p.val)) else 1) = (R σ) ^ (n + 1) := by
    dsimp [R]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p _
    by_cases hp : σ p
    · simp only [hp, ↓reduceIte]
      rw [pow_succ, hR_unit p]; ring
    · simp [hp]
  let baseβ : K := (polyLoc (doubPts.image pts)).eval β *
    ∏ p : sing, (β - pts (pairA n p.val))
  let baseNβ : K := (polyLoc (doubPts.image pts)).eval (-β) *
    ∏ p : sing, (-β - pts (pairA n p.val))
  let base0 : K := (polyLoc (doubPts.image pts)).eval 0 *
    ∏ p : sing, ((0 : K) - pts (pairA n p.val))
  have hprod_eval (σ : sing → Bool) (y : K) (fac : sing → K)
      (hfac : ∀ p : sing,
        y - pts (pick p.val (σ p)) = fac p * (y - pts (pairA n p.val))) :
      (polyLoc ((mkSet σ).image pts)).eval y =
        ((polyLoc (doubPts.image pts)).eval y * ∏ p : sing, (y - pts (pairA n p.val))) *
          ∏ p : sing, fac p := by
    have hd_im : Disjoint (doubPts.image pts)
        ((univ.image (fun p : sing => pick p.val (σ p))).image pts) := by
      rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz1
      obtain ⟨b, hb, hab⟩ := mem_image.mp hz2
      exact Finset.disjoint_left.mp (hdisj_ds σ) ha (hpts_inj hab ▸ hb)
    change (polyLoc ((doubPts ∪ univ.image (fun p : sing => pick p.val (σ p))).image pts)).eval y =
      _
    rw [image_union, polyLoc_union hd_im]
    simp only [eval_mul, polyLoc_eval, Finset.image_image]
    have hprod_s : ∏ x ∈ univ.image (pts ∘ fun p : sing => pick p.val (σ p)), (y - x) =
        ∏ p : sing, (y - pts (pick p.val (σ p))) :=
      prod_image (fun p _ q _ h => hpick_inj σ (hpts_inj h))
    rw [hprod_s]
    have hp : ∏ p : sing, (y - pts (pick p.val (σ p))) =
        (∏ p : sing, (y - pts (pairA n p.val))) * ∏ p : sing, fac p := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun p _ => by rw [hfac p, mul_comm]
    rw [hp, ← mul_assoc]
  have hevβ (σ : sing → Bool) : (polyLoc ((mkSet σ).image pts)).eval β = baseβ * R σ := by
    apply hprod_eval
    intro p
    cases hp : σ p
    · simp [pick]
    · simp only [pick, ↓reduceIte]
      dsimp [pts]
      rw [pow_pairB (by omega) hord p.val]
      exact flip_ratio_beta hβ (hpts_ne_zero _)
  have hevNβ (σ : sing → Bool) :
      (polyLoc ((mkSet σ).image pts)).eval (-β) = baseNβ * (R σ) ^ (n + 1) := by
    rw [← hR_pow_n σ]
    apply hprod_eval
    intro p
    cases hp : σ p
    · simp [pick]
    · simp only [pick, ↓reduceIte]
      dsimp [pts]
      rw [pow_pairB (by omega) hord p.val]
      exact flip_ratio_neg_beta hβ (hpts_ne_zero _)
  have hev0 (σ : sing → Bool) : (polyLoc ((mkSet σ).image pts)).eval 0 = base0 * (R σ) ^ 2 := by
    have hsq_R : (R σ) ^ 2 = ∏ p : sing, (if σ p then (-β / pts (pairA n p.val)) ^ 2 else 1) := by
      dsimp [R]; rw [← Finset.prod_pow]
      exact prod_congr rfl fun p _ => by by_cases hp : σ p <;> simp [hp]
    rw [hsq_R]
    apply hprod_eval
    intro p
    cases hp : σ p
    · simp [pick]
    · simp only [pick, ↓reduceIte]
      dsimp [pts]
      rw [pow_pairB (by omega) hord p.val]
      exact flip_ratio_zero hβ (hpts_ne_zero _)
  let roots2n : Finset K := (X ^ (2 * n) - 1 : K[X]).roots.toFinset
  have hroots_card : roots2n.card ≤ 2 * n := by
    refine le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) ?_)
    exact (natDegree_sub_le _ _).trans (by simp)
  have hmaps : ∀ σ ∈ (univ : Finset (sing → Bool)), R σ ∈ roots2n := by
    intro σ _
    rw [Multiset.mem_toFinset, mem_roots (poly_X_pow_sub_one_ne_zero (by omega))]
    simp [IsRoot, hR_pow σ]
  have hroots_ne : roots2n.Nonempty := ⟨R (fun _ => false), hmaps _ (mem_univ _)⟩
  obtain ⟨r₀, _, hmax⟩ := Finset.exists_max_image roots2n
    (fun r => (univ.filter fun σ : sing → Bool => R σ = r).card) hroots_ne
  have hcnt : (univ : Finset (sing → Bool)).card ≤
      (2 * n) * (univ.filter fun σ : sing → Bool => R σ = r₀).card := by
    calc (univ : Finset (sing → Bool)).card
        = ∑ r ∈ roots2n, (univ.filter fun σ => R σ = r).card := by
          rw [← card_biUnion]
          · congr 1; ext σ; simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
            exact ⟨R σ, hmaps σ (mem_univ σ), rfl⟩
          · intro a _ b _ hab; exact Finset.disjoint_left.mpr fun σ ha hb =>
              hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
      _ ≤ ∑ _r ∈ roots2n, (univ.filter fun σ => R σ = r₀).card := sum_le_sum hmax
      _ = roots2n.card * (univ.filter fun σ => R σ = r₀).card := by rw [sum_const, smul_eq_mul]
      _ ≤ (2 * n) * (univ.filter fun σ => R σ = r₀).card := Nat.mul_le_mul_right _ hroots_card
  let fib := (univ : Finset (sing → Bool)).filter (fun σ => R σ = r₀)
  let ℱ : Finset (Finset (ZMod n)) := fib.image mkSet
  have hℱ_card : ℱ.card = fib.card := card_image_of_injective _ hmk_inj
  refine ⟨ℱ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hℱ_card]
    have hcard_u : (univ : Finset (sing → Bool)).card = 2 ^ nsing := by
      simp [hsing_card]
    exact hcard_u ▸ hcnt
  · intro S hS; obtain ⟨σ, _, rfl⟩ := mem_image.mp hS; exact hmk_card σ
  · intro S hS; obtain ⟨σ, _, rfl⟩ := mem_image.mp hS; exact hmk_sub σ
  · intro S hS T hT
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hS
    obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hT
    have hr : R σ = R τ := (mem_filter.mp hσ).2.trans (mem_filter.mp hτ).2.symm
    exact ⟨by rw [hevβ σ, hevβ τ, hr],
           by rw [hevNβ σ, hevNβ τ, hr],
           by rw [hev0 σ, hev0 τ, hr]⟩
  · intro S hS
    obtain ⟨σ, _, rfl⟩ := mem_image.mp hS
    rw [polyLoc_eval, Finset.prod_ne_zero_iff]
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact hpts_ne_beta j

end Reflection

section Families

lemma dvd_X_sq_sub_of_eval_pm {K : Type*} [Field K] {P : K[X]} {β : K}
    (hne : β ≠ -β) (h1 : P.eval β = 0) (h2 : P.eval (-β) = 0) :
    (X ^ 2 - C (β ^ 2)) ∣ P := by
  have hfac : X ^ 2 - C (β ^ 2) = (X - C β) * (X - C (-β)) := by
    simp only [map_neg, map_pow]; ring
  rw [hfac]
  have hd1 : (X - C β) ∣ P := dvd_iff_isRoot.mpr h1
  have hd2 : (X - C (-β)) ∣ P := dvd_iff_isRoot.mpr h2
  have hcop : IsCoprime (X - C β) (X - C (-β)) := by
    refine ⟨-C (β + β)⁻¹, C (β + β)⁻¹, ?_⟩
    have hsub : β + β ≠ 0 := by intro h0; exact hne (by linear_combination h0)
    have hring : -C (β + β)⁻¹ * (X - C β) + C (β + β)⁻¹ * (X - C (-β)) =
        C ((β + β)⁻¹ * (β + β)) := by
      simp only [map_mul, map_add, map_neg]; ring
    rw [hring, inv_mul_cancel₀ hsub, map_one]
  exact hcop.mul_dvd hd1 hd2

lemma dvd_X_mul_X_sq_sub {K : Type*} [Field K] {P : K[X]} {θ : K}
    (hθ : θ ≠ 0) (h1 : (X ^ 2 - C θ) ∣ P) (h0 : P.eval 0 = 0) :
    (X * (X ^ 2 - C θ)) ∣ P := by
  have hd0 : X ∣ P := by simpa using dvd_iff_isRoot.mpr h0
  have hcop : IsCoprime X (X ^ 2 - C θ) := by
    refine ⟨C θ⁻¹ * X, -C θ⁻¹, ?_⟩
    rw [show C θ⁻¹ * X * X + -C θ⁻¹ * (X ^ 2 - C θ) = C (θ⁻¹ * θ) by simp [map_mul]; ring]
    rw [inv_mul_cancel₀ hθ, map_one]
  exact hcop.mul_dvd hd0 h1

lemma dvd_of_map_dvd_monic {F K : Type*} [Field F] [Field K] (φ : F →+* K)
    {D P : F[X]} (hDm : D.Monic) (hd : D.map φ ∣ P.map φ) : D ∣ P := by
  rw [← modByMonic_eq_zero_iff_dvd hDm]
  have hrem : (P %ₘ D).map φ = 0 := by
    rw [Polynomial.map_modByMonic φ hDm, modByMonic_eq_zero_iff_dvd (hDm.map φ)]
    exact hd
  exact Polynomial.map_injective φ φ.injective (by simpa using hrem)

open scoped Classical in
/-- **Off-domain pole list lower bound, base `h = 1` (`r ∈ {1, 2, 3}`):**
Requires NO square root of `θ` in `F` for `r = 2, 3` (and uses `D = X² - θ` for `r = 1`). -/
theorem off_domain_pole_list_quad_cubic
    {κ F : Type} [Nonempty κ] [Field F]
    {n : ℕ} [NeZero n] (hn_even : Even n) (hn4 : 4 ≤ n)
    {θ : F} (hord : orderOf θ = n)
    {k r : ℕ} (hk : 0 < k) (hr : r = 1 ∨ r = 2 ∨ r = 3) (hkr : k + r < n) :
    let pts (j : ZMod n) : F := θ ^ j.val
    let α : ZMod n ↪ F := ⟨pts, pow_zmod_injective (by omega) hord⟩
    let m := min (k + r) (n - (k + r))
    ∃ L : ℕ, 2 ^ m ≤ 2 * n * L ∧
      (L : ℕ∞) ≤ Lambda (interleavedCodeSet (κ := κ) (ReedSolomon.code α k : Set (ZMod n → F)))
        (((n - (k + r) : ℕ) : ℝ) / (n : ℝ)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hθn : θ ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one θ
  have hθ_ne : θ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : n ≠ 0)] at hθn; exact zero_ne_one hθn
  have hhalf_mul : 2 * (n / 2) = n := by obtain ⟨m', hm'⟩ := hn_even; omega
  have hθ_half : θ ^ (n / 2) = -1 := root_half_eq_neg_one hn_even hn4 hord
  have hchar : (2 : F) ≠ 0 := two_ne_zero_of_even_order hn_even hn4 hord
  let fpoly : F[X] := X ^ 2 - C θ
  have hf_mon : fpoly.Monic := monic_X_pow_sub_C θ (by decide : 2 ≠ 0)
  have hf_deg : fpoly.natDegree = 2 := by
    dsimp [fpoly]; rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  let K := fpoly.SplittingField
  let φ : F →+* K := algebraMap F K
  have hsplits : (fpoly.map φ).Splits := Polynomial.SplittingField.splits fpoly
  obtain ⟨β, hβroot⟩ := hsplits.exists_eval_eq_zero
    (by rw [degree_map, degree_eq_natDegree hf_mon.ne_zero, hf_deg]; decide)
  have hβ : β ^ 2 = φ θ := by
    simpa [fpoly, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hβroot
  have hordK : orderOf (φ θ) = n :=
    (orderOf_injective φ.toMonoidHom φ.injective θ).trans hord
  have hcharK : (2 : K) ≠ 0 := two_ne_zero_of_even_order hn_even hn4 hordK
  have hβ_ne : β ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hβ
    exact hθ_ne (φ.injective (by simpa using hβ.symm))
  have hβ_ne_neg : β ≠ -β := by
    intro h
    have h2b : (2 : K) * β = 0 := by linear_combination h
    exact hcharK ((mul_eq_zero.mp h2b).resolve_right hβ_ne)
  have hβn : β ^ n = -1 := by
    rw [← hhalf_mul, pow_mul, hβ, ← map_pow, hθ_half, map_neg, map_one]
  let avail : Finset (Fin (n / 2)) := univ
  have hav_card : 2 * avail.card = n := by simp [avail, hhalf_mul]
  obtain ⟨ℱ, hℱ_lb, hℱ_card, _, hℱ_eq, _⟩ :=
    exists_reflection_bucket (K := K) hn_even hn4 hβ hordK avail (t_q := k + r) (by omega)
  let pts (j : ZMod n) : F := θ ^ j.val
  let α : ZMod n ↪ F := ⟨pts, pow_zmod_injective (by omega) hord⟩
  have hD_quad_nz (j : ZMod n) : (X ^ 2 - C θ : F[X]).eval (α j) ≠ 0 := by
    intro h0
    have hsq : (θ ^ j.val) ^ 2 = θ := by
      simpa [α, pts, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using h0
    have hsq2 : (φ (θ ^ j.val)) ^ 2 = β ^ 2 := by rw [← map_pow, hsq, hβ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
    · have h1 : β ^ n = 1 := by
        rw [← hpos, ← map_pow, ← pow_mul, mul_comm, pow_mul, hθn, one_pow, map_one]
      have h1m1 : (1 : K) = -1 := h1.symm.trans hβn
      exact hcharK (by linear_combination h1m1)
    · have h1 : (-β) ^ n = 1 := by
        rw [← hneg, ← map_pow, ← pow_mul, mul_comm, pow_mul, hθn, one_pow, map_one]
      rw [hn_even.neg_pow] at h1
      have h1m1 : (1 : K) = -1 := h1.symm.trans hβn
      exact hcharK (by linear_combination h1m1)
  have hmap_loc (S : Finset (ZMod n)) :
      (polyLoc (S.image α)).map φ = polyLoc (S.image fun j : ZMod n => (φ θ) ^ j.val) := by
    simp only [polyLoc, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    rw [prod_image (fun a _ b _ h => α.injective h),
      prod_image (fun a _ b _ h => pow_zmod_injective (by omega) hordK h)]
    exact prod_congr rfl fun j _ => by simp [α, pts, map_pow]
  have hdiv_quad (S : Finset (ZMod n)) (hS : S ∈ ℱ) (T : Finset (ZMod n)) (hT : T ∈ ℱ) :
      (X ^ 2 - C θ : F[X]) ∣ (polyLoc (S.image α) - polyLoc (T.image α)) := by
    apply dvd_of_map_dvd_monic φ hf_mon
    have hm_sub : (polyLoc (S.image α) - polyLoc (T.image α)).map φ =
        polyLoc (S.image fun j : ZMod n => (φ θ) ^ j.val) -
        polyLoc (T.image fun j : ZMod n => (φ θ) ^ j.val) := by
      rw [Polynomial.map_sub φ]
      congr 1
      · convert hmap_loc S
      · convert hmap_loc T
    rw [hm_sub]
    have heq := hℱ_eq S hS T hT
    have hm : (X ^ 2 - C θ : F[X]).map φ = X ^ 2 - C (β ^ 2) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hβ]
    rw [show (X ^ 2 - C θ : F[X]).map φ = X ^ 2 - C (β ^ 2) from hm]
    exact dvd_X_sq_sub_of_eval_pm hβ_ne_neg
      (by rw [eval_sub, heq.1, sub_self]) (by rw [eval_sub, heq.2.1, sub_self])
  refine ⟨ℱ.card, ?_, ?_⟩
  · simpa [hav_card] using hℱ_lb
  · rcases hr with rfl | rfl | rfl
    · have hb := rs_list_lower_of_common_mod (κ := κ) α hk (by simpa [ZMod.card] using hkr.le)
        (X ^ 2 - C θ) hf_mon (by rw [show X ^ 2 - C θ = fpoly from rfl, hf_deg]; decide)
        hD_quad_nz ℱ hℱ_card hdiv_quad
      simpa [ZMod.card] using hb
    · have hb := rs_list_lower_of_common_mod (κ := κ) α hk (by simpa [ZMod.card] using hkr.le)
        (X ^ 2 - C θ) hf_mon (by rw [show X ^ 2 - C θ = fpoly from rfl, hf_deg])
        hD_quad_nz ℱ hℱ_card hdiv_quad
      simpa [ZMod.card] using hb
    · have hD3m : (X * (X ^ 2 - C θ) : F[X]).Monic := monic_X.mul hf_mon
      have hD3d : 3 ≤ (X * (X ^ 2 - C θ) : F[X]).natDegree := by
        rw [natDegree_mul X_ne_zero hf_mon.ne_zero, natDegree_X, hf_deg]
      have hD3nz (j : ZMod n) : (X * (X ^ 2 - C θ) : F[X]).eval (α j) ≠ 0 := by
        rw [eval_mul, eval_X]
        exact mul_ne_zero (pow_ne_zero _ hθ_ne) (hD_quad_nz j)
      have hb := rs_list_lower_of_common_mod (κ := κ) α hk (by simpa [ZMod.card] using hkr.le)
        (X * (X ^ 2 - C θ)) hD3m hD3d hD3nz ℱ hℱ_card (fun S hS T hT => by
          apply dvd_of_map_dvd_monic φ hD3m
          rw [Polynomial.map_sub, hmap_loc S, hmap_loc T]
          have heq := hℱ_eq S hS T hT
          have hm : (X * (X ^ 2 - C θ) : F[X]).map φ = X * (X ^ 2 - C (φ θ)) := by simp
          rw [hm]
          have hφθ_ne : φ θ ≠ 0 := by
            intro h0; exact hθ_ne (φ.injective (by simpa using h0))
          apply dvd_X_mul_X_sq_sub hφθ_ne
          · have hsub_eq : (X ^ 2 - C (φ θ) : K[X]) = X ^ 2 - C (β ^ 2) := by rw [hβ]
            rw [hsub_eq]
            exact dvd_X_sq_sub_of_eval_pm hβ_ne_neg
              (by rw [eval_sub, heq.1, sub_self]) (by rw [eval_sub, heq.2.1, sub_self])
          · rw [eval_sub, heq.2.2, sub_self])
      simpa [ZMod.card] using hb

open scoped Classical in
/-- **Linear row (`r = 1`, `D = X - β`) when `β ∈ F` satisfies `β² = θ`.** -/
theorem off_domain_pole_list_linear
    {κ F : Type} [Nonempty κ] [Field F]
    {n : ℕ} [NeZero n] (hn_even : Even n) (hn4 : 4 ≤ n)
    {β θ : F} (hβ : β ^ 2 = θ) (hord : orderOf θ = n)
    {k : ℕ} (hk : 0 < k) (hk1 : k + 1 < n) :
    let pts (j : ZMod n) : F := θ ^ j.val
    let α : ZMod n ↪ F := ⟨pts, pow_zmod_injective (by omega) hord⟩
    let m := min (k + 1) (n - (k + 1))
    ∃ L : ℕ, 2 ^ m ≤ 2 * n * L ∧
      (L : ℕ∞) ≤ Lambda (interleavedCodeSet (κ := κ) (ReedSolomon.code α k : Set (ZMod n → F)))
        (((n - (k + 1) : ℕ) : ℝ) / (n : ℝ)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hhalf_mul : 2 * (n / 2) = n := by obtain ⟨m', hm'⟩ := hn_even; omega
  have hθn : θ ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one θ
  have hθ_half : θ ^ (n / 2) = -1 := root_half_eq_neg_one hn_even hn4 hord
  have hβn : β ^ n = -1 := by rw [← hhalf_mul, pow_mul, hβ, hθ_half]
  let avail : Finset (Fin (n / 2)) := univ
  have hav_card : 2 * avail.card = n := by simp [avail, hhalf_mul]
  obtain ⟨ℱ, hℱ_lb, hℱ_card, _, hℱ_eq, _⟩ :=
    exists_reflection_bucket (K := F) hn_even hn4 hβ hord avail (t_q := k + 1) (by omega)
  let pts (j : ZMod n) : F := θ ^ j.val
  let α : ZMod n ↪ F := ⟨pts, pow_zmod_injective (by omega) hord⟩
  have hDnz (j : ZMod n) : (X - C β : F[X]).eval (α j) ≠ 0 := by
    intro h0
    have heq : θ ^ j.val = β := sub_eq_zero.mp (by simpa [α, pts] using h0)
    have h1 : β ^ n = 1 := by rw [← heq, ← pow_mul, mul_comm, pow_mul, hθn, one_pow]
    rw [hβn] at h1
    have hsq : θ ^ (n / 2) = 1 := by rw [hθ_half, h1]
    have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one hsq)
    omega
  refine ⟨ℱ.card, by simpa [hav_card] using hℱ_lb, ?_⟩
  have hb := rs_list_lower_of_common_mod (κ := κ) α hk (by simpa [ZMod.card] using hk1.le)
    (X - C β) (monic_X_sub_C β) (by simp) hDnz ℱ hℱ_card (fun S hS T hT => by
      rw [dvd_iff_isRoot, IsRoot, eval_sub]
      have heq := (hℱ_eq S hS T hT).1
      simpa [α, pts] using sub_eq_zero.mpr heq)
  simpa [ZMod.card] using hb

open scoped Classical in
/-- **NEW Generalized `j ≥ 1` Dyadic Coset-Pullback Off-Domain Pole Family:**
For ANY even `h ≥ 2` dividing `n` with `n / h` even and `4 ≤ n / h`, ANY field `F`
containing a primitive `n`-th root `θ` (NO square root required!), ANY `k ≥ 1`, and
`1 ≤ r ≤ 2 * h + 1` with `k + r < n`, lifting `μ_h`-cosets from `μ_{n/h}` yields an
exponential list family for `D(X) = X^{2h} - θ^h` (`r ≤ 2h`) or `X (X^{2h} - θ^h)`
(`r = 2h + 1`). -/
theorem off_domain_pole_list_pullback
    {κ F : Type} [Nonempty κ] [Field F]
    {n h : ℕ} [NeZero n] (hh_even : Even h) (hh2 : 2 ≤ h) (hdvd : h ∣ n)
    (hq_even : Even (n / h)) (hq4 : 4 ≤ n / h)
    {θ : F} (hord : orderOf θ = n)
    {k r : ℕ} (hk : 0 < k) (hr_pos : 1 ≤ r) (hr_le : r ≤ 2 * h + 1)
    (ht_bound : (k + r) - (k + r) % h ≤ h * (n / h - 2 * (if (k + r) % h = 0 then 0 else 1)))
    (hkr : k + r < n) :
    let n_q := n / h
    let r_fix := (k + r) % h
    let t_q := (k + r) / h
    let avail_cnt := n_q / 2 - (if r_fix = 0 then 0 else 1)
    let m_q := min t_q (2 * avail_cnt - t_q)
    let pts (j : ZMod n) : F := θ ^ j.val
    let α : ZMod n ↪ F := ⟨pts, pow_zmod_injective (by
      have := Nat.mul_div_cancel' hdvd; nlinarith) hord⟩
    ∃ L : ℕ, 2 ^ m_q ≤ (2 * n_q) * L ∧
      (L : ℕ∞) ≤ Lambda (interleavedCodeSet (κ := κ) (ReedSolomon.code α k : Set (ZMod n → F)))
        (((n - (k + r) : ℕ) : ℝ) / (n : ℝ)) := by
  classical
  set n_q := n / h with hn_q_def
  have hmul_nh : h * n_q = n := Nat.mul_div_cancel' hdvd
  have hn_pos : 0 < n := by nlinarith
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero n_q := ⟨by omega⟩
  have hθn : θ ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one θ
  have hθ_ne : θ ≠ 0 := by
    intro h0; rw [h0, zero_pow hn_pos.ne'] at hθn; exact zero_ne_one hθn
  set θ_q : F := θ ^ h with hθ_q_def
  have hord_q : orderOf θ_q = n_q := by
    rw [hθ_q_def, orderOf_pow_of_dvd (by omega : h ≠ 0) (by rw [hord]; exact hdvd), hord]
  set β_q : F := θ ^ (h / 2) with hβ_q_def
  have hβ_q : β_q ^ 2 = θ_q := by
    rw [hβ_q_def, hθ_q_def, ← pow_mul, mul_comm]
    congr 1; obtain ⟨c, hc⟩ := hh_even; omega
  have hq_half_mul : 2 * (n_q / 2) = n_q := by obtain ⟨c, hc⟩ := hq_even; omega
  have hθq_half : θ_q ^ (n_q / 2) = -1 := root_half_eq_neg_one hq_even hq4 hord_q
  have hβq_n : β_q ^ n_q = -1 := by rw [← hq_half_mul, pow_mul, hβ_q, hθq_half]
  have hchar : (2 : F) ≠ 0 := two_ne_zero_of_even_order hq_even hq4 hord_q
  have hβq_ne : β_q ≠ 0 := pow_ne_zero _ hθ_ne
  have hβq_ne_neg : β_q ≠ -β_q := by
    intro heq
    have : (2 : F) * β_q = 0 := by linear_combination heq
    exact hchar ((mul_eq_zero.mp this).resolve_right hβq_ne)
  set r_fix := (k + r) % h with hr_fix_def
  set t_q := (k + r) / h with ht_q_def
  have ht_decomp : h * t_q + r_fix = k + r := Nat.div_add_mod (k + r) h
  let avail : Finset (Fin (n_q / 2)) :=
    if r_fix = 0 then univ else univ.erase ⟨0, by omega⟩
  have hav_card : avail.card = n_q / 2 - (if r_fix = 0 then 0 else 1) := by
    by_cases hr0 : r_fix = 0
    · simp [avail, hr0]
    · simp [avail, hr0, card_erase_of_mem]
  have htq_le : t_q ≤ 2 * avail.card := by
    have h2 : h * t_q ≤ h * (n_q - 2 * (if r_fix = 0 then 0 else 1)) := by
      have : k + r - r_fix = h * t_q := by omega
      exact this ▸ ht_bound
    have h3 : t_q ≤ n_q - 2 * (if r_fix = 0 then 0 else 1) :=
      Nat.le_of_mul_le_mul_left h2 (by omega)
    rw [hav_card]; omega
  obtain ⟨ℱ_q, hℱ_lb, hℱ_card, hℱ_sub, hℱ_eq, _⟩ :=
    exists_reflection_bucket (K := F) hq_even hq4 hβ_q hord_q avail htq_le
  let coset (j : ZMod n_q) : Finset (ZMod n) :=
    (univ : Finset (Fin h)).image fun s => ((j.val + s.val * n_q : ℕ) : ZMod n)
  have hcoset_inj (j : ZMod n_q) :
      Function.Injective (fun s : Fin h => ((j.val + s.val * n_q : ℕ) : ZMod n)) := by
    intro s₁ s₂ heq
    have hv := congrArg ZMod.val heq
    have hlt1 : j.val + s₁.val * n_q < n := by
      calc j.val + s₁.val * n_q < n_q + s₁.val * n_q := Nat.add_lt_add_right j.val_lt _
        _ = (s₁.val + 1) * n_q := by ring
        _ ≤ h * n_q := Nat.mul_le_mul_right n_q s₁.isLt
        _ = n := hmul_nh
    have hlt2 : j.val + s₂.val * n_q < n := by
      calc j.val + s₂.val * n_q < n_q + s₂.val * n_q := Nat.add_lt_add_right j.val_lt _
        _ = (s₂.val + 1) * n_q := by ring
        _ ≤ h * n_q := Nat.mul_le_mul_right n_q s₂.isLt
        _ = n := hmul_nh
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n_q) (Nat.add_left_cancel hv))
  have hcoset_card (j : ZMod n_q) : (coset j).card = h := by
    rw [card_image_of_injective _ (hcoset_inj j), card_univ, Fintype.card_fin]
  have hcoset_disj {j₁ j₂ : ZMod n_q} (hne : j₁ ≠ j₂) : Disjoint (coset j₁) (coset j₂) := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨s₁, _, rfl⟩ := mem_image.mp hx₁
    obtain ⟨s₂, _, heq⟩ := mem_image.mp hx₂
    have hv := congrArg ZMod.val heq
    have hlt1 : j₁.val + s₁.val * n_q < n := by have := j₁.val_lt; have := s₁.isLt; nlinarith
    have hlt2 : j₂.val + s₂.val * n_q < n := by have := j₂.val_lt; have := s₂.isLt; nlinarith
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    apply hne; apply ZMod.val_injective
    have hm1 := congrArg (· % n_q) hv
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₁.val_lt,
      Nat.mod_eq_of_lt j₂.val_lt] at hm1
    exact hm1.symm
  let pts (j : ZMod n) : F := θ ^ j.val
  let α : ZMod n ↪ F := ⟨pts, pow_zmod_injective hn_pos hord⟩
  let pts_q (j : ZMod n_q) : F := θ_q ^ j.val
  have hloc_coset (j : ZMod n_q) :
      polyLoc ((coset j).image α) = X ^ h - C (pts_q j) := by
    apply monic_eq_one_of_dvd (polyLoc_monic _) (monic_X_pow_sub_C _ (by omega))
    · rw [polyLoc_natDegree, card_image_of_injective _ α.injective, hcoset_card,
        natDegree_sub_eq_left_of_natDegree_lt (by simp [show 0 < h by omega]), natDegree_X_pow]
    · unfold polyLoc
      refine Finset.prod_dvd_of_coprime
        (fun x _ y _ hxy => Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy))) (fun x hx => ?_)
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨s, _, rfl⟩ := mem_image.mp hy
      have hlt : j.val + s.val * n_q < n := by
        calc j.val + s.val * n_q < n_q + s.val * n_q := Nat.add_lt_add_right j.val_lt _
          _ = (s.val + 1) * n_q := by ring
          _ ≤ h * n_q := Nat.mul_le_mul_right n_q s.isLt
          _ = n := hmul_nh
      rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
      dsimp [α, pts, pts_q]
      rw [hθ_q_def, ZMod.val_natCast_of_lt hlt, ← pow_mul, ← pow_mul,
        show (j.val + s.val * n_q) * h = h * j.val + n * s.val by rw [← hmul_nh]; ring,
        pow_add, pow_mul θ n s.val, hθn, one_pow, mul_one]
  let p0_pool : Finset (ZMod n) :=
    if r_fix = 0 then ∅ else coset (pairA n_q ⟨0, by omega⟩) ∪ coset (pairB n_q ⟨0, by omega⟩)
  have hrfix_le_pool : r_fix ≤ p0_pool.card := by
    by_cases hr0 : r_fix = 0
    · simp [p0_pool, hr0]
    · simp only [p0_pool, hr0, ↓reduceIte]
      rw [card_union_of_disjoint (hcoset_disj (pairA_ne_pairB hq_even _ _)),
        hcoset_card, hcoset_card]
      have := Nat.mod_lt (k + r) (by omega : 0 < h)
      omega
  obtain ⟨fixSet, hfix_sub, hfix_card⟩ := Finset.exists_subset_card_eq hrfix_le_pool
  have hfix_disj (S : Finset (ZMod n_q)) (hS : S ∈ ℱ_q) :
      Disjoint fixSet (S.biUnion coset) := by
    by_cases hr0 : r_fix = 0
    · have : fixSet = ∅ := card_eq_zero.mp (by rw [hfix_card, hr0])
      simp [this]
    · rw [disjoint_left]
      intro x hxf hxs
      have hxp := hfix_sub hxf
      simp only [p0_pool, hr0, ↓reduceIte, mem_union] at hxp
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hxs
      have hj_av := hℱ_sub S hS hj
      obtain ⟨p, hp, hjp⟩ := mem_biUnion.mp hj_av
      have hp0 : p ≠ ⟨0, by omega⟩ := by
        have hp' : p ∈ univ.erase ⟨0, by omega⟩ := by
          dsimp only [avail] at hp; rwa [ite_eq_right hr0] at hp
        exact (mem_erase.mp hp').1
      have hne2 : pairA n_q ⟨0, by omega⟩ ≠ j ∧ pairB n_q ⟨0, by omega⟩ ≠ j := by
        simp only [mem_insert, mem_singleton] at hjp
        rcases hjp with rfl | rfl
        · exact ⟨fun e => hp0.symm (pairA_injective hq_even e),
                 fun e => pairA_ne_pairB hq_even p ⟨0, by omega⟩ e.symm⟩
        · exact ⟨fun e => pairA_ne_pairB hq_even ⟨0, by omega⟩ p e,
                 fun e => hp0.symm (pairB_injective hq_even e)⟩
      rcases hxp with hxA | hxB
      · exact Finset.disjoint_left.mp (hcoset_disj hne2.1) hxA hxj
      · exact Finset.disjoint_left.mp (hcoset_disj hne2.2) hxB hxj
  let lift (S : Finset (ZMod n_q)) : Finset (ZMod n) := fixSet ∪ S.biUnion coset
  have hlift_card (S : Finset (ZMod n_q)) (hS : S ∈ ℱ_q) : (lift S).card = k + r := by
    rw [card_union_of_disjoint (hfix_disj S hS), hfix_card,
      card_biUnion (fun a _ b _ h => hcoset_disj h)]
    have hs : ∑ j ∈ S, (coset j).card = S.card * h := by
      rw [sum_congr rfl (fun j _ => hcoset_card j), sum_const, smul_eq_mul]
    rw [hs, hℱ_card S hS, mul_comm, add_comm, ht_decomp]
  have hlift_inj : Set.InjOn lift (↑ℱ_q : Set (Finset (ZMod n_q))) := by
    intro S hS T hT heq
    ext j
    constructor
    · intro hj
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hcoset_card j]; omega : 0 < (coset j).card)
      have hmem : x ∈ lift T := heq ▸ mem_union_right _ (mem_biUnion.mpr ⟨j, hj, hx⟩)
      rcases mem_union.mp hmem with hxf | hxs
      · exact False.elim (Finset.disjoint_left.mp (hfix_disj S hS) hxf
          (mem_biUnion.mpr ⟨j, hj, hx⟩))
      · obtain ⟨j', hj', hxj'⟩ := mem_biUnion.mp hxs
        by_cases hjj : j = j'
        · exact hjj ▸ hj'
        · exact False.elim (Finset.disjoint_left.mp (hcoset_disj hjj) hx hxj')
    · intro hj
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hcoset_card j]; omega : 0 < (coset j).card)
      have hmem : x ∈ lift S := heq.symm ▸ mem_union_right _ (mem_biUnion.mpr ⟨j, hj, hx⟩)
      rcases mem_union.mp hmem with hxf | hxs
      · exact False.elim (Finset.disjoint_left.mp (hfix_disj T hT) hxf
          (mem_biUnion.mpr ⟨j, hj, hx⟩))
      · obtain ⟨j', hj', hxj'⟩ := mem_biUnion.mp hxs
        by_cases hjj : j = j'
        · exact hjj ▸ hj'
        · exact False.elim (Finset.disjoint_left.mp (hcoset_disj hjj) hx hxj')
  have hloc_lift (S : Finset (ZMod n_q)) (hS : S ∈ ℱ_q) :
      polyLoc ((lift S).image α) =
        polyLoc (fixSet.image α) * (polyLoc (S.image pts_q)).comp (X ^ h) := by
    have hd_im : Disjoint (fixSet.image α) ((S.biUnion coset).image α) := by
      rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz1
      obtain ⟨b, hb, hab⟩ := mem_image.mp hz2
      exact Finset.disjoint_left.mp (hfix_disj S hS) ha (α.injective hab ▸ hb)
    dsimp only [lift]
    rw [image_union, polyLoc_union hd_im]
    congr 1
    have him_bi : (S.biUnion coset).image α = S.biUnion fun j => (coset j).image α := by
      ext z; simp only [mem_image, mem_biUnion]
      exact ⟨fun ⟨x, ⟨j, hj, hx⟩, hz⟩ => ⟨j, hj, x, hx, hz⟩,
             fun ⟨j, hj, x, hx, hz⟩ => ⟨x, ⟨j, hj, hx⟩, hz⟩⟩
    rw [him_bi]
    have hprod_u : polyLoc (S.biUnion fun j => (coset j).image α) =
        ∏ j ∈ S, polyLoc ((coset j).image α) := by
      unfold polyLoc
      exact Finset.prod_biUnion (fun a _ b _ h => by
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro z hz1 hz2
        obtain ⟨x1, hx1, rfl⟩ := mem_image.mp hz1
        obtain ⟨x2, hx2, hx12⟩ := mem_image.mp hz2
        exact Finset.disjoint_left.mp (hcoset_disj h) hx1 (α.injective hx12 ▸ hx2))
    rw [hprod_u, polyLoc_comp_X_pow,
      prod_image (fun a _ b _ heq => pow_zmod_injective (by omega) hord_q heq)]
    exact prod_congr rfl fun j _ => hloc_coset j
  have hDq_nz (x : ZMod n) : (X ^ (2 * h) - C θ_q : F[X]).eval (α x) ≠ 0 := by
    intro h0
    have hsq : ((α x) ^ h) ^ 2 = β_q ^ 2 := by
      have : (α x) ^ (2 * h) = θ_q := by
        simpa [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using h0
      rw [hβ_q, ← pow_mul, mul_comm, this]
    have hpow_nq : ((α x) ^ h) ^ n_q = 1 := by
      dsimp [α, pts]
      rw [← pow_mul, ← pow_mul, hmul_nh, mul_comm, pow_mul, hθn, one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · rw [hpos, hβq_n] at hpow_nq
      exact hchar (by linear_combination -hpow_nq)
    · have : (-β_q) ^ n_q = 1 := by rw [← hneg, hpow_nq]
      rw [hq_even.neg_pow, hβq_n] at this
      exact hchar (by linear_combination -this)
  let ℱ := ℱ_q.image lift
  have hℱ_sz : ℱ.card = ℱ_q.card := card_image_of_injOn hlift_inj
  refine ⟨ℱ.card, ?_, ?_⟩
  · rw [hℱ_sz]; simpa [hav_card] using hℱ_lb
  · by_cases hr2h : r ≤ 2 * h
    · let D : F[X] := X ^ (2 * h) - C θ_q
      have hDm : D.Monic := monic_X_pow_sub_C _ (by omega)
      have hDd : r ≤ D.natDegree := by
        dsimp [D]
        rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [show 0 < 2 * h by omega]),
          natDegree_X_pow]
        exact hr2h
      have hb := rs_list_lower_of_common_mod (κ := κ) α hk (by simpa [ZMod.card] using hkr.le)
        D hDm hDd hDq_nz ℱ
        (fun T hT => by obtain ⟨S, hS, rfl⟩ := mem_image.mp hT; exact hlift_card S hS)
        (fun T₁ hT₁ T₂ hT₂ => by
          obtain ⟨S₁, hS₁, rfl⟩ := mem_image.mp hT₁
          obtain ⟨S₂, hS₂, rfl⟩ := mem_image.mp hT₂
          rw [hloc_lift S₁ hS₁, hloc_lift S₂ hS₂, ← mul_sub]
          refine dvd_mul_of_dvd_right ?_ _
          have heq := hℱ_eq S₁ hS₁ S₂ hS₂
          have hd_y : (X ^ 2 - C (β_q ^ 2) : F[X]) ∣
              (polyLoc (S₁.image pts_q) - polyLoc (S₂.image pts_q)) :=
            dvd_X_sq_sub_of_eval_pm hβq_ne_neg
              (by rw [eval_sub, heq.1, sub_self]) (by rw [eval_sub, heq.2.1, sub_self])
          obtain ⟨q, hq⟩ := hd_y
          refine ⟨q.comp (X ^ h), ?_⟩
          have hc := congrArg (fun p : F[X] => p.comp (X ^ h)) hq
          simp only [sub_comp, mul_comp, pow_comp, X_comp, C_comp, ← pow_mul, hβ_q,
            mul_comm h 2] at hc
          exact hc)
      simpa [ZMod.card] using hb
    · have hr_eq : r = 2 * h + 1 := by omega
      let D : F[X] := X * (X ^ (2 * h) - C θ_q)
      have hDm : D.Monic := monic_X.mul (monic_X_pow_sub_C _ (by omega))
      have hDd : r ≤ D.natDegree := by
        dsimp [D]
        rw [natDegree_mul X_ne_zero (monic_X_pow_sub_C _ (by omega)).ne_zero,
          natDegree_X, natDegree_sub_eq_left_of_natDegree_lt (by simp [show 0 < 2 * h by omega]),
          natDegree_X_pow]
        omega
      have hDnz (x : ZMod n) : D.eval (α x) ≠ 0 := by
        dsimp [D]; rw [eval_mul, eval_X]
        exact mul_ne_zero (pow_ne_zero _ hθ_ne) (hDq_nz x)
      have hb := rs_list_lower_of_common_mod (κ := κ) α hk (by simpa [ZMod.card] using hkr.le)
        D hDm hDd hDnz ℱ
        (fun T hT => by obtain ⟨S, hS, rfl⟩ := mem_image.mp hT; exact hlift_card S hS)
        (fun T₁ hT₁ T₂ hT₂ => by
          obtain ⟨S₁, hS₁, rfl⟩ := mem_image.mp hT₁
          obtain ⟨S₂, hS₂, rfl⟩ := mem_image.mp hT₂
          rw [hloc_lift S₁ hS₁, hloc_lift S₂ hS₂, ← mul_sub]
          refine dvd_mul_of_dvd_right ?_ _
          have heq := hℱ_eq S₁ hS₁ S₂ hS₂
          have hd1 : (X ^ 2 - C (β_q ^ 2) : F[X]) ∣
              (polyLoc (S₁.image pts_q) - polyLoc (S₂.image pts_q)) :=
            dvd_X_sq_sub_of_eval_pm hβq_ne_neg
              (by rw [eval_sub, heq.1, sub_self]) (by rw [eval_sub, heq.2.1, sub_self])
          have hd_y : (X * (X ^ 2 - C θ_q) : F[X]) ∣
              (polyLoc (S₁.image pts_q) - polyLoc (S₂.image pts_q)) :=
            dvd_X_mul_X_sq_sub (pow_ne_zero _ hθ_ne) (hβ_q ▸ hd1)
              (by rw [eval_sub, heq.2.2, sub_self])
          obtain ⟨q, hq⟩ := hd_y
          refine ⟨X ^ (h - 1) * q.comp (X ^ h), ?_⟩
          have hc := congrArg (fun p : F[X] => p.comp (X ^ h)) hq
          simp only [sub_comp, mul_comp, pow_comp, X_comp, C_comp, ← pow_mul,
            mul_comm h 2] at hc
          have hxh : X ^ h = (X : F[X]) * X ^ (h - 1) := by
            conv_lhs => rw [show h = 1 + (h - 1) by omega, pow_add, pow_one]
          rw [hc, hxh]; dsimp [D]; ring)
      simpa [ZMod.card] using hb

end Families

section SyndromeNonSplit

/-- Exact geometric-sum identity for a single pole `z ∉ μ_n`:
`∑_{j ∈ ZMod n} (θ^j)^{i+1} / (θ^j - z) = n * z^i / (1 - z^n)` for `0 ≤ i < n`. -/
theorem syndrome_pole_sum {F : Type*} [Field F] {n : ℕ} [NeZero n] (hn : 0 < n)
    {θ z : F} (hord : orderOf θ = n) (hz_out : z ^ n ≠ 1) {i : ℕ} (hi : i < n) :
    ∑ j : ZMod n, (θ ^ j.val) ^ (i + 1) / (θ ^ j.val - z) =
      (n : F) * z ^ i / (1 - z ^ n) := by
  classical
  have hθn : θ ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one θ
  have hne (j : ZMod n) : θ ^ j.val - z ≠ 0 := by
    intro h0
    have heq : θ ^ j.val = z := sub_eq_zero.mp h0
    exact hz_out (by rw [← heq, ← pow_mul, mul_comm, pow_mul, hθn, one_pow])
  induction i with
  | zero =>
    have hlog : ∑ j : ZMod n, (1 : F) / (z - θ ^ j.val) =
        (n : F) * z ^ (n - 1) / (z ^ n - 1) := by
      let G : Finset F := univ.image (fun j : ZMod n => θ ^ j.val)
      have hinj : Function.Injective (fun j : ZMod n => θ ^ j.val) :=
        pow_zmod_injective hn hord
      have hfac : (∏ x ∈ G, (X - C x) : F[X]) = X ^ n - 1 := by
        apply monic_eq_one_of_dvd (monic_prod_X_sub_C _ _) (monic_X_pow_sub_C 1 hn.ne')
        · rw [show (∏ x ∈ G, (X - C x) : F[X]) = polyLoc G from rfl, polyLoc_natDegree,
            card_image_of_injective _ hinj, card_univ, ZMod.card,
            natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X_pow]; exact hn),
            natDegree_X_pow]
        · exact Finset.prod_dvd_of_coprime
            (fun x _ y _ h => Polynomial.isCoprime_X_sub_C_of_isUnit_sub
              (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)))
            (fun x hx => by
              obtain ⟨j, _, rfl⟩ := mem_image.mp hx
              rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_C,
                ← pow_mul, mul_comm, pow_mul, hθn, one_pow, sub_self])
      have hderiv := congrArg (fun p : F[X] => p.derivative.eval z) hfac
      have hprod_d : (∏ x ∈ G, (X - C x) : F[X]).derivative.eval z =
          ∑ x ∈ G, ∏ y ∈ G.erase x, (z - y) := by
        rw [Polynomial.derivative_prod_finset]
        change evalRingHom z (∑ a ∈ G, (∏ b ∈ G.erase a, (X - C b)) * derivative (X - C a)) = _
        rw [map_sum]
        apply sum_congr rfl; intro x _
        simp only [coe_evalRingHom, derivative_sub, derivative_X, derivative_C,
          sub_zero, mul_one, eval_prod, eval_sub, eval_X, eval_C]
      rw [hprod_d, derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul,
        eval_C, eval_pow, eval_X] at hderiv
      have hev : ∏ x ∈ G, (z - x) = z ^ n - 1 := by
        have := congrArg (Polynomial.eval z) hfac
        simpa [eval_prod] using this
      have hne_z : z ^ n - 1 ≠ 0 := sub_ne_zero.mpr hz_out
      rw [eq_div_iff hne_z, sum_mul, ← hev, ← hderiv,
        sum_image (fun a _ b _ h => hinj h)]
      apply sum_congr rfl
      intro j _
      have hmem : θ ^ j.val ∈ G := mem_image_of_mem _ (mem_univ j)
      have hzj : z - θ ^ j.val ≠ 0 := fun h0 => hne j (by linear_combination -h0)
      rw [← mul_prod_erase G (fun y => z - y) hmem]
      field_simp [hzj]
    have hsplit : ∑ j : ZMod n, θ ^ j.val / (θ ^ j.val - z) =
        (n : F) - z * ∑ j : ZMod n, (1 : F) / (z - θ ^ j.val) := by
      rw [mul_sum, show (n : F) = ∑ _j : ZMod n, (1 : F) by simp [ZMod.card],
        ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      have h1 := hne j
      have h2 : z - θ ^ j.val ≠ 0 := fun h0 => h1 (by linear_combination -h0)
      field_simp [h1, h2]; ring
    simp only [zero_add, pow_one, pow_zero, mul_one]
    rw [hsplit, hlog]
    have hne1 : 1 - z ^ n ≠ 0 := sub_ne_zero.mpr hz_out.symm
    have hne2 : z ^ n - 1 ≠ 0 := sub_ne_zero.mpr hz_out
    have hz_pow : z * z ^ (n - 1) = z ^ n := by
      conv_rhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    field_simp [hne1, hne2]
    rw [hz_pow]
    ring
  | succ m ih =>
    have hm_lt : m < n := by omega
    have hsum_pow : ∑ j : ZMod n, (θ ^ j.val) ^ (m + 1) = 0 := by
      have hω : θ ^ (m + 1) ≠ 1 := by
        intro h1
        have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one h1)
        omega
      have hbij : ∑ j : ZMod n, (θ ^ j.val) ^ (m + 1) = ∑ r ∈ range n, (θ ^ (m + 1)) ^ r := by
        have h1 : ∑ j : ZMod n, (θ ^ j.val) ^ (m + 1) = ∑ r ∈ range n, (θ ^ r) ^ (m + 1) :=
          Finset.sum_bij (s := (univ : Finset (ZMod n))) (t := range n)
            (fun j _ => j.val) (fun j _ => mem_range.mpr j.val_lt)
            (fun _ _ _ _ h => ZMod.val_injective n h)
            (fun r hr => ⟨(r : ZMod n), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hr)⟩)
            (fun _ _ => rfl)
        rw [h1]
        exact sum_congr rfl fun r _ => by rw [← pow_mul, mul_comm, pow_mul]
      rw [hbij, geom_sum_eq hω, ← pow_mul, mul_comm, pow_mul, hθn, one_pow, sub_self, zero_div]
    have hstep : ∑ j : ZMod n, (θ ^ j.val) ^ (m + 2) / (θ ^ j.val - z) =
        ∑ j : ZMod n, (θ ^ j.val) ^ (m + 1) +
        z * ∑ j : ZMod n, (θ ^ j.val) ^ (m + 1) / (θ ^ j.val - z) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      have h1 := hne j
      field_simp [h1]; ring
    rw [hstep, hsum_pow, zero_add, ih hm_lt, pow_succ]
    ring

/-- **Non-`G`-splitting syndrome annihilator lower bound (§4):**
Every `G`-split annihilator `X^b Y^c ∏_{x ∈ J} (X - xY)` (`J ⊆ G`) of a nonzero-weight
pole functional containing a pole `β ≠ 0, β ∉ G` satisfies `b + c + |J| ≥ N - |poles| + 1`. -/
theorem gsplit_annihilator_degree_ge {F : Type*} [Field F]
    (G poles : Finset F) (wt : F → F) (hwt : ∀ z ∈ poles, wt z ≠ 0)
    {β : F} (hβ_mem : β ∈ poles) (hβ_nz : β ≠ 0) (hβ_out : β ∉ G)
    {N b c : ℕ} (J : Finset F) (hJ : J ⊆ G)
    (h_ann : ∀ B : F[X], B.natDegree < N - (b + c + J.card) →
      ∑ z ∈ poles, wt z * ((X ^ b * polyLoc J) * B).eval z = 0)
    (hdeg_inf : b + c + J.card + poles.card ≤ N) :
    False := by
  classical
  let B : F[X] := polyLoc (poles.erase β)
  have hBdeg : B.natDegree < N - (b + c + J.card) := by
    rw [polyLoc_natDegree, card_erase_of_mem hβ_mem]
    have hpos : 0 < poles.card := card_pos.mpr ⟨β, hβ_mem⟩
    omega
  have hz := h_ann B hBdeg
  have hsingle : ∑ z ∈ poles, wt z * ((X ^ b * polyLoc J) * B).eval z =
      wt β * ((X ^ b * polyLoc J) * B).eval β := by
    apply Finset.sum_eq_single β
    · intro z hz hne
      have : B.eval z = 0 := (polyLoc_eval_eq_zero_iff _ _).mpr (mem_erase.mpr ⟨hne, hz⟩)
      simp [eval_mul, this]
    · intro h; exact False.elim (h hβ_mem)
  rw [hsingle] at hz
  have hprod_ne : wt β * ((X ^ b * polyLoc J) * B).eval β ≠ 0 := by
    apply mul_ne_zero (hwt β hβ_mem)
    simp only [eval_mul, eval_pow, eval_X]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero b hβ_nz) ?_) ?_
    · intro h0; exact hβ_out (hJ ((polyLoc_eval_eq_zero_iff J β).mp h0))
    · intro h0; exact (mem_erase.mp ((polyLoc_eval_eq_zero_iff _ β).mp h0)).1 rfl
  exact hprod_ne hz

end SyndromeNonSplit

#print axioms ProximityGap.OffDomainPoleList.off_domain_pole_list_linear
#print axioms ProximityGap.OffDomainPoleList.off_domain_pole_list_quad_cubic
#print axioms ProximityGap.OffDomainPoleList.off_domain_pole_list_pullback
#print axioms ProximityGap.OffDomainPoleList.syndrome_pole_sum
#print axioms ProximityGap.OffDomainPoleList.gsplit_annihilator_degree_ge

end ProximityGap.OffDomainPoleList
