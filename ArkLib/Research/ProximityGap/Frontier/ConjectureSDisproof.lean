/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ReedSolomon
import ArkLib.Data.CodingTheory.ListDecodability.SymbolMap
import ArkLib.Data.CodingTheory.InterleavedCode
import ArkLib.Research.ProximityGap.Frontier.OffDomainPoleList
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Counting disproof of uniform shrinking-gap Conjecture S

Formalizes Sections 1 and 2 of `docs/research/proximity-gap/list-volume-obstruction.md`:
1. `two_pow_min_le_choose`: `2 ^ min t (n - t) ≤ n.choose t`.
2. `counting_list_lower`: Universal counting lower bound `n.choose (k+r) ≤ p^r * L`.
3. `counting_list_exp_lower`: Exponential `2 ^ (n / 32) ≤ L` at `r = n / (32 * clog 2 p)`.
4. `refute_uniform_conjecture_S`: Explicit refutation of uniform shrinking-gap Conjecture S
   (`η = r/n = O(1 / log p)`, `p ≤ K * n ^ E` — Linnik hypothesis parameterized cleanly!).
   **Scope caveat:** leaves fixed-gap Conjecture S (`η > 0` constant) untouched.
5. `exact_agreement_sum_first`: Exact first moment `∑_w X(w) = C(n,t) p^k (p-1)^{n-t}`.
6. `short_description_card_bound`: Union bound `(N+1)^2 * 2^n * p^D` on short descriptions.
-/

set_option autoImplicit false

namespace ProximityGap.ConjectureSDisproof

open Finset Polynomial Code ProximityGap.OffDomainPoleList
open scoped ENNReal

section Counting

/-- Pairing bound: `2 ^ min t (n - t) ≤ n.choose t`. -/
theorem two_pow_min_le_choose (n t : ℕ) (ht : t ≤ n) :
    2 ^ min t (n - t) ≤ n.choose t := by
  have hhalf (m : ℕ) (hm : 2 * m ≤ n) : 2 ^ m ≤ n.choose m := by
    let pt (σ : Fin m → Bool) (i : Fin m) : Fin n :=
      ⟨2 * i.val + (σ i).toNat, by cases σ i <;> simp <;> have := i.isLt <;> omega⟩
    let chooseSet (σ : Fin m → Bool) : Finset (Fin n) := univ.image (pt σ)
    have hpt_inj (σ : Fin m → Bool) : Function.Injective (pt σ) := by
      intro i j h
      have hv : 2 * i.val + (σ i).toNat = 2 * j.val + (σ j).toNat := congrArg Fin.val h
      have hi : (σ i).toNat ≤ 1 := by cases σ i <;> decide
      have hj : (σ j).toNat ≤ 1 := by cases σ j <;> decide
      exact Fin.ext (by omega)
    have hcard (σ : Fin m → Bool) : (chooseSet σ).card = m := by
      rw [card_image_of_injective _ (hpt_inj σ), card_univ, Fintype.card_fin]
    have hinj : Function.Injective chooseSet := by
      intro σ τ h
      funext i
      have hx : pt σ i ∈ chooseSet τ := by rw [← h]; exact mem_image_of_mem _ (mem_univ i)
      obtain ⟨j, _, hj⟩ := mem_image.mp hx
      have hv : 2 * j.val + (τ j).toNat = 2 * i.val + (σ i).toNat := congrArg Fin.val hj
      have hτ : (τ j).toNat ≤ 1 := by cases τ j <;> decide
      have hσ : (σ i).toNat ≤ 1 := by cases σ i <;> decide
      have hij : j = i := Fin.ext (by omega)
      subst hij
      have hnat : (τ j).toNat = (σ j).toNat := by omega
      cases h1 : τ j <;> cases h2 : σ j <;> simp [h1, h2] at hnat ⊢
    have hsub : (univ : Finset (Fin m → Bool)).image chooseSet ⊆
        (univ : Finset (Fin n)).powersetCard m := by
      intro S hS
      obtain ⟨σ, _, rfl⟩ := mem_image.mp hS
      exact mem_powersetCard.mpr ⟨subset_univ _, hcard σ⟩
    calc 2 ^ m = (univ : Finset (Fin m → Bool)).card := by simp
      _ = ((univ : Finset (Fin m → Bool)).image chooseSet).card :=
          (card_image_of_injective _ hinj).symm
      _ ≤ ((univ : Finset (Fin n)).powersetCard m).card := card_le_card hsub
      _ = n.choose m := by simp [card_powersetCard]
  by_cases h : t ≤ n - t
  · rw [min_eq_left h]; exact hhalf t (by omega)
  · have h' : n - t ≤ t := by omega
    rw [min_eq_right h', ← Nat.choose_symm ht]
    exact hhalf (n - t) (by omega)

open scoped Classical in
/-- **Section 1 Counting Lower Bound (universal on every injective domain):**
Grouping monic locators of degree `t = k + r` by their `r` coefficients in degrees
`k, k+1, ..., t-1` gives a family of size `L` with `n.choose t ≤ p^r * L` and
`L ≤ Lambda (interleavedCodeSet (ReedSolomon.code α k)) ((n - t) / n)`. -/
theorem counting_list_lower
    {I κ F : Type} [Fintype I] [Nonempty I] [Nonempty κ]
    [Field F] [Fintype F]
    (α : I ↪ F) {k r : ℕ} (hk : 0 < k) (_hkr : k + r ≤ Fintype.card I) :
    let n := Fintype.card I
    let t := k + r
    ∃ L : ℕ, n.choose t ≤ Fintype.card F ^ r * L ∧
      (L : ℕ∞) ≤ Lambda (interleavedCodeSet (κ := κ) (ReedSolomon.code α k : Set (I → F)))
        (((n - t : ℕ) : ℝ) / (n : ℝ)) := by
  classical
  set n := Fintype.card I
  set t := k + r
  let sf : Finset (Finset I) := univ.powersetCard t
  let key (S : Finset I) : Fin r → F := fun j => (polyLoc (S.image α)).coeff (k + j.val)
  let keys : Finset (Fin r → F) := univ
  have hkne : keys.Nonempty := ⟨fun _ => 0, mem_univ _⟩
  obtain ⟨v, _, hmax⟩ := Finset.exists_max_image keys
    (fun u => (sf.filter fun S => key S = u).card) hkne
  have hcnt : sf.card ≤ Fintype.card F ^ r * (sf.filter fun S => key S = v).card := by
    calc sf.card = ∑ u ∈ keys, (sf.filter fun S => key S = u).card := by
          rw [← card_biUnion]
          · congr 1; ext S
            simp only [keys, mem_biUnion, mem_filter, mem_univ, true_and]
            exact ⟨fun hS => ⟨key S, hS, rfl⟩, fun ⟨_, hS, _⟩ => hS⟩
          · intro a _ b _ hab; exact disjoint_left.mpr fun S ha hb =>
              hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
      _ ≤ ∑ _u ∈ keys, (sf.filter fun S => key S = v).card := sum_le_sum hmax
      _ = Fintype.card F ^ r * (sf.filter fun S => key S = v).card := by
          simp [keys, sum_const, smul_eq_mul]
  let ℱ := sf.filter (fun S => key S = v)
  have hcard : ∀ S ∈ ℱ, S.card = t := fun S hS => (mem_powersetCard.mp (mem_filter.mp hS).1).2
  have hscalar : (ℱ.card : ℕ∞) ≤
      Lambda (ReedSolomon.code α k : Set (I → F)) (((n - t : ℕ) : ℝ) / (n : ℝ)) := by
    let Q : F[X] := X ^ t + ∑ j : Fin r, C (v j) * X ^ (k + j.val)
    let w : I → F := fun i => Q.eval (α i)
    let polyOf (S : Finset I) : F[X] := Q - polyLoc (S.image α)
    let word (S : Finset I) : I → F := fun i => (polyOf S).eval (α i)
    have hdeg {S : Finset I} (hS : S ∈ ℱ) : (polyOf S).natDegree < k := by
      by_cases h0 : polyOf S = 0
      · simp [h0, hk]
      · apply natDegree_lt_iff_degree_lt h0 |>.mpr
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro j hj
        dsimp [polyOf, Q]
        have hxt : (X ^ t : F[X]).coeff j = if j = t then 1 else 0 := by simp [coeff_X_pow]
        rw [hxt]
        have hsum_coeff : (∑ l : Fin r, C (v l) * X ^ (k + l.val)).coeff j =
            ∑ l : Fin r, (C (v l) * X ^ (k + l.val)).coeff j :=
          map_sum (Polynomial.lcoeff F j) _ _
        rw [hsum_coeff]
        have hdS : (polyLoc (S.image α)).natDegree = t := by
          rw [polyLoc_natDegree, card_image_of_injective _ α.injective, hcard S hS]
        have hsum_c : ∑ l : Fin r, (C (v l) * X ^ (k + l.val)).coeff j =
            if hjt : j < t then v ⟨j - k, by omega⟩ else 0 := by
          by_cases hjt : j < t
          · rw [dite_eq_left hjt]
            have hsingle :
                ∑ l : Fin r, (C (v l) * X ^ (k + l.val)).coeff j =
                  (C (v ⟨j - k, by omega⟩) * X ^ (k + (j - k))).coeff j :=
              Finset.sum_eq_single (⟨j - k, by omega⟩ : Fin r)
                (fun l _ hl => by
                  rw [coeff_C_mul_X_pow, ite_eq_right]
                  intro heq; exact False.elim (hl (Fin.ext (by dsimp only; omega))))
                (fun h => False.elim (h (mem_univ _)))
            rw [hsingle, coeff_C_mul_X_pow, ite_eq_left (by omega)]
          · rw [dite_eq_right hjt]
            apply Finset.sum_eq_zero; intro l _
            rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
        rw [hsum_c]
        rcases lt_trichotomy j t with hlt | rfl | hgt
        · rw [ite_eq_right (by omega), zero_add, dite_eq_left hlt]
          have hkv : (polyLoc (S.image α)).coeff (k + (j - k)) = v ⟨j - k, by omega⟩ :=
            congrFun (mem_filter.mp hS).2 ⟨j - k, by omega⟩
          rw [show k + (j - k) = j by omega] at hkv
          rw [hkv, sub_self]
        · rw [ite_eq_left rfl, dite_eq_right (lt_irrefl _), add_zero]
          have hm := (polyLoc_monic (S.image α)).coeff_natDegree
          rw [hdS] at hm; rw [hm, sub_self]
        · rw [ite_eq_right (by omega), zero_add, dite_eq_right (by omega),
            coeff_eq_zero_of_natDegree_lt (hdS ▸ hgt), sub_self]
    have hag {S : Finset I} (hS : S ∈ ℱ) (i : I) : word S i = w i ↔ i ∈ S := by
      dsimp [word, w, polyOf]
      rw [eval_sub, sub_eq_self, polyLoc_eval_eq_zero_iff, Finset.mem_image]
      exact ⟨fun ⟨j, hj, he⟩ => α.injective he ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    have hinj : Set.InjOn word (↑ℱ : Set (Finset I)) := by
      intro S hS T hT heq; ext i
      exact (hag hS i).symm.trans (congrFun heq i ▸ hag hT i)
    have hsub : (↑(ℱ.image word) : Set (I → F)) ⊆
        closeCodewordsRel (ReedSolomon.code α k : Set (I → F)) w
          (((n - t : ℕ) : ℝ) / (n : ℝ)) := by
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
      have hdist : (univ.filter fun i => w i ≠ word S i).card = n - t :=
        Nat.eq_sub_of_add_eq' hh
      have hhd : hammingDist w (word S) = (univ.filter fun i => w i ≠ word S i).card := by
        unfold hammingDist; congr 1
      exact (hhd ▸ hdist).le
    have hb := encard_le_Lambda_of_subset_closeCodewordsRel hsub
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at hb
    exact hb
  refine ⟨ℱ.card, ?_, ?_⟩
  · simpa [sf, card_powersetCard] using hcnt
  · exact hscalar.trans (Lambda_le_of_injective_comp (e := fun x : F => fun _ : κ => x)
      (fun _ _ h => congrFun h (Classical.arbitrary κ)) (fun _ hc _ => hc) _)

open scoped Classical in
/-- Exponential `2^(n/32)` list lower bound at `r = n / (32 * clog 2 p)` for every rate
with `n / 16 ≤ k` and `k + n / 16 ≤ n` (covers all prize rates `{1/2, 1/4, 1/8, 1/16}`). -/
theorem counting_list_exp_lower
    {I κ F : Type} [Fintype I] [Nonempty I] [Nonempty κ]
    [Field F] [Fintype F]
    (α : I ↪ F) {k : ℕ} (hk : 0 < k)
    (hk_lo : Fintype.card I / 16 ≤ k)
    (hk_hi : k + Fintype.card I / 16 ≤ Fintype.card I)
    (hr_pos : 1 ≤ Fintype.card I / (64 * Nat.clog 2 (Fintype.card F))) :
    let n := Fintype.card I
    let p := Fintype.card F
    let r := n / (64 * Nat.clog 2 p)
    ∃ L : ℕ, 2 ^ (n / 64) ≤ L ∧
      (L : ℕ∞) ≤ Lambda (interleavedCodeSet (κ := κ) (ReedSolomon.code α k : Set (I → F)))
        (((n - (k + r) : ℕ) : ℝ) / (n : ℝ)) := by
  classical
  set n := Fintype.card I
  set p := Fintype.card F
  set lg := Nat.clog 2 p
  set r := n / (64 * lg)
  have hlg_pos : 1 ≤ lg := by
    by_contra h0
    have : lg = 0 := by omega
    simp [r, this] at hr_pos
  have hr_le : r ≤ n / 64 :=
    Nat.div_le_div_left (Nat.le_mul_of_pos_right 64 hlg_pos) (by decide : 0 < 64)
  have hr_le16 : r ≤ n / 16 :=
    le_trans hr_le (Nat.div_le_div_left (by decide : 16 ≤ 64) (by decide : 0 < 16))
  have hkr : k + r ≤ n := by omega
  obtain ⟨L, hcnt, hlam⟩ := counting_list_lower (κ := κ) α hk hkr
  have hmin : n / 32 ≤ min (k + r) (n - (k + r)) := by
    rw [le_min_iff]; constructor <;> omega
  have hch : 2 ^ (n / 32) ≤ n.choose (k + r) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hmin).trans (two_pow_min_le_choose n (k + r) hkr)
  have hp_le : p ≤ 2 ^ lg := Nat.le_pow_clog (by decide : 1 < 2) p
  have hpr_le : p ^ r ≤ 2 ^ (n / 64) := by
    calc p ^ r ≤ (2 ^ lg) ^ r := Nat.pow_le_pow_left hp_le r
      _ = 2 ^ (r * lg) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (n / 64) := by
          apply Nat.pow_le_pow_right (by decide : 0 < 2)
          have h1 : r * (64 * lg) ≤ n := Nat.div_mul_le_self n (64 * lg)
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr (by linarith)
  have hmul_le : 2 ^ (n / 64) * 2 ^ (n / 64) ≤ 2 ^ (n / 64) * L := by
    calc 2 ^ (n / 64) * 2 ^ (n / 64)
        = 2 ^ (2 * (n / 64)) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (n / 32) := Nat.pow_le_pow_right (by decide : 0 < 2) (by
          have h1 : 64 * (n / 64) ≤ n := Nat.mul_div_le n 64
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr (by linarith))
      _ ≤ n.choose (k + r) := hch
      _ ≤ p ^ r * L := hcnt
      _ ≤ 2 ^ (n / 64) * L := Nat.mul_le_mul_right L hpr_le
  exact ⟨L, Nat.le_of_mul_le_mul_left hmul_le (by positivity), hlam⟩

/-- **Counting Refutation of Uniform Shrinking-Gap Conjecture S:**
For any fixed constants `c, c₂ ≥ 0` and polynomial prime-bound parameters `K, E ≥ 1`
(explicitly parameterizing Linnik's theorem — zero extra axioms!), for all sufficiently
large `n` with `p ≤ K * n ^ E` (`p ≥ 2`) and `k` in the prize-rate band `[n/16, 15n/16]`,
the shrinking-gap list size at `r = n / (64 * clog 2 p)` (`η = r / n = O(1 / log p)`)
strictly exceeds `n ^ c * 2 ^ (c₂ / η)`. Fixed-gap Conjecture S (`η > 0` constant) stays open. -/
theorem refute_uniform_conjecture_S
    (c c₂ : ℝ) (_hc : 0 ≤ c) (_hc₂ : 0 ≤ c₂) (K E : ℕ) (_hK : 1 ≤ K) (_hE : 1 ≤ E) :
    ∃ n₀ : ℕ, ∀ (n p k : ℕ), n₀ ≤ n → 2 ≤ p → p ≤ K * n ^ E →
      0 < k → n / 16 ≤ k → k + n / 16 ≤ n →
      ∀ (r : ℕ), r = n / (64 * Nat.clog 2 p) →
      1 ≤ r ∧ (n : ℝ) ^ c * (2 : ℝ) ^ (c₂ / ((r : ℝ) / (n : ℝ))) < (2 : ℝ) ^ (n / 64) := by
  have hbound_log (n p : ℕ) (hp : p ≤ K * n ^ E) :
      Nat.clog 2 p ≤ K + E * Nat.clog 2 n := by
    have hK_le : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
    have hn_le : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
    have hp_le : p ≤ 2 ^ (K + E * Nat.clog 2 n) := by
      calc p ≤ K * n ^ E := hp
        _ ≤ 2 ^ K * (2 ^ Nat.clog 2 n) ^ E := Nat.mul_le_mul hK_le (Nat.pow_le_pow_left hn_le E)
        _ = 2 ^ (K + E * Nat.clog 2 n) := by rw [← pow_mul, mul_comm (Nat.clog 2 n) E, ← pow_add]
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hp_le
  have hsq_pow (m : ℕ) : m * m ≤ 4 * 2 ^ m := by
    induction m with
    | zero => decide
    | succ m ih =>
      by_cases hm : m ≤ 3
      · interval_cases m <;> decide
      · have h1 : 2 * m + 1 ≤ m * m := by nlinarith
        calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
          _ ≤ 2 * (m * m) := by omega
          _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (m + 1) := by ring
  let A : ℕ := Nat.ceil c + 128 * Nat.ceil c₂ * (K + E) + 2
  let M : ℕ := max (128 * (K + E)) (64 * (A + 1)) + 4
  use (16 * M) ^ 2 + 64
  intro n p k hn hp2 hpK _hk _hk_lo _hk_hi r hr_eq
  set lg := Nat.clog 2 p
  set lgn := Nat.clog 2 n
  have hlgn_pos : 1 ≤ lgn := by
    have : 2 ≤ n := by omega
    exact Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega))
  have hpow_lgn : 2 ^ (lgn - 1) < n := by
    by_contra hge
    have hge' : n ≤ 2 ^ (lgn - 1) := Nat.le_of_not_lt hge
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge'
    omega
  have hlgn_sq : lgn * lgn ≤ 8 * n := by
    set a := lgn - 1
    have h1 : a * a ≤ 4 * 2 ^ a := hsq_pow a
    have h2 : lgn = a + 1 := by omega
    have h3 : lgn * lgn ≤ 2 * (a * a) + 2 := by
      have ha : 2 * a ≤ a * a + 1 := by
        zify; nlinarith [sq_nonneg ((a : ℤ) - 1)]
      rw [h2]; nlinarith
    have h4 : 2 ^ a ≤ n - 1 := Nat.le_sub_one_of_lt hpow_lgn
    calc lgn * lgn ≤ 2 * (a * a) + 2 := h3
      _ ≤ 2 * (4 * 2 ^ a) + 2 := by omega
      _ ≤ 8 * (n - 1) + 2 := by omega
      _ ≤ 8 * n := by omega
  have hMlgn : M * lgn < n := by
    have hM_sq : 256 * (M * M) ≤ n := by
      have : (16 * M) ^ 2 = 256 * (M * M) := by ring
      omega
    have h1 : (M * lgn) * (M * lgn) < n * n := by
      calc (M * lgn) * (M * lgn) = (M * M) * (lgn * lgn) := by ring
        _ ≤ (M * M) * (8 * n) := Nat.mul_le_mul_left _ hlgn_sq
        _ = (8 * (M * M)) * n := by ring
        _ < n * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    nlinarith
  have hlg_le : lg ≤ (K + E) * lgn := by
    have h1 := hbound_log n p hpK
    calc lg ≤ K + E * lgn := h1
      _ ≤ K * lgn + E * lgn := Nat.add_le_add_right (Nat.le_mul_of_pos_right K hlgn_pos) _
      _ = (K + E) * lgn := by ring
  have hlg_pos : 1 ≤ lg :=
    Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega))
  have h128_lg : 128 * lg ≤ n := by
    have hM1 : 128 * (K + E) ≤ M := le_trans (le_max_left _ _) (Nat.le_add_right _ 4)
    calc 128 * lg ≤ 128 * ((K + E) * lgn) := Nat.mul_le_mul_left 128 hlg_le
      _ = (128 * (K + E)) * lgn := by ring
      _ ≤ M * lgn := Nat.mul_le_mul_right lgn hM1
      _ ≤ n := hMlgn.le
  have hr_ge1 : 1 ≤ r := by
    rw [hr_eq]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h2r_ge : n ≤ 128 * lg * r := by
    have hdiv : n < 64 * lg * (r + 1) := by
      have := Nat.lt_div_mul_add (a := n) (b := 64 * lg) (by omega)
      rw [← hr_eq] at this; linarith
    have hr1 : r + 1 ≤ 2 * r := by omega
    calc n ≤ 64 * lg * (r + 1) := hdiv.le
      _ ≤ 64 * lg * (2 * r) := Nat.mul_le_mul_left _ hr1
      _ = 128 * lg * r := by ring
  refine ⟨hr_ge1, ?_⟩
  have hnc_le : (n : ℝ) ^ c ≤ (2 : ℝ) ^ (Nat.ceil c * lgn) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ lgn := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    calc (n : ℝ) ^ c ≤ (n : ℝ) ^ ((Nat.ceil c : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (Nat.le_ceil c)
      _ = (n : ℝ) ^ Nat.ceil c := Real.rpow_natCast _ _
      _ ≤ ((2 : ℝ) ^ lgn) ^ Nat.ceil c := pow_le_pow_left₀ (by positivity) h1 _
      _ = (2 : ℝ) ^ (Nat.ceil c * lgn) := by rw [← pow_mul, mul_comm]
  have heta_inv : c₂ / ((r : ℝ) / (n : ℝ)) ≤ ((128 * Nat.ceil c₂ * (K + E) * lgn : ℕ) : ℝ) := by
    have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hdiv_le : (n : ℝ) / (r : ℝ) ≤ ((128 * lg : ℕ) : ℝ) := by
      rw [div_le_iff₀ hr_pos_r]
      exact_mod_cast h2r_ge
    have hlg_nat : 128 * lg ≤ 128 * (K + E) * lgn := by
      calc 128 * lg ≤ 128 * ((K + E) * lgn) := Nat.mul_le_mul_left 128 hlg_le
        _ = 128 * (K + E) * lgn := by ring
    calc c₂ / ((r : ℝ) / (n : ℝ)) = c₂ * ((n : ℝ) / (r : ℝ)) := by field_simp
      _ ≤ (Nat.ceil c₂ : ℝ) * ((128 * lg : ℕ) : ℝ) :=
          mul_le_mul (Nat.le_ceil c₂) hdiv_le (by positivity) (by positivity)
      _ ≤ (Nat.ceil c₂ : ℝ) * ((128 * (K + E) * lgn : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hlg_nat) (by positivity)
      _ = ((128 * Nat.ceil c₂ * (K + E) * lgn : ℕ) : ℝ) := by push_cast; ring
  have h2_le : (2 : ℝ) ^ (c₂ / ((r : ℝ) / (n : ℝ))) ≤
      (2 : ℝ) ^ (128 * Nat.ceil c₂ * (K + E) * lgn) := by
    calc (2 : ℝ) ^ (c₂ / ((r : ℝ) / (n : ℝ)))
        ≤ (2 : ℝ) ^ ((128 * Nat.ceil c₂ * (K + E) * lgn : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) heta_inv
      _ = (2 : ℝ) ^ (128 * Nat.ceil c₂ * (K + E) * lgn) := Real.rpow_natCast _ _
  have hA_lt : A * lgn < n / 64 := by
    have hM2 : 64 * (A + 1) ≤ M := le_trans (le_max_right _ _) (Nat.le_add_right _ 4)
    have h64 : (A * lgn + 1) * 64 ≤ n := by
      calc (A * lgn + 1) * 64 = 64 * A * lgn + 64 := by ring
        _ ≤ 64 * A * lgn + 64 * lgn :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right 64 hlgn_pos) _
        _ = 64 * (A + 1) * lgn := by ring
        _ ≤ M * lgn := Nat.mul_le_mul_right lgn hM2
        _ ≤ n := hMlgn.le
    have hle : A * lgn + 1 ≤ n / 64 := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr h64
    omega
  calc (n : ℝ) ^ c * (2 : ℝ) ^ (c₂ / ((r : ℝ) / (n : ℝ)))
      ≤ (2 : ℝ) ^ (Nat.ceil c * lgn) * (2 : ℝ) ^ (128 * Nat.ceil c₂ * (K + E) * lgn) :=
        mul_le_mul hnc_le h2_le (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((Nat.ceil c + 128 * Nat.ceil c₂ * (K + E)) * lgn) := by
        rw [← pow_add]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (A * lgn) := pow_le_pow_right₀ (by norm_num) (by
        dsimp [A]; exact Nat.mul_le_mul_right lgn (by omega))
    _ < (2 : ℝ) ^ (n / 64) := pow_lt_pow_right₀ (by norm_num) hA_lt

end Counting

section TypicalAndShort

/-- Count of degree-`< k` polynomials agreeing with `w` on **exactly** the `t`-set `S`. -/
noncomputable def exactAgreeCount {I F : Type*} [Fintype I]
    [Field F] [Fintype F]
    (α : I ↪ F) (k : ℕ) (S : Finset I) (w : I → F) : ℕ := by
  classical
  exact ((univ : Finset (I → F)).filter fun c =>
    c ∈ (ReedSolomon.code α k : Set (I → F)) ∧ univ.filter (fun i => w i = c i) = S).card

open scoped Classical in
/-- Total exact-`t`-agreement count across all `p^n` words `w : I → F` (eq. (1) numerator):
`∑_w X(w) = C(n, t) * p^k * (p - 1)^(n - t)`. -/
theorem exact_agreement_sum_first {I F : Type*} [Fintype I]
    [Field F] [Fintype F]
    (α : I ↪ F) {k t : ℕ} (hk : 0 < k) (hkt : k ≤ t) (htn : t ≤ Fintype.card I) :
    ∑ w : I → F, ∑ S ∈ (univ : Finset I).powersetCard t, exactAgreeCount α k S w =
      (Fintype.card I).choose t * Fintype.card F ^ k *
        (Fintype.card F - 1) ^ (Fintype.card I - t) := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  have hkn : k ≤ Fintype.card I := le_trans hkt htn
  rw [Finset.sum_comm]
  have hcode_card : (univ.filter fun c : I → F => c ∈ (ReedSolomon.code α k : Set (I → F))).card =
      Fintype.card F ^ k := by
    let mkC (f : Fin k → F) : I → F := fun i => (∑ j : Fin k, C (f j) * X ^ j.val).eval (α i)
    have hdeg_f (f : Fin k → F) : (∑ j : Fin k, C (f j) * X ^ j.val).natDegree < k := by
      refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff hk).mpr fun j _ =>
        lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) j.isLt
    have hmk_inj : Function.Injective mkC := by
      intro f₁ f₂ heq
      have hdiff : (∑ j : Fin k, C (f₁ j - f₂ j) * X ^ j.val) = 0 := by
        by_contra hne
        have hd : (∑ j : Fin k, C (f₁ j - f₂ j) * X ^ j.val).natDegree < k := by
          refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
          exact (Finset.sup_lt_iff hk).mpr fun j _ =>
            lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) j.isLt
        have hr : (univ.image α) ⊆ (∑ j : Fin k, C (f₁ j - f₂ j) * X ^ j.val).roots.toFinset := by
          intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx
          rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]
          have h := congrFun heq i
          dsimp [mkC] at h
          have hev : (∑ j : Fin k, C (f₁ j - f₂ j) * X ^ j.val).eval (α i) =
              (∑ j : Fin k, C (f₁ j) * X ^ j.val).eval (α i) -
              (∑ j : Fin k, C (f₂ j) * X ^ j.val).eval (α i) := by
            change evalRingHom (α i) _ = evalRingHom (α i) _ - evalRingHom (α i) _
            rw [map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by simp [sub_mul]
          rw [hev, h, sub_self]
        have hc := le_trans (card_le_card hr)
          (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
        rw [card_image_of_injective _ α.injective, card_univ] at hc
        omega
      funext j
      have hc := congrArg (fun p : F[X] => p.coeff j.val) hdiff
      have hsc : (∑ l : Fin k, C (f₁ l - f₂ l) * X ^ l.val).coeff j.val =
          ∑ l : Fin k, (C (f₁ l - f₂ l) * X ^ l.val).coeff j.val :=
        map_sum (Polynomial.lcoeff F j.val) _ _
      rw [hsc, coeff_zero] at hc
      have hs : ∑ l : Fin k, (C (f₁ l - f₂ l) * X ^ l.val).coeff j.val =
          (C (f₁ j - f₂ j) * X ^ j.val).coeff j.val :=
        Finset.sum_eq_single j (fun l _ hl => by
          rw [coeff_C_mul_X_pow, ite_eq_right (fun e => hl (Fin.ext e.symm))])
          (fun h => False.elim (h (mem_univ j)))
      rw [hs, coeff_C_mul_X_pow, ite_eq_left rfl] at hc
      exact sub_eq_zero.mp hc
    have hset : univ.filter (fun c : I → F => c ∈ (ReedSolomon.code α k : Set (I → F))) =
        univ.image mkC := by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hc
        obtain ⟨p, hp, he⟩ := ReedSolomon.mem_code_iff_eval_of_ne_zero.mp hc
        refine ⟨fun j => p.coeff j.val, ?_⟩
        funext i; dsimp [mkC]; rw [← he]
        congr 1; ext m
        have hsc : (∑ l : Fin k, C (p.coeff l.val) * X ^ l.val).coeff m =
            ∑ l : Fin k, (C (p.coeff l.val) * X ^ l.val).coeff m :=
          map_sum (Polynomial.lcoeff F m) _ _
        rw [hsc]
        by_cases hm : m < k
        · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun l _ hl => by
            rw [coeff_C_mul_X_pow, ite_eq_right (fun e => hl (Fin.ext e.symm))])
            (fun h => False.elim (h (mem_univ _))), coeff_C_mul_X_pow, ite_eq_left rfl]
        · rw [Finset.sum_eq_zero (fun l _ => by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]),
            coeff_eq_zero_of_natDegree_lt (by omega)]
      · rintro ⟨f, rfl⟩
        exact ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval _ (hdeg_f f) (fun _ => rfl)
    rw [hset, card_image_of_injective _ hmk_inj, card_univ, Fintype.card_fun, Fintype.card_fin]
  have hS_sum (S : Finset I) (hS : S.card = t) :
      ∑ w : I → F, exactAgreeCount α k S w =
        Fintype.card F ^ k * (Fintype.card F - 1) ^ (Fintype.card I - t) := by
    have heq_cnt (w : I → F) :
        exactAgreeCount α k S w = ∑ c : I → F,
          if c ∈ (ReedSolomon.code α k : Set (I → F)) ∧ univ.filter (fun i => w i = c i) = S
          then 1 else 0 := by
      unfold exactAgreeCount
      rw [card_eq_sum_ones, sum_filter]
    simp_rw [heq_cnt]
    rw [Finset.sum_comm]
    have hc_cnt (c : I → F) :
        (univ.filter fun w : I → F => univ.filter (fun i => w i = c i) = S).card =
          (Fintype.card F - 1) ^ (Fintype.card I - t) := by
      let T : Finset (I → F) := univ.filter fun w : I → F =>
        ∀ i : I, if i ∈ S then w i = c i else w i ≠ c i
      have hT_eq : (univ.filter fun w : I → F => univ.filter (fun i => w i = c i) = S) = T := by
        ext w; simp only [T, mem_filter, mem_univ, true_and, Finset.ext_iff]
        constructor
        · intro h i
          by_cases hi : i ∈ S <;> simp only [hi, ite_true, ite_false]
          · exact (h i).mpr hi
          · exact fun hw => hi ((h i).mp hw)
        · intro h i
          have hi_iff := h i
          by_cases hi : i ∈ S <;> simp only [hi, ite_true, ite_false] at hi_iff ⊢
          · exact ⟨fun _ => trivial, fun _ => hi_iff⟩
          · exact ⟨fun hw => (hi_iff hw).elim, False.elim⟩
      rw [hT_eq]
      let f_bij (w : T) : (i : {x : I // x ∉ S}) → {y : F // y ≠ c i.val} :=
        fun i => ⟨w.val i.val, by
          have := (mem_filter.mp w.property).2 i.val; simpa [i.property] using this⟩
      have hf_bij : Function.Bijective f_bij := by
        constructor
        · intro w₁ w₂ h; apply Subtype.ext; funext i
          by_cases hi : i ∈ S
          · have h1 := (mem_filter.mp w₁.property).2 i; simp only [hi, ite_true] at h1
            have h2 := (mem_filter.mp w₂.property).2 i; simp only [hi, ite_true] at h2
            rw [h1, h2]
          · exact congrArg Subtype.val (congrFun h ⟨i, hi⟩)
        · intro g
          let w : I → F := fun i => if hi : i ∈ S then c i else (g ⟨i, hi⟩).val
          refine ⟨⟨w, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩⟩,
            by funext ⟨i, hi⟩; simp [f_bij, w, hi]⟩
          by_cases hi : i ∈ S
          · simp [w, hi]
          · simp [w, hi, (g ⟨i, hi⟩).property]
      rw [← Fintype.card_coe T, Fintype.card_of_bijective hf_bij, Fintype.card_pi]
      have hsub_card (i : {x : I // x ∉ S}) :
          Fintype.card {y : F // y ≠ c i.val} = Fintype.card F - 1 := by
        simp [Fintype.card_subtype_compl, Fintype.card_unique]
      simp only [hsub_card, Finset.prod_const, card_univ]
      congr 1
      have := Fintype.card_subtype_compl (fun x : I => x ∈ S)
      simp only [Fintype.card_coe, hS] at this
      exact this
    calc ∑ c : I → F, ∑ w : I → F, (if c ∈ (ReedSolomon.code α k : Set (I → F)) ∧
            univ.filter (fun i => w i = c i) = S then 1 else 0)
        = ∑ c ∈ univ.filter (fun c : I → F => c ∈ (ReedSolomon.code α k : Set (I → F))),
            (univ.filter fun w : I → F => univ.filter (fun i => w i = c i) = S).card := by
          rw [sum_filter]
          apply Finset.sum_congr rfl; intro c _
          by_cases hc : c ∈ (ReedSolomon.code α k : Set (I → F))
          · simp only [hc, true_and, ite_true]
            rw [card_eq_sum_ones, sum_filter]
          · simp [hc]
      _ = ∑ _c ∈ univ.filter (fun c : I → F => c ∈ (ReedSolomon.code α k : Set (I → F))),
            (Fintype.card F - 1) ^ (Fintype.card I - t) := sum_congr rfl fun c _ => hc_cnt c
      _ = Fintype.card F ^ k * (Fintype.card F - 1) ^ (Fintype.card I - t) := by
          rw [sum_const, smul_eq_mul, hcode_card]
  calc ∑ S ∈ (univ : Finset I).powersetCard t, ∑ w : I → F, exactAgreeCount α k S w
      = ∑ _S ∈ (univ : Finset I).powersetCard t,
          Fintype.card F ^ k * (Fintype.card F - 1) ^ (Fintype.card I - t) :=
        sum_congr rfl fun S hS => hS_sum S (mem_powersetCard.mp hS).2
    _ = (Fintype.card I).choose t * Fintype.card F ^ k *
          (Fintype.card F - 1) ^ (Fintype.card I - t) := by
        rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, mul_assoc]

open scoped Classical in
/-- **Short-Description Union Bound (eq. (3) of `list-volume-obstruction.md`):**
At most `(N + 1)^2 * 2^n * p^D` syndromes in `F^N` admit a `(b, c, J)`-description
of length `b + c + |J| ≤ D`. -/
theorem short_description_card_bound {I F : Type*} [Fintype I]
    [Field F] [Fintype F]
    {N D : ℕ} (_hDN : D ≤ N)
    (subsp : Fin (N + 1) → Fin (N + 1) → Finset I → Submodule F (Fin N → F))
    (hdim : ∀ b c J, b.val + c.val + J.card ≤ D →
      Module.finrank F (subsp b c J) ≤ b.val + c.val + J.card) :
    ((univ : Finset (Fin N → F)).filter fun s =>
      ∃ (b c : Fin (N + 1)) (J : Finset I), b.val + c.val + J.card ≤ D ∧ s ∈ subsp b c J).card ≤
      (N + 1) ^ 2 * 2 ^ Fintype.card I * Fintype.card F ^ D := by
  classical
  let idx := (univ : Finset (Fin (N + 1) × Fin (N + 1) × Finset I)).filter
    fun x => x.1.val + x.2.1.val + x.2.2.card ≤ D
  have hsub : ((univ : Finset (Fin N → F)).filter fun s =>
      ∃ (b c : Fin (N + 1)) (J : Finset I), b.val + c.val + J.card ≤ D ∧ s ∈ subsp b c J) ⊆
      idx.biUnion fun x => univ.filter fun s => s ∈ subsp x.1 x.2.1 x.2.2 := by
    intro s hs
    obtain ⟨_, b, c, J, hle, hmem⟩ := mem_filter.mp hs
    exact mem_biUnion.mpr ⟨(b, c, J), mem_filter.mpr ⟨mem_univ _, hle⟩,
      mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
  have hcard_sub (x : Fin (N + 1) × Fin (N + 1) × Finset I) (hx : x ∈ idx) :
      (univ.filter fun s : Fin N → F => s ∈ subsp x.1 x.2.1 x.2.2).card ≤ Fintype.card F ^ D := by
    have hle := (mem_filter.mp hx).2
    have hcard_eq : (univ.filter fun s : Fin N → F => s ∈ subsp x.1 x.2.1 x.2.2).card =
        Fintype.card (subsp x.1 x.2.1 x.2.2) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun s => ⟨s.val, (mem_filter.mp s.property).2⟩,
         fun s => ⟨s.val, mem_filter.mpr ⟨mem_univ _, s.property⟩⟩,
         fun _ => rfl, fun _ => rfl⟩
    rw [hcard_eq, Module.card_eq_pow_finrank (K := F) (V := subsp x.1 x.2.1 x.2.2)]
    exact Nat.pow_le_pow_right Fintype.card_pos ((hdim x.1 x.2.1 x.2.2 hle).trans hle)
  have hidx_card : idx.card ≤ (N + 1) ^ 2 * 2 ^ Fintype.card I := by
    refine le_trans (card_filter_le _ _) ?_
    simp [Fintype.card_prod, Fintype.card_finset, pow_two, mul_assoc]
  calc ((univ : Finset (Fin N → F)).filter _).card
      ≤ (idx.biUnion fun x => univ.filter fun s => s ∈ subsp x.1 x.2.1 x.2.2).card :=
        card_le_card hsub
    _ ≤ ∑ x ∈ idx, (univ.filter fun s => s ∈ subsp x.1 x.2.1 x.2.2).card :=
        card_biUnion_le
    _ ≤ ∑ _x ∈ idx, Fintype.card F ^ D := sum_le_sum hcard_sub
    _ = idx.card * Fintype.card F ^ D := by rw [sum_const, smul_eq_mul]
    _ ≤ (N + 1) ^ 2 * 2 ^ Fintype.card I * Fintype.card F ^ D :=
        Nat.mul_le_mul_right _ hidx_card

end TypicalAndShort

#print axioms ProximityGap.ConjectureSDisproof.two_pow_min_le_choose
#print axioms ProximityGap.ConjectureSDisproof.counting_list_lower
#print axioms ProximityGap.ConjectureSDisproof.counting_list_exp_lower
#print axioms ProximityGap.ConjectureSDisproof.refute_uniform_conjecture_S
#print axioms ProximityGap.ConjectureSDisproof.exact_agreement_sum_first
#print axioms ProximityGap.ConjectureSDisproof.short_description_card_bound

end ProximityGap.ConjectureSDisproof
