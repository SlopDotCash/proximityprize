/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 29)
-/
import ArkLib.Research.ProximityGap.Frontier._S16L29R1InTreeBridge
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Lane 29 — IL₃ on `μ_64` in large characteristic, and Theorem R1 over an explicit `𝔽_p`

**Headlines.**

* `classifies_of_charP`: in **every** field `K` of characteristic `p > 12^32`
  (`12^32 = 34,182,189,187,166,852,111,368,841,966,125,056`) with a primitive `64`-th root of
  unity `ζ`, lane 18's classification `ClassifiesTriples ζ 5` holds; hence IL₃ holds on `μ_64`.
* `r1_rate_half_n64_of_charP`, `closeCodewords_n64_of_charP`: Theorem R1 at `n = 64`, rate
  `1/2`, agreement `33` (radius `31`) over every such field, **unconditionally**: every list has
  at most `C(64,31)/64 = 27,767,032,438,524,099` codewords, the bound is attained, and
  non-rational centres have at most `0.94` of it.
* `closeCodewords_n64_zmod_pBig`: the explicit instance `𝔽_p`, `p = 2^99 · 3^10 + 1`
  (`pBig_prime`, a Lucas certificate with witness `5`, checked by `decide +kernel` on a
  fuel-bounded binary modular exponentiation; `zetaBig = 5^((p-1)/64)`).

**Method (the norm/resultant argument, made explicit).** Collinearity of three chords makes
the twelve-term determinant `f_e(ζ) = Σ_t ζ^{t(e)}` vanish (`detTerms_sum`). Over `ℤ`,
`Res(X^32 + 1, f_e)` is a combination `(X^32+1)P + f_e Q` (`exists_mul_add_mul_eq_C_resultant`),
so a root `ζ` in characteristic `p` gives `p ∣ Res` (`dvd_res32`). Over `ℂ`,
`Res = ∏_{β^32 = -1} f_e(β)` (`resultant_eq_prod_eval`) and `|f_e(β)| ≤ 12`, so
`|Res| ≤ 12^32 < p`; hence `Res = 0` and `f_e(β) = 0` for some primitive `64`-th root `β ∈ ℂ`
(`exists_complex_root`). Lane 18's characteristic-`0` engine (`bal_of_sum_eq_zero`,
`prove_sound`, `stageA_check`) then puts `e` in one of the sixteen cosets; the coset condition is
on exponents only, so it transfers back.

**Threshold.** `12^32 ≈ 3.4·10^34` is far above lane 18's computed threshold `708,158,977`
(probe, not formalised). Lane 18's sharper `46^16` (via `Σ c_j^2` and AM-GM over conjugates) and
its exact computation are not formalised here. No `native_decide`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L29R1

open Polynomial
open ArkLib.ProximityGap.Frontier.S16L18IL3

/-! ## 1. Primitive `64`-th roots from `ζ^32 = -1` -/

theorem isPrimitiveRoot_64_of_pow_32 {K : Type*} [Field K] {ζ : K} (h : ζ ^ 32 = -1)
    (h2 : (-1 : K) ≠ 1) : IsPrimitiveRoot ζ (2 ^ (5 + 1)) := by
  have h64 : ζ ^ (2 ^ (5 + 1)) = 1 := by
    rw [show 2 ^ (5 + 1) = 32 * 2 by norm_num, pow_mul, h]; norm_num
  have hn : ¬ ζ ^ (2 ^ 5) = 1 := by rw [show 2 ^ 5 = 32 by norm_num, h]; exact h2
  have h' := IsPrimitiveRoot.orderOf ζ
  rwa [orderOf_eq_prime_pow hn h64] at h'

theorem pow_32_of_isPrimitiveRoot {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 ^ (5 + 1))) : ζ ^ 32 = -1 := by
  have h1 : ζ ^ 32 * ζ ^ 32 = 1 := by
    rw [← pow_add]; simpa using hζ.pow_eq_one
  have h2 : ζ ^ 32 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  rcases mul_self_eq_one_iff.mp h1 with h | h
  · exact absurd h h2
  · exact h

/-! ## 2. The integer polynomial of a twelve-term determinant -/

/-- `Σ_{t ∈ l} X^{val(t(e))}` over `ℤ`. -/
noncomputable def polyOf (l : List LF) (e : ℕ → ZMod (2 ^ (5 + 1))) : ℤ[X] :=
  (l.map fun t => (X : ℤ[X]) ^ (t.ev e (unit16 5)).val).sum

theorem eval_polyOf {K : Type*} [Field K] (ζ : K) (l : List LF)
    (e : ℕ → ZMod (2 ^ (5 + 1))) :
    eval ζ ((polyOf l e).map (Int.castRingHom K))
      = (l.map fun t => zp ζ (t.ev e (unit16 5))).sum := by
  induction l with
  | nil => simp [polyOf]
  | cons t l ih =>
      simp only [polyOf, List.map_cons, List.sum_cons, Polynomial.map_add, eval_add] at ih ⊢
      rw [ih]
      simp [zp]

theorem natDegree_polyOf (l : List LF) (e : ℕ → ZMod (2 ^ (5 + 1))) :
    (polyOf l e).natDegree ≤ 63 := by
  induction l with
  | nil => simp [polyOf]
  | cons t l ih =>
      simp only [polyOf, List.map_cons, List.sum_cons] at ih ⊢
      refine (natDegree_add_le _ _).trans (max_le ?_ ih)
      rw [natDegree_X_pow]
      have := ZMod.val_lt (t.ev e (unit16 5))
      norm_num at this
      omega

theorem norm_eval_polyOf_le (β : ℂ) (hβ : ‖β‖ = 1) (l : List LF)
    (e : ℕ → ZMod (2 ^ (5 + 1))) :
    ‖eval β ((polyOf l e).map (Int.castRingHom ℂ))‖ ≤ l.length := by
  rw [eval_polyOf]
  induction l with
  | nil => simp
  | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine (norm_add_le _ _).trans ?_
      have : ‖zp β (t.ev e (unit16 5))‖ = 1 := by simp [zp, hβ]
      linarith

/-! ## 3. The resultant with `X^32 + 1` -/

/-- The resultant `Res(X^32 + 1, f)` (formal degrees `32`, `63`). -/
noncomputable def res32 (f : ℤ[X]) : ℤ := resultant (X ^ 32 + C 1) f 32 63

/-- A common root in a field of characteristic `p` makes `p` divide the resultant. -/
theorem dvd_res32 {K : Type*} [Field K] (p : ℕ) [CharP K p] (ζ : K) (hζ : ζ ^ 32 = -1)
    (f : ℤ[X]) (hf : f.natDegree ≤ 63) (h0 : eval ζ (f.map (Int.castRingHom K)) = 0) :
    (p : ℤ) ∣ res32 f := by
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant (m := 32) (n := 63)
    (X ^ 32 + C 1 : ℤ[X]) f (by rw [natDegree_X_pow_add_C]) hf (by norm_num)
  have := congrArg (fun g => eval ζ (g.map (Int.castRingHom K))) hPQ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_one, h0, hζ, map_one, zero_mul, add_zero, neg_add_cancel] at this
  rw [← CharP.intCast_eq_zero_iff K p, res32, ← eq_intCast (Int.castRingHom K), ← this]

/-- Over `ℂ`, the resultant is the product of `f` over the roots of `X^32 + 1`. -/
theorem res32_complex (f : ℤ[X]) (hf : f.natDegree ≤ 63) :
    ((res32 f : ℤ) : ℂ) = ((X ^ 32 + C 1 : ℂ[X]).roots.map
      (fun β => eval β (f.map (Int.castRingHom ℂ)))).prod := by
  have hmap : (X ^ 32 + C 1 : ℤ[X]).map (Int.castRingHom ℂ) = X ^ 32 + C 1 := by simp
  have hdeg : (X ^ 32 + C 1 : ℂ[X]).natDegree = 32 := natDegree_X_pow_add_C
  have h := resultant_eq_prod_eval (X ^ 32 + C 1 : ℂ[X]) (f.map (Int.castRingHom ℂ)) 63
    ((natDegree_map_le).trans hf) (IsAlgClosed.splits _)
  rw [hdeg, leadingCoeff_X_pow_add_C (by norm_num), one_pow, one_mul, ← hmap,
    resultant_map_map, hmap] at h
  rw [res32, ← h]
  rfl

theorem norm_prod_le (s : Multiset ℂ) (g : ℂ → ℂ) (hg : ∀ x ∈ s, ‖g x‖ ≤ 12) :
    ‖(s.map g).prod‖ ≤ 12 ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ]
      have h1 := hg a (Multiset.mem_cons_self a s)
      have h2 := ih (fun x hx => hg x (Multiset.mem_cons_of_mem hx))
      rw [mul_comm]
      exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)

theorem norm_of_pow_32 {β : ℂ} (h : β ^ 32 = -1) : ‖β‖ = 1 := by
  have : ‖β‖ ^ 32 = 1 := by rw [← norm_pow, h, norm_neg, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this

/-- **Transfer.** If the twelve-term polynomial of `e` vanishes at an element `ζ` with
`ζ^32 = -1` of a field of characteristic `p > 12^32`, it vanishes at some primitive `64`-th root
of unity in `ℂ`. -/
theorem exists_complex_root {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp : 12 ^ 32 < p)
    (ζ : K) (hζ : ζ ^ 32 = -1) (e : ℕ → ZMod (2 ^ (5 + 1)))
    (h0 : eval ζ ((polyOf detTerms e).map (Int.castRingHom K)) = 0) :
    ∃ β : ℂ, β ^ 32 = -1 ∧ eval β ((polyOf detTerms e).map (Int.castRingHom ℂ)) = 0 := by
  set f := polyOf detTerms e
  have hf := natDegree_polyOf detTerms e
  have hdvd := dvd_res32 p ζ hζ f hf h0
  have hroot : ∀ β ∈ (X ^ 32 + C 1 : ℂ[X]).roots, β ^ 32 = -1 := by
    intro β hβ
    have hne : (X ^ 32 + C 1 : ℂ[X]) ≠ 0 := X_pow_add_C_ne_zero (by norm_num) _
    have := (mem_roots hne).mp hβ
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at this
    linear_combination this
  have hbound : ‖((res32 f : ℤ) : ℂ)‖ ≤ 12 ^ 32 := by
    rw [res32_complex f hf]
    refine (norm_prod_le _ _ (fun β hβ => ?_)).trans ?_
    · have := norm_eval_polyOf_le β (norm_of_pow_32 (hroot β hβ)) detTerms e
      have hl : detTerms.length = 12 := rfl
      rw [hl] at this
      exact_mod_cast this
    · have hc := card_roots' (X ^ 32 + C 1 : ℂ[X])
      rw [natDegree_X_pow_add_C] at hc
      exact pow_le_pow_right₀ (by norm_num) hc
  have hzero : res32 f = 0 := by
    by_contra hne
    have h1 : p ≤ (res32 f).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
      (Int.natCast_dvd.mp hdvd)
    have h2 : ((res32 f).natAbs : ℝ) ≤ 12 ^ 32 := by
      rw [Complex.norm_intCast] at hbound
      rw [Nat.cast_natAbs]
      simpa using hbound
    have h3 : (p : ℝ) ≤ 12 ^ 32 := (Nat.cast_le.mpr h1).trans h2
    have h4 : ((12 ^ 32 : ℕ) : ℝ) < p := Nat.cast_lt.mpr hp
    push_cast at h4
    linarith
  have hprod := res32_complex f hf
  rw [hzero, Int.cast_zero] at hprod
  obtain ⟨β, hβ, hβ0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod.symm)
  exact ⟨β, hroot β hβ, hβ0⟩

/-! ## 4. The classification, hence IL₃, in characteristic `> 12^32` -/

/-- **Lane 18's classification on `μ_64` holds in every field of characteristic `p > 12^32`.** -/
theorem classifies_of_charP {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp : 12 ^ 32 < p)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (2 ^ (5 + 1))) : ClassifiesTriples ζ 5 := by
  intro e hinj pp qq hline
  have hdet := invDet_eq_zero_of_line (hline 0 (by norm_num)) (hline 1 (by norm_num))
    (hline 2 (by norm_num))
  have hsum := detTerms_sum (by norm_num : 3 ≤ 5) hζ e
  rw [hdet, ← eval_polyOf] at hsum
  obtain ⟨β, hβ32, hβ0⟩ := exists_complex_root p hp ζ (pow_32_of_isPrimitiveRoot hζ) e hsum
  have hβ : IsPrimitiveRoot β (2 ^ (5 + 1)) := isPrimitiveRoot_64_of_pow_32 hβ32 (by norm_num)
  rw [eval_polyOf] at hβ0
  have hbal : Bal (unit16 5) e detTerms := bal_of_sum_eq_zero (by norm_num) hβ e detTerms hβ0
  obtain ⟨g, hg, hv⟩ := prove_sound e (zmodModel (by norm_num : 3 ≤ 5)) 40 [] [] detTerms
    stageA_check (by simp) (by simp) hbal
  have hco : g ∈ coinc 6 ∨ g ∈ cosets := by
    rcases hg with hg | hg
    · exact List.mem_append.mp hg
    · exact Or.inl hg
  rcases hco with hco | hco
  · obtain ⟨a, b, ha, hb, hab, heq⟩ := coinc_sound e (unit16 5) (by norm_num) hco hv
    exact absurd heq (hinj a b ha hb hab)
  · exact ⟨g, hco, hv⟩

/-! ## 5. Theorem R1 at `n = 64` in characteristic `> 12^32` -/

/-- **Theorem R1, `n = 64`, rate `1/2`, agreement `33`, any field of characteristic
`p > 12^32` with a primitive `64`-th root of unity (unconditional).** -/
theorem r1_rate_half_n64_of_charP {K : Type*} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    (hp : 12 ^ 32 < p) {ζ : K} (hζ : IsPrimitiveRoot ζ 64) :
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ 64) u 32 q) →
      L.card ≤ 27767032438524099) ∧
    (∃ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ 64) u 32 q) ∧
      L.card = 27767032438524099) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ 64) u 32 q) →
      ¬ HasRep (synd (muSet ζ 64) u) 31 ∅ → L.card * 100 ≤ 94 * 27767032438524099) :=
  r1_rate_half_n64_of_classifies hζ (classifies_of_charP p hp (by norm_num; exact hζ))

/-- **In-tree lists, `n = 64`, rate `1/2`, radius `31`, characteristic `p > 12^32`.** -/
theorem closeCodewords_n64_of_charP {K : Type*} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    (hp : 12 ^ 32 < p) {ζ : K} (hζ : IsPrimitiveRoot ζ 64) :
    (∀ y : Fin 64 → K,
      (Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → K)) y 31).ncard
        ≤ 27767032438524099) ∧
    ∃ y : Fin 64 → K,
      (Code.closeCodewords (ReedSolomon.code (dom64 hζ) 32 : Set (Fin 64 → K)) y 31).ncard
        = 27767032438524099 :=
  closeCodewords_n64_of_classifies hζ (classifies_of_charP p hp (by norm_num; exact hζ))

/-! ## 6. An explicit prime: `p = 2^99 · 3^10 + 1` -/

/-- Binary modular exponentiation with fuel (structural recursion, kernel-reducible). -/
def bpow (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, b, e =>
      if e = 0 then 1
      else if e % 2 = 0 then bpow n f (b * b % n) (e / 2)
      else b * bpow n f (b * b % n) (e / 2) % n

theorem bpow_spec (n : ℕ) : ∀ (f b e : ℕ), e < 2 ^ f →
    ((bpow n f b e : ℕ) : ZMod n) = (b : ZMod n) ^ e := by
  intro f
  induction f with
  | zero =>
      intro b e he
      have : e = 0 := by omega
      subst this; simp [bpow]
  | succ f ih =>
      intro b e he
      have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      have hih := ih (b * b % n) (e / 2) hlt
      rw [ZMod.natCast_mod, Nat.cast_mul] at hih
      have hdiv := Nat.div_add_mod e 2
      by_cases h0 : e = 0
      · subst h0; simp [bpow]
      by_cases h2 : e % 2 = 0
      · simp only [bpow, h0, h2, ite_false, ite_true, hih]
        rw [← sq, ← pow_mul]
        congr 1; omega
      · have h1 : e % 2 = 1 := by omega
        simp only [bpow, h0, h2, ite_false, ZMod.natCast_mod, Nat.cast_mul, hih]
        rw [← sq, ← pow_mul, ← pow_succ']
        congr 1; omega

theorem pow_eq_of_bpow {n : ℕ} (f b e r : ℕ) (he : e < 2 ^ f) (h : bpow n f b e = r) :
    (b : ZMod n) ^ e = r := by
  rw [← bpow_spec n f b e he, h]

theorem pow_ne_one_of_bpow {n : ℕ} (f b e : ℕ) (he : e < 2 ^ f)
    (h : bpow n f b e % n ≠ 1 % n) : (b : ZMod n) ^ e ≠ 1 := by
  rw [← bpow_spec n f b e he]
  intro h'
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at h'
  exact h h'

/-- `p = 2^99 · 3^10 + 1 = 37,426,750,146,438,358,964,489,413,787,123,713 > 12^32`. -/
def pBig : ℕ := 37426750146438358964489413787123713

theorem pBig_sub_one : pBig - 1 = 2 ^ 99 * 3 ^ 10 := by norm_num [pBig]

theorem twelve_pow_lt_pBig : 12 ^ 32 < pBig := by norm_num [pBig]

theorem bpow_pBig_full : bpow pBig 128 5 (pBig - 1) = 1 := by decide +kernel

theorem bpow_pBig_half : bpow pBig 128 5 ((pBig - 1) / 2) % pBig ≠ 1 % pBig := by
  decide +kernel

theorem bpow_pBig_third : bpow pBig 128 5 ((pBig - 1) / 3) % pBig ≠ 1 % pBig := by
  decide +kernel

/-- `p = 2^99 · 3^10 + 1` is prime (Lucas test with witness `5`, kernel-checked). -/
theorem pBig_prime : pBig.Prime := by
  refine lucas_primality pBig ((5 : ℕ) : ZMod pBig) ?_ ?_
  · rw [pow_eq_of_bpow 128 5 (pBig - 1) 1 (by norm_num [pBig]) bpow_pBig_full, Nat.cast_one]
  · intro q hq hdvd
    rw [pBig_sub_one] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      exact pow_ne_one_of_bpow 128 5 _ (by norm_num [pBig]) bpow_pBig_half
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
      exact pow_ne_one_of_bpow 128 5 _ (by norm_num [pBig]) bpow_pBig_third

instance : Fact pBig.Prime := ⟨pBig_prime⟩

/-- A primitive `64`-th root of unity in `𝔽_p`: `5^((p-1)/64)`. -/
def zetaBig : ZMod pBig := ((11222338801589253589093183221854095 : ℕ) : ZMod pBig)

theorem bpow_zeta : bpow pBig 8 11222338801589253589093183221854095 32 = pBig - 1 := by
  decide +kernel

theorem zetaBig_pow_32 : zetaBig ^ 32 = -1 := by
  rw [zetaBig, pow_eq_of_bpow 8 _ 32 _ (by norm_num) bpow_zeta,
    Nat.cast_sub (by norm_num [pBig] : 1 ≤ pBig), ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem zetaBig_primitive : IsPrimitiveRoot zetaBig 64 := by
  have : Fact (2 < pBig) := ⟨by norm_num [pBig]⟩
  simpa using isPrimitiveRoot_64_of_pow_32 zetaBig_pow_32 (ZMod.neg_one_ne_one)

/-- **Theorem R1 over the explicit prime field `𝔽_p`, `p = 2^99 · 3^10 + 1`, `n = 64`, rate
`1/2`, agreement `33` (radius `31`), unconditional.** Every list
`Code.closeCodewords (ReedSolomon.code (dom64 zetaBig_primitive) 32) y 31` has at most
`C(64,31)/64 = 27,767,032,438,524,099` codewords, and some `y` attains it. -/
theorem closeCodewords_n64_zmod_pBig :
    (∀ y : Fin 64 → ZMod pBig,
      (Code.closeCodewords (ReedSolomon.code (dom64 zetaBig_primitive) 32 :
        Set (Fin 64 → ZMod pBig)) y 31).ncard ≤ 27767032438524099) ∧
    ∃ y : Fin 64 → ZMod pBig,
      (Code.closeCodewords (ReedSolomon.code (dom64 zetaBig_primitive) 32 :
        Set (Fin 64 → ZMod pBig)) y 31).ncard = 27767032438524099 :=
  closeCodewords_n64_of_charP pBig twelve_pow_lt_pBig zetaBig_primitive

#print axioms classifies_of_charP
#print axioms r1_rate_half_n64_of_charP
#print axioms closeCodewords_n64_of_charP
#print axioms pBig_prime
#print axioms closeCodewords_n64_zmod_pBig

end ArkLib.ProximityGap.Frontier.S16L29R1
