/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 29)
-/
import ArkLib.Research.ProximityGap.Frontier._S16L29R1Rate12N128

/-!
# Lane 29 — IL₃ on `μ_{2^(m+1)}` in characteristic `> 12^(2^m)`; R1 at `n = 128` over `𝔽_p`

The same resultant transfer as `_S16L29FpTransfer` for every `m ≥ 3`:

* `classifies_of_charP_gen`: lane 18's `ClassifiesTriples ζ m` holds in every field of
  characteristic `p > 12^(2^m)` containing a primitive `2^(m+1)`-th root of unity.
* `r1_rate_half_n128_of_charP`: Theorem R1 at `n = 128`, rate `1/2`, agreement `65`, over every
  field of characteristic `p > 12^64` with a primitive `128`-th root of unity. This is
  **unconditional**.
* `r1_rate_half_n128_zmod_pBig128`: the explicit field `𝔽_p` with
  `p = 2^136 · 3^59 + 1 ≈ 1.23 · 10^69 > 12^64`. Primality is a Lucas certificate with witness 5,
  and `ζ = 5^((p-1)/128)`. Both are checked with `decide +kernel`, with no `native_decide`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L29R1

open Polynomial
open ArkLib.ProximityGap.Frontier.S16L18IL3

theorem isPrimitiveRoot_of_pow_half {K : Type*} [Field K] {ζ : K} {m : ℕ}
    (h : ζ ^ 2 ^ m = -1) (h2 : (-1 : K) ≠ 1) : IsPrimitiveRoot ζ (2 ^ (m + 1)) := by
  have hfull : ζ ^ (2 ^ (m + 1)) = 1 := by
    rw [pow_succ, pow_mul, h]; norm_num
  have hn : ¬ ζ ^ (2 ^ m) = 1 := by rw [h]; exact h2
  have h' := IsPrimitiveRoot.orderOf ζ
  rwa [orderOf_eq_prime_pow hn hfull] at h'

theorem pow_half_of_isPrimitiveRoot {K : Type*} [Field K] {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1))) : ζ ^ 2 ^ m = -1 := by
  have h1 : ζ ^ 2 ^ m * ζ ^ 2 ^ m = 1 := by
    rw [← pow_add, ← two_mul, ← pow_succ']; exact hζ.pow_eq_one
  have h2 : ζ ^ 2 ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by positivity)
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rcases mul_self_eq_one_iff.mp h1 with h | h
  · exact absurd h h2
  · exact h

/-- `Σ_{t ∈ l} X^{val(t(e))}` over `ℤ`, exponents in `ℤ/2^(m+1)`. -/
noncomputable def polyOfG (m : ℕ) (l : List LF) (e : ℕ → ZMod (2 ^ (m + 1))) : ℤ[X] :=
  (l.map fun t => (X : ℤ[X]) ^ (t.ev e (unit16 m)).val).sum

theorem eval_polyOfG {K : Type*} [Field K] (m : ℕ) (ζ : K) (l : List LF)
    (e : ℕ → ZMod (2 ^ (m + 1))) :
    eval ζ ((polyOfG m l e).map (Int.castRingHom K))
      = (l.map fun t => zp ζ (t.ev e (unit16 m))).sum := by
  induction l with
  | nil => simp [polyOfG]
  | cons t l ih =>
      simp only [polyOfG, List.map_cons, List.sum_cons, Polynomial.map_add, eval_add] at ih ⊢
      rw [ih]
      simp [zp]

theorem natDegree_polyOfG (m : ℕ) (l : List LF) (e : ℕ → ZMod (2 ^ (m + 1))) :
    (polyOfG m l e).natDegree ≤ 2 ^ (m + 1) - 1 := by
  induction l with
  | nil => simp [polyOfG]
  | cons t l ih =>
      simp only [polyOfG, List.map_cons, List.sum_cons] at ih ⊢
      refine (natDegree_add_le _ _).trans (max_le ?_ ih)
      rw [natDegree_X_pow]
      have := ZMod.val_lt (t.ev e (unit16 m))
      omega

theorem norm_eval_polyOfG_le (m : ℕ) (β : ℂ) (hβ : ‖β‖ = 1) (l : List LF)
    (e : ℕ → ZMod (2 ^ (m + 1))) :
    ‖eval β ((polyOfG m l e).map (Int.castRingHom ℂ))‖ ≤ l.length := by
  rw [eval_polyOfG]
  induction l with
  | nil => simp
  | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine (norm_add_le _ _).trans ?_
      have : ‖zp β (t.ev e (unit16 m))‖ = 1 := by simp [zp, hβ]
      linarith

/-- `Res(X^(2^m) + 1, f)` with formal degrees `2^m`, `2^(m+1) - 1`. -/
noncomputable def resG (m : ℕ) (f : ℤ[X]) : ℤ :=
  resultant (X ^ 2 ^ m + C 1) f (2 ^ m) (2 ^ (m + 1) - 1)

theorem dvd_resG {K : Type*} [Field K] (m p : ℕ) [CharP K p] (ζ : K) (hζ : ζ ^ 2 ^ m = -1)
    (f : ℤ[X]) (hf : f.natDegree ≤ 2 ^ (m + 1) - 1)
    (h0 : eval ζ (f.map (Int.castRingHom K)) = 0) : (p : ℤ) ∣ resG m f := by
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant (m := 2 ^ m)
    (n := 2 ^ (m + 1) - 1) (X ^ 2 ^ m + C 1 : ℤ[X]) f (by rw [natDegree_X_pow_add_C]) hf
    (Or.inl (by positivity))
  have := congrArg (fun g => eval ζ (g.map (Int.castRingHom K))) hPQ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_one, h0, hζ, map_one, zero_mul, add_zero, neg_add_cancel] at this
  rw [← CharP.intCast_eq_zero_iff K p, resG, ← eq_intCast (Int.castRingHom K), ← this]

theorem resG_complex (m : ℕ) (f : ℤ[X]) (hf : f.natDegree ≤ 2 ^ (m + 1) - 1) :
    ((resG m f : ℤ) : ℂ) = ((X ^ 2 ^ m + C 1 : ℂ[X]).roots.map
      (fun β => eval β (f.map (Int.castRingHom ℂ)))).prod := by
  have hmap : (X ^ 2 ^ m + C 1 : ℤ[X]).map (Int.castRingHom ℂ) = X ^ 2 ^ m + C 1 := by simp
  have hdeg : (X ^ 2 ^ m + C 1 : ℂ[X]).natDegree = 2 ^ m := natDegree_X_pow_add_C
  have h := resultant_eq_prod_eval (X ^ 2 ^ m + C 1 : ℂ[X]) (f.map (Int.castRingHom ℂ))
    (2 ^ (m + 1) - 1) ((natDegree_map_le).trans hf) (IsAlgClosed.splits _)
  rw [hdeg, leadingCoeff_X_pow_add_C (by positivity), one_pow, one_mul, ← hmap,
    resultant_map_map, hmap] at h
  rw [resG, ← h]
  rfl

theorem norm_of_pow_half {β : ℂ} {m : ℕ} (h : β ^ 2 ^ m = -1) : ‖β‖ = 1 := by
  have : ‖β‖ ^ 2 ^ m = 1 := by rw [← norm_pow, h, norm_neg, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity)).mp this

theorem exists_complex_root_gen {K : Type*} [Field K] (m p : ℕ) [CharP K p]
    (hp : 12 ^ 2 ^ m < p) (ζ : K) (hζ : ζ ^ 2 ^ m = -1) (e : ℕ → ZMod (2 ^ (m + 1)))
    (h0 : eval ζ ((polyOfG m detTerms e).map (Int.castRingHom K)) = 0) :
    ∃ β : ℂ, β ^ 2 ^ m = -1 ∧
      eval β ((polyOfG m detTerms e).map (Int.castRingHom ℂ)) = 0 := by
  set f := polyOfG m detTerms e
  have hf := natDegree_polyOfG m detTerms e
  have hdvd := dvd_resG m p ζ hζ f hf h0
  have hroot : ∀ β ∈ (X ^ 2 ^ m + C 1 : ℂ[X]).roots, β ^ 2 ^ m = -1 := by
    intro β hβ
    have hne : (X ^ 2 ^ m + C 1 : ℂ[X]) ≠ 0 := X_pow_add_C_ne_zero (by positivity) _
    have := (mem_roots hne).mp hβ
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at this
    linear_combination this
  have hbound : ‖((resG m f : ℤ) : ℂ)‖ ≤ 12 ^ 2 ^ m := by
    rw [resG_complex m f hf]
    refine (norm_prod_le _ _ (fun β hβ => ?_)).trans ?_
    · have := norm_eval_polyOfG_le m β (norm_of_pow_half (hroot β hβ)) detTerms e
      have hl : detTerms.length = 12 := rfl
      rw [hl] at this
      exact_mod_cast this
    · have hc := card_roots' (X ^ 2 ^ m + C 1 : ℂ[X])
      rw [natDegree_X_pow_add_C] at hc
      exact pow_le_pow_right₀ (by norm_num) hc
  have hzero : resG m f = 0 := by
    by_contra hne
    have h1 : p ≤ (resG m f).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
      (Int.natCast_dvd.mp hdvd)
    have h2 : ((resG m f).natAbs : ℝ) ≤ 12 ^ 2 ^ m := by
      rw [Complex.norm_intCast] at hbound
      rw [Nat.cast_natAbs]
      simpa using hbound
    have h3 : (p : ℝ) ≤ 12 ^ 2 ^ m := (Nat.cast_le.mpr h1).trans h2
    have h4 : ((12 ^ 2 ^ m : ℕ) : ℝ) < p := Nat.cast_lt.mpr hp
    push_cast at h4
    linarith
  have hprod := resG_complex m f hf
  rw [hzero, Int.cast_zero] at hprod
  obtain ⟨β, hβ, hβ0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod.symm)
  exact ⟨β, hroot β hβ, hβ0⟩

/-- **Lane 18's classification on `μ_{2^(m+1)}`, `m ≥ 3`, holds in every field of
characteristic `p > 12^(2^m)`.** -/
theorem classifies_of_charP_gen {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m) (p : ℕ) [CharP K p]
    (hp : 12 ^ 2 ^ m < p) {ζ : K} (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1))) :
    ClassifiesTriples ζ m := by
  intro e hinj pp qq hline
  have hdet := invDet_eq_zero_of_line (hline 0 (by norm_num)) (hline 1 (by norm_num))
    (hline 2 (by norm_num))
  have hsum := detTerms_sum hm hζ e
  rw [hdet, ← eval_polyOfG] at hsum
  obtain ⟨β, hβh, hβ0⟩ :=
    exists_complex_root_gen m p hp ζ (pow_half_of_isPrimitiveRoot hζ) e hsum
  have hβ : IsPrimitiveRoot β (2 ^ (m + 1)) := isPrimitiveRoot_of_pow_half hβh (by norm_num)
  rw [eval_polyOfG] at hβ0
  have hbal : Bal (unit16 m) e detTerms := bal_of_sum_eq_zero hm hβ e detTerms hβ0
  obtain ⟨g, hg, hv⟩ := prove_sound e (zmodModel hm) 40 [] [] detTerms
    stageA_check (by simp) (by simp) hbal
  have hco : g ∈ coinc 6 ∨ g ∈ cosets := by
    rcases hg with hg | hg
    · exact List.mem_append.mp hg
    · exact Or.inl hg
  rcases hco with hco | hco
  · obtain ⟨a, b, ha, hb, hab, heq⟩ := coinc_sound e (unit16 m) (by norm_num) hco hv
    exact absurd heq (hinj a b ha hb hab)
  · exact ⟨g, hco, hv⟩

/-- **Theorem R1, `n = 128`, rate `1/2`, agreement `65`, every field of characteristic
`p > 12^64` with a primitive `128`-th root of unity (unconditional).** -/
theorem r1_rate_half_n128_of_charP {K : Type*} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    (hp : 12 ^ 64 < p) {ζ : K} (hζ : IsPrimitiveRoot ζ 128) :
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ 128) u 64 q) →
      L.card ≤ 184239584937908329739504521356773475) ∧
    (∃ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ 128) u 64 q) ∧
      L.card = 184239584937908329739504521356773475) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ 128) u 64 q) →
      ¬ HasRep (synd (muSet ζ 128) u) 63 ∅ →
        L.card * 100 ≤ 73 * 184239584937908329739504521356773475) :=
  r1_rate_half_n128_of_classifies hζ
    (classifies_of_charP_gen (m := 6) (by norm_num) p (by norm_num; exact hp)
      (by norm_num; exact hζ))

/-! ## An explicit prime above `12^64`: `p = 2^136 · 3^59 + 1` -/

/-- `p = 2^136 · 3^59 + 1`. -/
def pBig128 : ℕ := 1230930233549712815768913265644459361373152079605635085651032315789313

theorem pBig128_sub_one : pBig128 - 1 = 2 ^ 136 * 3 ^ 59 := by norm_num [pBig128]

theorem twelve_pow_lt_pBig128 : 12 ^ 64 < pBig128 := by norm_num [pBig128]

theorem bpow_pBig128_full : bpow pBig128 256 5 (pBig128 - 1) = 1 := by decide +kernel

theorem bpow_pBig128_half : bpow pBig128 256 5 ((pBig128 - 1) / 2) % pBig128 ≠ 1 % pBig128 := by
  decide +kernel

theorem bpow_pBig128_third :
    bpow pBig128 256 5 ((pBig128 - 1) / 3) % pBig128 ≠ 1 % pBig128 := by
  decide +kernel

theorem pBig128_prime : pBig128.Prime := by
  refine lucas_primality pBig128 ((5 : ℕ) : ZMod pBig128) ?_ ?_
  · rw [pow_eq_of_bpow 256 5 (pBig128 - 1) 1 (by norm_num [pBig128]) bpow_pBig128_full,
      Nat.cast_one]
  · intro q hq hdvd
    rw [pBig128_sub_one] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      exact pow_ne_one_of_bpow 256 5 _ (by norm_num [pBig128]) bpow_pBig128_half
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
      exact pow_ne_one_of_bpow 256 5 _ (by norm_num [pBig128]) bpow_pBig128_third

instance : Fact pBig128.Prime := ⟨pBig128_prime⟩

/-- A primitive `128`-th root of unity in `𝔽_p`: `5^((p-1)/128)`. -/
def zetaBig128 : ZMod pBig128 :=
  ((504101375090120059948784505266365265998046004698818481037272778259735 : ℕ) : ZMod pBig128)

theorem bpow_zeta128 :
    bpow pBig128 8 504101375090120059948784505266365265998046004698818481037272778259735 64
      = pBig128 - 1 := by
  decide +kernel

theorem zetaBig128_primitive : IsPrimitiveRoot zetaBig128 128 := by
  have : Fact (2 < pBig128) := ⟨by norm_num [pBig128]⟩
  have h64 : zetaBig128 ^ 2 ^ 6 = -1 := by
    rw [zetaBig128, show 2 ^ 6 = 64 by norm_num,
      pow_eq_of_bpow 8 _ 64 _ (by norm_num) bpow_zeta128,
      Nat.cast_sub (by norm_num [pBig128] : 1 ≤ pBig128), ZMod.natCast_self, Nat.cast_one,
      zero_sub]
  simpa using isPrimitiveRoot_of_pow_half h64 ZMod.neg_one_ne_one

/-- **Theorem R1 over the explicit prime field `𝔽_p`, `p = 2^136 · 3^59 + 1`, `n = 128`, rate
`1/2`, agreement `65` (unconditional).** -/
theorem r1_rate_half_n128_zmod_pBig128 :
    (∀ (u : ZMod pBig128 → ZMod pBig128) (L : Finset (ZMod pBig128)[X]),
      (∀ q ∈ L, IsMem (muSet zetaBig128 128) u 64 q) →
      L.card ≤ 184239584937908329739504521356773475) ∧
    (∃ (u : ZMod pBig128 → ZMod pBig128) (L : Finset (ZMod pBig128)[X]),
      (∀ q ∈ L, IsMem (muSet zetaBig128 128) u 64 q) ∧
      L.card = 184239584937908329739504521356773475) ∧
    (∀ (u : ZMod pBig128 → ZMod pBig128) (L : Finset (ZMod pBig128)[X]),
      (∀ q ∈ L, IsMem (muSet zetaBig128 128) u 64 q) →
      ¬ HasRep (synd (muSet zetaBig128 128) u) 63 ∅ →
        L.card * 100 ≤ 73 * 184239584937908329739504521356773475) :=
  r1_rate_half_n128_of_charP pBig128 twelve_pow_lt_pBig128 zetaBig128_primitive

#print axioms classifies_of_charP_gen
#print axioms r1_rate_half_n128_of_charP
#print axioms r1_rate_half_n128_zmod_pBig128

end ArkLib.ProximityGap.Frontier.S16L29R1
