/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic

/-!
# Adjacent half-rate failures, `k`/`(k+1)`-hit caps, and Proth primality witness

Standalone Mathlib-only formalization of §6 ("Adjacent failures and prime witnesses") of
`docs/research/proximity-gap/exchanged-hits.md` (`lines 257–300`):

1. **`proth_prime_of_pow_neg_one`:** if `p = b * 2 ^ e + 1` with `0 < e`, `b` odd, `b < 2 ^ e`,
   and some `a : ZMod p` satisfies `a ^ (b * 2 ^ (e - 1)) = -1`, then `p.Prime`.
   Covers all three §6 witnesses: `P = 5 * 2 ^ 25 + 1`, `p_64 = b_64 * 2 ^ 128 + 1`, and
   `p_128 = b_128 * 2 ^ 128 + 1` (plus any Proth-type sponsor prime).
2. **`adjacent_half_poly_spec` & `adjacent_half_poly_inj`:** for any field `F`, any `k > 0`,
   any `lam : F`, and any `(k + 1)`-subset `S : Finset F` with `0 ∉ S` and
   `(∏ s ∈ S, (Polynomial.X - Polynomial.C s)).eval 0 = lam`, there exists a polynomial
   `f : Polynomial F` with:
   - `f.natDegree < k`,
   - `∀ s ∈ S, f.eval s = s ^ k + lam * s⁻¹` (agreement on `S` with centre `x ^ k + λ / x`),
   - uniqueness of `S` from `f` (injective family across all `(k + 1)`-subsets with `L_S(0) = λ`).
3. **`rotation_class_card_eq`:** when `S` ranges over `(k + 1)`-subsets of `G = {x : x ^ n = 1}`
   with `IsPrimitiveRoot z n`, `Even n`, `0 < n`, `G.card = n`, `Odd (k + 1)`, and
   `Nat.Coprime (k + 1) n`, multiplying by `z ^ j` bijects the classes `{S : L_S(0) = lam}` onto
   each other, so every class has exact size `n.choose (k + 1) / n` (and `n ∣ n.choose (k + 1)`).
4. **`k_hit_card_le_choose`, `k_hit_attained_by_monomial`, `k_plus_one_hit_mul_le_choose`:**
   - at `k` hits on `G`, any injective family of `deg < k` polynomials each hitting `y` on a
     `k`-subset has size at most `G.card.choose k`, attained by `f_S(X) = X ^ k - L_S(X)` on
     `x ^ k`;
   - at `k + 1` hits on `G`, any family of distinct `deg < k` polynomials each hitting `y` on at
     least `k + 1` sites satisfies `M.card * (k + 1) ≤ G.card.choose k`.

Note: Standalone Mathlib-only structural results from §6 of `exchanged-hits.md`; they do not
execute the large `128`-bit modular exponentiations in the Lean kernel or alter
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.ExchangedHitsAdjacent

open Finset Polynomial
open scoped BigOperators

section ProthPrimality

/-- Proth primality theorem (`exchanged-hits.md` §6): if `p = b * 2 ^ e + 1` with `0 < e`,
`b` odd, `b < 2 ^ e`, and `∃ a : ZMod p, a ^ (b * 2 ^ (e - 1)) = -1`, then `p.Prime`. -/
theorem proth_prime_of_pow_neg_one {b e : ℕ} (he : 0 < e) (hb_odd : b % 2 = 1)
    (hb_lt : b < 2 ^ e) (hwit : ∃ a : ZMod (b * 2 ^ e + 1), a ^ (b * 2 ^ (e - 1)) = -1) :
    (b * 2 ^ e + 1).Prime := by
  set p := b * 2 ^ e + 1
  have hp_pos : 2 ≤ p := by
    have h2e : 2 ≤ 2 ^ e := by
      have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
      simpa using this
    have hb1 : 1 ≤ b := by omega
    have : 2 ≤ b * 2 ^ e := le_trans h2e (Nat.le_mul_of_pos_left _ hb1)
    omega
  obtain ⟨a, ha⟩ := hwit
  have hp_odd : p % 2 = 1 := by
    have hd : 2 ∣ b * 2 ^ e := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) b
    have : b * 2 ^ e % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  -- Show every prime divisor q of p satisfies 2 ^ e + 1 ≤ q.
  have hdiv_ge : ∀ q : ℕ, q.Prime → q ∣ p → 2 ^ e + 1 ≤ q := by
    intro q hq hqp
    have : Fact q.Prime := ⟨hq⟩
    have hq_ne2 : q ≠ 2 := by
      intro h2; subst h2; omega
    have hq_odd : (2 : ZMod q) ≠ 0 := by
      intro h0
      have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
      exact hq_ne2 ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hq.ne_one)
    let aq : ZMod q := ZMod.castHom hqp (ZMod q) a
    have haq_half : aq ^ (b * 2 ^ (e - 1)) = -1 := by
      have h := congrArg (ZMod.castHom hqp (ZMod q)) ha
      simpa [aq, map_pow, map_neg, map_one] using h
    have haq_full : aq ^ (b * 2 ^ e) = 1 := by
      have hpow : b * 2 ^ e = b * 2 ^ (e - 1) * 2 := by
        rw [mul_assoc, ← pow_succ, show e - 1 + 1 = e by omega]
      rw [hpow, pow_mul, haq_half]; ring
    have haq_ne0 : aq ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by
        have : 0 < 2 ^ (e - 1) := Nat.pos_of_ne_zero (by positivity)
        have : 0 < b := by omega
        positivity)] at haq_half
      exact zero_ne_one (by linear_combination -haq_half)
    have hord_dvd_full : orderOf aq ∣ b * 2 ^ e := orderOf_dvd_of_pow_eq_one haq_full
    have hord_ndvd_half : ¬ (orderOf aq ∣ b * 2 ^ (e - 1)) := by
      intro hd
      have h1 : aq ^ (b * 2 ^ (e - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      rw [haq_half] at h1
      exact hq_odd (by linear_combination -h1)
    have h2e_dvd_ord : 2 ^ e ∣ orderOf aq := by
      have hfac_b : ¬ (2 ∣ b) := by omega
      have hcop : Nat.Coprime (2 ^ e) b := (Nat.prime_two.coprime_iff_not_dvd.mpr hfac_b).pow_left e
      have hpos_ord : 0 < orderOf aq :=
        Nat.pos_of_dvd_of_pos hord_dvd_full (by
          have h2p : 0 < 2 ^ e := Nat.pos_of_ne_zero (pow_ne_zero e (by decide))
          have hbp : 0 < b := by omega
          exact Nat.mul_pos hbp h2p)
      -- Write orderOf aq = 2 ^ t * c with c odd; then c ∣ b and t ≥ e.
      set ord := orderOf aq
      set t := ord.factorization 2
      have h2t_dvd : 2 ^ t ∣ ord := Nat.ordProj_dvd ord 2
      obtain ⟨c, hc⟩ := h2t_dvd
      have h2_ndvd_c : ¬ (2 ∣ c) := by
        intro hc2
        have h2s : 2 ^ (t + 1) ∣ ord := by
          rw [hc, pow_succ]
          exact mul_dvd_mul_left (2 ^ t) hc2
        have hle : t + 1 ≤ t := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
          (by omega)).mp h2s
        omega
      have hc_dvd_b : c ∣ b := by
        have hcb : c ∣ b * 2 ^ e := dvd_trans ⟨2 ^ t, by rw [hc, mul_comm]⟩ hord_dvd_full
        have hcop_c := (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_c).symm.pow_right e
        exact hcop_c.dvd_of_dvd_mul_right hcb
      have ht_ge : e ≤ t := by
        by_contra hlt
        push Not at hlt
        have h2t_dvd_half : 2 ^ t ∣ 2 ^ (e - 1) := Nat.pow_dvd_pow 2 (by omega)
        exact hord_ndvd_half (by
          rw [hc, mul_comm b (2 ^ (e - 1))]
          exact mul_dvd_mul h2t_dvd_half hc_dvd_b)
      exact dvd_trans (Nat.pow_dvd_pow 2 ht_ge) ⟨c, hc⟩
    have hord_dvd_qm1 : orderOf aq ∣ q - 1 := by
      have hf : aq ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one haq_ne0
      exact orderOf_dvd_of_pow_eq_one hf
    have h2e_le : 2 ^ e ≤ q - 1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (dvd_trans h2e_dvd_ord hord_dvd_qm1)
    omega
  -- p has a prime divisor q ≤ √p if composite, contradicting 2 ^ e + 1 ≤ q.
  by_contra hnp
  obtain ⟨q, hq_prime, hq_dvd, hq_sq⟩ : ∃ q, q.Prime ∧ q ∣ p ∧ q * q ≤ p := by
    have hmin := Nat.minFac_prime (by omega : p ≠ 1)
    refine ⟨p.minFac, hmin, Nat.minFac_dvd p, ?_⟩
    have hle := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    simpa [pow_two] using hle
  have hq_ge : 2 ^ e + 1 ≤ q := hdiv_ge q hq_prime hq_dvd
  have hsq_gt : p < (2 ^ e + 1) * (2 ^ e + 1) := by
    have h1 : b * 2 ^ e < 2 ^ e * 2 ^ e :=
      Nat.mul_lt_mul_of_pos_right hb_lt (Nat.pos_of_ne_zero (pow_ne_zero e (by decide)))
    have hexp : (2 ^ e + 1) * (2 ^ e + 1) = 2 ^ e * 2 ^ e + 2 * 2 ^ e + 1 := by ring
    omega
  have hsq_le : (2 ^ e + 1) * (2 ^ e + 1) ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
  omega

end ProthPrimality

section AdjacentFailures

variable {F : Type*} [Field F]

/-- Monic locator polynomial `L_S(X) = ∏ s ∈ S, (X - C s)`. -/
noncomputable def locPoly (S : Finset F) : Polynomial F :=
  ∏ s ∈ S, (X - C s)

lemma locPoly_monic (S : Finset F) : (locPoly S).Monic := by
  unfold locPoly
  exact Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C s

lemma locPoly_natDegree (S : Finset F) : (locPoly S).natDegree = S.card := by
  unfold locPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C s)]
  simp

lemma locPoly_eval (S : Finset F) (x : F) : (locPoly S).eval x = ∏ s ∈ S, (x - s) := by
  unfold locPoly
  simp [Polynomial.eval_prod]

lemma locPoly_eval_eq_zero_iff (S : Finset F) (x : F) :
    (locPoly S).eval x = 0 ↔ x ∈ S := by
  rw [locPoly_eval, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- Adjacent half-rate construction (`exchanged-hits.md` §6): for any `(k + 1)`-subset `S ⊆ F`
with `L_S(0) = lam`, there exists a polynomial `f` of `natDegree < k` such that
`X * f = X ^ (k + 1) + C lam - L_S(X)` and `f.eval s = s ^ k + lam * s⁻¹` for every `s ∈ S`
(when `0 ∉ S`). -/
theorem adjacent_half_poly_spec {k : ℕ} (hk : 0 < k) (lam : F) (S : Finset F)
    (hcard : S.card = k + 1) (hlam : (locPoly S).eval 0 = lam) :
    ∃ f : Polynomial F,
      X * f = X ^ (k + 1) + C lam - locPoly S ∧
      f.natDegree < k ∧
      (∀ s ∈ S, s ≠ 0 → f.eval s = s ^ k + lam * s⁻¹) := by
  set Q : Polynomial F := X ^ (k + 1) + C lam - locPoly S
  have hQ0 : Q.eval 0 = 0 := by
    simp only [Q, eval_sub, eval_add, eval_pow, eval_X, eval_C, hlam]
    rw [zero_pow (by omega)]; ring
  have hdvd : X ∣ Q := by
    rw [show (X : Polynomial F) = X - C 0 by simp]
    exact Polynomial.dvd_iff_isRoot.mpr hQ0
  obtain ⟨f, hf⟩ := hdvd
  have hQ_deg : Q.natDegree ≤ k := by
    have hL_monic := locPoly_monic S
    have hL_deg : (locPoly S).natDegree = k + 1 := by rw [locPoly_natDegree, hcard]
    have hX_monic : (X ^ (k + 1) + C lam : Polynomial F).Monic := by
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow (k + 1))
      exact Polynomial.degree_C_le.trans_lt (by
        rw [Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (Nat.succ_pos k))
    have hX_deg : (X ^ (k + 1) + C lam : Polynomial F).natDegree = k + 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    by_cases hgt : k + 1 < m
    · simp only [Q, coeff_sub]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [hX_deg]; exact hgt : (X ^ (k + 1) + C lam).natDegree < m),
        Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [hL_deg]; exact hgt : (locPoly S).natDegree < m), sub_self]
    · have hmeq : m = k + 1 := by omega
      rw [hmeq]
      simp only [Q, coeff_sub]
      have hXc : (X ^ (k + 1) + C lam : Polynomial F).coeff (k + 1) = 1 := by
        have := hX_monic.leadingCoeff
        rwa [Polynomial.leadingCoeff, hX_deg] at this
      have hLc : (locPoly S).coeff (k + 1) = 1 := by
        have := hL_monic.leadingCoeff
        rwa [Polynomial.leadingCoeff, hL_deg] at this
      rw [hXc, hLc, sub_self]
  have hf_deg : f.natDegree < k := by
    by_cases hf0 : f = 0
    · subst hf0; simp [hk]
    · have hmul_deg : (X * f).natDegree = f.natDegree + 1 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero) hf0, Polynomial.natDegree_X, add_comm]
      have : f.natDegree + 1 ≤ k := by rw [← hmul_deg, ← hf]; exact hQ_deg
      omega
  refine ⟨f, hf.symm, hf_deg, fun s hs hs0 => ?_⟩
  have hL0 : (locPoly S).eval s = 0 := (locPoly_eval_eq_zero_iff S s).mpr hs
  have hval : s * f.eval s = s ^ (k + 1) + lam := by
    have := congrArg (Polynomial.eval s) hf
    simp only [Q, eval_mul, eval_X, eval_sub, eval_add, eval_pow, eval_C, hL0, sub_zero] at this
    exact this.symm
  refine mul_left_cancel₀ hs0 ?_
  rw [hval, mul_add, ← pow_succ', mul_left_comm, mul_inv_cancel₀ hs0, mul_one]

/-- Distinct `(k + 1)`-subsets with the same constant term `λ` yield distinct polynomials `f_S`. -/
theorem adjacent_half_poly_inj {k : ℕ} {lam : F} {S S' : Finset F}
    {f : Polynomial F}
    (hS : X * f = X ^ (k + 1) + C lam - locPoly S)
    (hS' : X * f = X ^ (k + 1) + C lam - locPoly S') :
    S = S' := by
  have hL : locPoly S = locPoly S' := by
    have := hS.symm.trans hS'
    linear_combination -this
  ext x
  rw [← locPoly_eval_eq_zero_iff S x, ← locPoly_eval_eq_zero_iff S' x, hL]

/-- Rotation equivariance (`exchanged-hits.md` §6): for a cyclic subgroup `G` of size `n`
generated by a primitive `n`th root `z`, when `Nat.Coprime (k + 1) n`, every constant-term class
`{S ⊆ G : |S| = k + 1, L_S(0) = lam}` (`lam ∈ G` if `k + 1` odd, or `(-1)^(k+1) * L_S(0)`)
has the exact same size `n.choose (k + 1) / n` (and `n ∣ n.choose (k + 1)`). -/
theorem rotation_class_card_eq [DecidableEq F] {n k : ℕ} {z : F}
    (hz : IsPrimitiveRoot z n) (hn : 0 < n) (heven : Even n)
    (G : Finset F) (hG_mem : ∀ x, x ∈ G ↔ ∃ i < n, x = z ^ i)
    (hcop : Nat.Coprime (k + 1) n) (hodd : Odd (k + 1)) :
    let cls := fun lam : F =>
      (G.powersetCard (k + 1)).filter (fun S => (locPoly S).eval 0 = lam)
    (∀ lam ∈ G, (cls lam).card = (cls 1).card) ∧
    (G.card = n) ∧
    (n * (cls 1).card = n.choose (k + 1)) := by
  dsimp only
  set cls := fun lam : F =>
    (G.powersetCard (k + 1)).filter (fun S => (locPoly S).eval 0 = lam)
  have hz0 : z ≠ 0 := hz.ne_zero (by omega)
  have hG_eq : G = (Finset.range n).image (fun i => z ^ i) := by
    ext x; rw [hG_mem]; simp [Finset.mem_range, eq_comm]
  have hz_inj : Set.InjOn (fun i : ℕ => z ^ i) (Finset.range n : Set ℕ) := by
    intro i hi j hj hij
    exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  have hG_card : G.card = n := by
    rw [hG_eq, Finset.card_image_of_injOn hz_inj, Finset.card_range]
  have hG_mul : ∀ g ∈ G, ∀ x ∈ G, g * x ∈ G := by
    intro g hg x hx
    obtain ⟨ig, _, rfl⟩ := (hG_mem g).mp hg
    obtain ⟨ix, _, rfl⟩ := (hG_mem x).mp hx
    refine (hG_mem _).mpr ⟨(ig + ix) % n, Nat.mod_lt _ hn, ?_⟩
    rw [← pow_add]
    conv_lhs => rw [← Nat.div_add_mod (ig + ix) n, pow_add, pow_mul, hz.pow_eq_one,
      one_pow, one_mul]
  have hG_inv : ∀ g ∈ G, g⁻¹ ∈ G := by
    intro g hg
    obtain ⟨ig, hig, rfl⟩ := (hG_mem g).mp hg
    refine (hG_mem _).mpr ⟨(n - ig) % n, Nat.mod_lt _ hn, ?_⟩
    have hzg : z ^ ig ≠ 0 := pow_ne_zero ig hz0
    refine mul_left_cancel₀ hzg ?_
    rw [mul_inv_cancel₀ hzg, ← pow_add]
    have hmod : z ^ ((n - ig) % n) = z ^ (n - ig) := by
      conv_rhs => rw [← Nat.div_add_mod (n - ig) n, pow_add, pow_mul, hz.pow_eq_one,
        one_pow, one_mul]
    rw [pow_add, hmod, ← pow_add, show ig + (n - ig) = n by omega, hz.pow_eq_one]
  have hG_pow_surj : ∀ lam ∈ G, ∃ g ∈ G, g ^ (k + 1) = lam := by
    intro lam hlam
    obtain ⟨il, _, rfl⟩ := (hG_mem lam).mp hlam
    obtain ⟨u, hu⟩ : ∃ u : ℕ, (k + 1) * u % n = 1 % n := by
      have hgcd : Nat.gcd (k + 1) n = 1 := hcop
      have hbez := Nat.gcd_eq_gcd_ab (k + 1) n
      rw [hgcd] at hbez
      let u0 : ℤ := Nat.gcdA (k + 1) n % (n : ℤ)
      have hu0_nn : 0 ≤ u0 := Int.emod_nonneg _ (by omega)
      refine ⟨u0.toNat, ?_⟩
      have hcast : ((k + 1) * u0.toNat : ℤ) ≡ 1 [ZMOD n] := by
        rw [Int.toNat_of_nonneg hu0_nn]
        rw [Int.modEq_iff_dvd]
        refine ⟨Nat.gcdB (k + 1) n + (k + 1) * (Nat.gcdA (k + 1) n / n), ?_⟩
        have hdm : (n : ℤ) * (Nat.gcdA (k + 1) n / n) + Nat.gcdA (k + 1) n % n =
            Nat.gcdA (k + 1) n := Int.mul_ediv_add_emod (Nat.gcdA (k + 1) n) n
        push_cast at hbez
        have h1 : (1 : ℤ) - (k + 1 : ℤ) * (Nat.gcdA (k + 1) n % n) =
            (n : ℤ) * (Nat.gcdB (k + 1) n + (k + 1 : ℤ) * (Nat.gcdA (k + 1) n / n)) := by
          linear_combination hbez - (k + 1 : ℤ) * hdm
        exact h1
      exact_mod_cast (show ((k + 1) * u0.toNat : ℤ) % n = 1 % n from hcast)
    refine ⟨z ^ (u * il % n), (hG_mem _).mpr ⟨u * il % n, Nat.mod_lt _ hn, rfl⟩, ?_⟩
    rw [← pow_mul]
    have hmod_eq : ∀ m : ℕ, z ^ m = z ^ (m % n) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]
    rw [hmod_eq, hmod_eq il]
    congr 1
    calc (u * il % n * (k + 1)) % n
        = ((u * il) * (k + 1)) % n := by rw [Nat.mod_mul_mod]
      _ = (((k + 1) * u) * il) % n := by ring_nf
      _ = (((k + 1) * u % n) * il) % n := by rw [Nat.mod_mul_mod]
      _ = ((1 % n) * il) % n := by rw [hu]
      _ = il % n := by rw [Nat.mod_mul_mod, one_mul]
  have hscale_eval : ∀ (g : F) (S : Finset F), g ≠ 0 → S.card = k + 1 →
      (locPoly (S.image (· * g))).eval 0 = g ^ (k + 1) * (locPoly S).eval 0 := by
    intro g S hg hScard
    rw [locPoly_eval, locPoly_eval,
      Finset.prod_image (fun x _ y _ h => mul_left_injective₀ hg h)]
    have h1 : ∀ s ∈ S, (0 : F) - s * g = g * ((0 : F) - s) := fun s _ => by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, hScard]
  have hcls_eq : ∀ lam ∈ G, (cls lam).card = (cls 1).card := by
    intro lam hlam
    obtain ⟨g, hgG, hgpow⟩ := hG_pow_surj lam hlam
    have hg0 : g ≠ 0 := by
      obtain ⟨ig, _, rfl⟩ := (hG_mem g).mp hgG; exact pow_ne_zero ig hz0
    have hgiG : g⁻¹ ∈ G := hG_inv g hgG
    have hgi0 : g⁻¹ ≠ 0 := inv_ne_zero hg0
    refine (Finset.card_bij (fun S _ => S.image (· * g)) ?_ ?_ ?_).symm
    · intro S hS
      have hSm := Finset.mem_filter.mp hS
      have hSp := Finset.mem_powersetCard.mp hSm.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [mul_comm]; exact hG_mul g hgG x (hSp.1 hx)
      · rw [Finset.card_image_of_injOn (fun x _ y _ h => mul_left_injective₀ hg0 h), hSp.2]
      · rw [hscale_eval g S hg0 hSp.2, hgpow, hSm.2, mul_one]
    · intro S1 _ S2 _ heq
      ext x; constructor
      · intro hx
        have hm : x * g ∈ S2.image (· * g) := heq ▸ Finset.mem_image_of_mem _ hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
        rwa [← mul_left_injective₀ hg0 hyx]
      · intro hx
        have hm : x * g ∈ S1.image (· * g) := heq.symm ▸ Finset.mem_image_of_mem _ hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
        rwa [← mul_left_injective₀ hg0 hyx]
    · intro T hT
      have hTm := Finset.mem_filter.mp hT
      have hTp := Finset.mem_powersetCard.mp hTm.1
      refine ⟨T.image (· * g⁻¹), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩,
        ?_⟩
      · intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [mul_comm]; exact hG_mul g⁻¹ hgiG x (hTp.1 hx)
      · rw [Finset.card_image_of_injOn (fun x _ y _ h => mul_left_injective₀ hgi0 h), hTp.2]
      · rw [hscale_eval g⁻¹ T hgi0 hTp.2, hTm.2, inv_pow, hgpow, inv_mul_cancel₀
          (by obtain ⟨il, _, rfl⟩ := (hG_mem lam).mp hlam; exact pow_ne_zero il hz0)]
      · ext y; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa [inv_mul_cancel_right₀ hg0] using hx
        · intro hy; exact ⟨y * g⁻¹, ⟨y, hy, rfl⟩, inv_mul_cancel_right₀ hg0 y⟩
  have hmem_G : ∀ S ∈ G.powersetCard (k + 1), (locPoly S).eval 0 ∈ G := by
    intro S hS
    have hSp := Finset.mem_powersetCard.mp hS
    have hprod_G : ∀ T : Finset F, T ⊆ G → ∏ s ∈ T, s ∈ G := by
      intro T hT
      induction T using Finset.cons_induction with
      | empty => simpa using (hG_mem 1).mpr ⟨0, hn, by simp⟩
      | cons a T ha ih =>
        rw [Finset.prod_cons]
        exact hG_mul a (hT (Finset.mem_cons_self a T)) _
          (ih (fun x hx => hT (Finset.mem_cons_of_mem hx)))
    have hev : (locPoly S).eval 0 = (-1) ^ (k + 1) * ∏ s ∈ S, s := by
      rw [locPoly_eval]
      have h1 : ∀ s ∈ S, (0 : F) - s = (-1) * s := fun s _ => by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, hSp.2]
    rw [hev, hodd.neg_one_pow]
    have hnegn1 : (-1 : F) ∈ G := by
      obtain ⟨m, hm⟩ := heven
      have hsq : (z ^ m) ^ 2 = 1 := by
        rw [← pow_mul, show m * 2 = n by omega, hz.pow_eq_one]
      have hne1 : z ^ m ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      have hzm : z ^ m = -1 := by
        have hfac : (z ^ m - 1) * (z ^ m + 1) = 0 := by linear_combination hsq
        exact eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1))
      exact (hG_mem (-1)).mpr ⟨m, by omega, hzm.symm⟩
    exact hG_mul (-1) hnegn1 _ (hprod_G S hSp.1)
  have htot : ∑ lam ∈ G, (cls lam).card = (G.powersetCard (k + 1)).card := by
    exact (Finset.card_eq_sum_card_fiberwise (f := fun S => (locPoly S).eval 0) hmem_G).symm
  have hsum_eq : ∑ lam ∈ G, (cls lam).card = n * (cls 1).card := by
    rw [Finset.sum_congr rfl hcls_eq, Finset.sum_const, smul_eq_mul, hG_card]
  refine ⟨hcls_eq, hG_card, ?_⟩
  rw [← hsum_eq, htot, Finset.card_powersetCard, hG_card]

/-- At `k` hits (`exchanged-hits.md` §6), distinct polynomials of `natDegree < k` agree with `y`
on distinct `k`-subsets of `G`, bounding the list size by `G.card.choose k`. -/
theorem k_hit_card_le_choose {μ : Type*}
    (G : Finset F) (M : Finset μ) (H : μ → Finset F) (g : μ → Polynomial F)
    (y : F → F) (k : ℕ)
    (hH_sub : ∀ m ∈ M, H m ⊆ G) (hH_card : ∀ m ∈ M, (H m).card = k)
    (hdeg : ∀ m ∈ M, (g m).natDegree < k)
    (hagree : ∀ m ∈ M, ∀ x ∈ H m, (g m).eval x = y x)
    (hginj : Set.InjOn g (M : Set μ)) :
    M.card ≤ G.card.choose k := by
  classical
  have hHinj : Set.InjOn H (M : Set μ) := by
    intro m1 hm1 m2 hm2 heq
    have hdiff_deg : (g m1 - g m2).natDegree < k := by
      have h1 := hdeg m1 hm1; have h2 := hdeg m2 hm2
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 h2)
    have hzero : g m1 - g m2 = 0 := by
      by_contra hne
      have hcard_roots : (H m1).card ≤ (g m1 - g m2).natDegree := by
        refine le_trans ?_ (Polynomial.card_roots' (g m1 - g m2))
        have hsub : (H m1).val ≤ (g m1 - g m2).roots := by
          rw [Multiset.le_iff_subset (H m1).nodup]
          intro x hx
          rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub,
            hagree m1 hm1 x hx, hagree m2 hm2 x (heq ▸ hx), sub_self]
        exact Multiset.card_le_card hsub
      rw [hH_card m1 hm1] at hcard_roots
      omega
    exact hginj hm1 hm2 (sub_eq_zero.mp hzero)
  calc M.card = (M.image H).card := (Finset.card_image_of_injOn hHinj).symm
    _ ≤ (G.powersetCard k).card := Finset.card_le_card fun S hS => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hS
        exact Finset.mem_powersetCard.mpr ⟨hH_sub m hm, hH_card m hm⟩
    _ = G.card.choose k := Finset.card_powersetCard k G

/-- At `k` hits, the centre `x ^ k` realizes all `G.card.choose k` subsets via
`f_S(X) = X ^ k - L_S(X)`. -/
theorem k_hit_attained_by_monomial {k : ℕ} (hk : 0 < k) (S : Finset F)
    (hcard : S.card = k) :
    let f := X ^ k - locPoly S
    f.natDegree < k ∧ (∀ s ∈ S, f.eval s = s ^ k) := by
  dsimp only
  constructor
  · have hL_monic := locPoly_monic S
    have hL_deg : (locPoly S).natDegree = k := by rw [locPoly_natDegree, hcard]
    have hle : (X ^ k - locPoly S).natDegree ≤ k - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      by_cases hgt : k < m
      · simp only [coeff_sub]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp; omega : (X ^ k).natDegree < m),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [hL_deg]; exact hgt : (locPoly S).natDegree < m),
          sub_self]
      · have hmeq : m = k := by omega
        rw [hmeq]
        simp only [coeff_sub]
        rw [Polynomial.coeff_X_pow_self,
          show (locPoly S).coeff k = 1 by
            have := hL_monic.leadingCoeff; rwa [Polynomial.leadingCoeff, hL_deg] at this,
          sub_self]
    omega
  · intro s hs
    simp [Polynomial.eval_sub, (locPoly_eval_eq_zero_iff S s).mpr hs]

/-- At `k + 1` hits (`exchanged-hits.md` §6), distinct `deg < k` polynomials each hitting `y` on
at least `k + 1` sites of `G` satisfy `M.card * (k + 1) ≤ G.card.choose k` (no two share a
`k`-subset of agreement sites). -/
theorem k_plus_one_hit_mul_le_choose {μ : Type*}
    (G : Finset F) (M : Finset μ) (H : μ → Finset F) (g : μ → Polynomial F)
    (y : F → F) (k : ℕ)
    (hH_sub : ∀ m ∈ M, H m ⊆ G) (hH_card : ∀ m ∈ M, k + 1 ≤ (H m).card)
    (hdeg : ∀ m ∈ M, (g m).natDegree < k)
    (hagree : ∀ m ∈ M, ∀ x ∈ H m, (g m).eval x = y x)
    (hginj : Set.InjOn g (M : Set μ)) :
    M.card * (k + 1) ≤ G.card.choose k := by
  classical
  let fam : μ → Finset (Finset F) := fun m => (H m).powersetCard k
  have hdisj : (M : Set μ).PairwiseDisjoint fam := by
    intro m1 hm1 m2 hm2 hne
    refine Finset.disjoint_left.mpr fun S hS1 hS2 => hne ?_
    have h1 := Finset.mem_powersetCard.mp hS1
    have h2 := Finset.mem_powersetCard.mp hS2
    have hdiff_deg : (g m1 - g m2).natDegree < k :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (hdeg m1 hm1) (hdeg m2 hm2))
    have hzero : g m1 - g m2 = 0 := by
      by_contra hne_p
      have hcard_roots : S.card ≤ (g m1 - g m2).natDegree := by
        refine le_trans ?_ (Polynomial.card_roots' (g m1 - g m2))
        have hsub : S.val ≤ (g m1 - g m2).roots := by
          rw [Multiset.le_iff_subset S.nodup]
          intro x hx
          rw [Polynomial.mem_roots hne_p, Polynomial.IsRoot, Polynomial.eval_sub,
            hagree m1 hm1 x (h1.1 hx), hagree m2 hm2 x (h2.1 hx), sub_self]
        exact Multiset.card_le_card hsub
      rw [h1.2] at hcard_roots
      omega
    exact hginj hm1 hm2 (sub_eq_zero.mp hzero)
  have hfam_sub : M.biUnion fam ⊆ G.powersetCard k := by
    intro S hS
    obtain ⟨m, hm, hSm⟩ := Finset.mem_biUnion.mp hS
    have h := Finset.mem_powersetCard.mp hSm
    exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans h.1 (hH_sub m hm), h.2⟩
  have hfam_card : ∀ m ∈ M, k + 1 ≤ (fam m).card := by
    intro m hm
    rw [Finset.card_powersetCard]
    calc k + 1 = (k + 1).choose k := (Nat.choose_succ_self_right k).symm
      _ ≤ (H m).card.choose k := Nat.choose_le_choose k (hH_card m hm)
  calc M.card * (k + 1)
      = ∑ _m ∈ M, (k + 1) := by simp
    _ ≤ ∑ m ∈ M, (fam m).card := Finset.sum_le_sum hfam_card
    _ = (M.biUnion fam).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (G.powersetCard k).card := Finset.card_le_card hfam_sub
    _ = G.card.choose k := Finset.card_powersetCard k G

end AdjacentFailures

end ProximityGap.ExchangedHitsAdjacent
