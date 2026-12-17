/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev

/-!
# Lane 10 (swarm 2026-12-16): the function-field analogue of the Gauss-period wall,
  and two bookkeeping no-gos for family/moment routes

This file is a **function-field / bookkeeping** result. It is *not* the production statement
(square-root cancellation for `μ_n ⊂ 𝔽_p^×`, `n = 2^30`), and it does not move it. It records
three exact facts used in the lane-10 report
(`docs/kb/swarm-2026-12-16/reports/lane-10.md`):

1. **Trace reduction (`sum_trace_eq_sum_base`).** For a finite extension `L/K` and a set `G ⊆ K`,
   the `L`-Gauss period of `G` with the trace character `ψ ∘ Tr_{L/K}` equals the `K`-Gauss
   period of `G` at the frequency `Tr_{L/K}(b)`. So in `𝔽_q[t]/(P) ≅ 𝔽_{q^d}` the Gauss period of
   a subgroup `μ_N` lives in the smallest field `𝔽_{q^e} ⊇ μ_N` (`e = ord_N q`), not in `𝔽_{q^d}`.

2. **Subfield unit groups have zero cancellation (`exists_subfield_period_eq_card`).** If
   `[L:K] ≥ 2` there is `b ≠ 0` in `L` with `∑_{x ∈ K^×} ψ(Tr(b x)) = |K| − 1 = |K^×|`.
   So, over a non-prime finite field (the function-field analogue `(𝔽_q[t]/P)^×`), *no* bound
   `max_{b≠0} |η_b(G)| ≤ C √|G|` can hold uniformly over multiplicative subgroups `G`: the
   statement must exclude subgroups that are unit groups of subfields (the finite-field shadow
   of the Kingsbury-Neuschotz ring obstruction, arXiv:2504.00363). Over the prime field `𝔽_p`
   there are no proper subfields, so this is an obstruction for the *analogue*, not for the
   production statement.

3. **Fixed-`q` function fields are far from prize shape (`two_pow_le_of_dvd_pow_sub_one`).**
   If `q` is odd and `2^k ∣ q^e − 1` (i.e. `μ_{2^k} ⊆ 𝔽_{q^e}`), then `2^k ≤ (q² − 1)·e`. Hence
   the smallest field containing `μ_N`, `N = 2^k`, has `Q = q^e ≥ q^{N/(q²−1)}`, so the density
   exponent `β = log Q / log N ≥ N log q / ((q²−1) log N) → ∞` for fixed `q`. The homological
   stability regime of arXiv:2606.26440 (fixed `q`, degree → ∞) therefore never meets the prize
   regime `β ∈ [5.3, 8.5]` at `N = 2^30`; prize-shaped function-field instances need
   `q² ≳ N / log N`, i.e. the large-`q` (Deligne) regime, where the conductor obstruction of the
   lane report applies.

4. **Fixed-depth moments certify nothing at prize shape (`fixedDepth_moment_compatible_trivial`).**
   For any depth `r` and family size `F ≥ n^r`, the diagonal-size moment input
   `∑_b x_b^{2r} ≤ F · n^r` is satisfied by a family with `max_b x_b = n` (no cancellation at all).
   At prize shape the frequency family has `F = p − 1 ≥ n^5`, so every *fixed*-depth `r ≤ 5`
   moment estimate (e.g. the `r = 2,3,4` moments of arXiv:2612.16798, Claim E(ii)) is compatible
   with the trivial bound; a moment route must reach depth `r ≳ log p` with Wick constants,
   which is the repo's DC-energy wall.

5. **Partial-subfield lower bound (`kerTr_sum_eta_re_ge`, `exists_ne_zero_period_re_ge`).**
   For any finite `G ⊆ L`: `Re ∑_{b ∈ ker Tr_{L/K}} η_b(G) ≥ |ker Tr| · |G ∩ K|`, hence some
   `b ≠ 0` has `Re η_b(G) ≥ (|S|·|G∩K| − |G|)/(|S| − 1)`, `S = ker Tr_{L/K}`. For `G = μ_N`,
   `N = 2^k`, `q` odd and `e = ord_N(q) ≥ 4`, the index-2 subfield `𝔽_{q^{e/2}}` contains
   `μ_{N/2}` (2-adic valuation count), so `max_{b≠0} |η_b(μ_N)| ≥ (N/2)(|S|−2)/(|S|−1)`: the
   function-field analogue of the square-root wall is **false** for every fixed odd `q` and every
   `N = 2^k ∤ q² − 1` (probe: `scripts/probes/s16_l10_family_vs_pointwise.py`, section [7]:
   `q = 3, N = 64, Q = 3^16`: `max |η| = 55 ≥ 32`). The prime field has no proper subfield, so
   this refutes the *analogue*, not the production statement; it shows any proof of the
   production statement must use primality of the field.

All statements are unconditional and axiom-clean.
-/

set_option autoImplicit false

open Finset

namespace ArkLib.ProximityGap.S16L10

section TraceReduction

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Trace reduction.** The `L`-period of a subset `G ⊆ K` with the trace character equals the
`K`-period at the traced frequency. -/
theorem sum_trace_eq_sum_base (ψ : AddChar K ℂ) (G : Finset K) (b : L) :
    (∑ x ∈ G, ψ (Algebra.trace K L (b * algebraMap K L x)))
      = ∑ x ∈ G, ψ (x * Algebra.trace K L b) := by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  congr 1
  have h : b * algebraMap K L x = x • b := by rw [Algebra.smul_def, mul_comm]
  rw [h, LinearMap.map_smul, smul_eq_mul]

/-- There is a nonzero element of trace zero once `[L:K] ≥ 2`. -/
theorem exists_ne_zero_trace_eq_zero [FiniteDimensional K L] (h : 2 ≤ Module.finrank K L) :
    ∃ b : L, b ≠ 0 ∧ Algebra.trace K L b = 0 := by
  have hlt : Module.finrank K K < Module.finrank K L := by
    rw [Module.finrank_self]; omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Algebra.trace K L) hlt
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨b, hb0, hb⟩

/-- **Subfield unit groups have zero cancellation.** If `[L:K] ≥ 2`, some nonzero frequency
`b ∈ L` makes the Gauss period of the multiplicative subgroup `K^× ⊆ L^×` equal to its
cardinality `|K| − 1`. -/
theorem exists_subfield_period_eq_card [FiniteDimensional K L] [Fintype K] [DecidableEq K]
    (ψ : AddChar K ℂ) (h : 2 ≤ Module.finrank K L) :
    ∃ b : L, b ≠ 0 ∧
      (∑ x ∈ (univ.filter (fun x : K => x ≠ 0)),
          ψ (Algebra.trace K L (b * algebraMap K L x)))
        = ((Fintype.card K - 1 : ℕ) : ℂ) := by
  obtain ⟨b, hb0, hb⟩ := exists_ne_zero_trace_eq_zero h
  refine ⟨b, hb0, ?_⟩
  rw [sum_trace_eq_sum_base, hb]
  simp only [mul_zero, AddChar.map_zero_eq_one, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have : (univ.filter (fun x : K => x ≠ 0)) = univ.erase 0 := by
    ext x; simp
  rw [this, card_erase_of_mem (mem_univ _), card_univ]

/-- Consequently no uniform Salem constant exists for subgroups of a non-prime finite field:
if `‖η_b‖ ≤ C √|G|` held for `G = K^×` at every nonzero `b`, then `C ≥ √|K^×|`. -/
theorem salem_constant_ge_of_subfield [FiniteDimensional K L] [Fintype K] [DecidableEq K]
    (ψ : AddChar K ℂ) (h : 2 ≤ Module.finrank K L) (C : ℝ)
    (hC : ∀ b : L, b ≠ 0 →
      ‖∑ x ∈ (univ.filter (fun x : K => x ≠ 0)), ψ (Algebra.trace K L (b * algebraMap K L x))‖
        ≤ C * Real.sqrt ((Fintype.card K - 1 : ℕ) : ℝ)) :
    Real.sqrt ((Fintype.card K - 1 : ℕ) : ℝ) ≤ C := by
  obtain ⟨b, hb0, hsum⟩ := exists_subfield_period_eq_card (L := L) ψ h
  have h1 := hC b hb0
  rw [hsum, Complex.norm_natCast] at h1
  set m : ℝ := ((Fintype.card K - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hs : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm
  rcases (Real.sqrt_nonneg m).eq_or_lt with h0 | hpos
  · rw [← h0]
    have : (0 : ℝ) ≤ C * Real.sqrt m := le_trans (Nat.cast_nonneg _) h1
    rw [← h0, mul_zero] at this
    -- `m = 0`: the statement `0 ≤ C` still needs an argument; use `h1` with `m = 0`.
    have hm0 : m = 0 := by nlinarith
    -- `Fintype.card K ≥ 2`, so `m ≥ 1`, contradiction.
    have hK : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have : (1 : ℝ) ≤ m := by
      simp only [m]; exact_mod_cast (by omega : 1 ≤ Fintype.card K - 1)
    linarith
  · have : Real.sqrt m * Real.sqrt m ≤ C * Real.sqrt m := by rw [hs]; exact h1
    exact le_of_mul_le_mul_right this hpos

end TraceReduction

section PartialSubfield

/-! ### A subgroup that meets a proper subfield has a large period

For `L/K` and `S = ker Tr_{L/K}`, summing the period `η_b(G) = ∑_{x∈G} ψ(Tr(b x))` over `b ∈ S`
gives, for each `x`, a character sum over the additive group `S`, which is `0` or `|S|`; it is
`|S|` whenever `x ∈ K`. Hence `Re ∑_{b∈S} η_b(G) ≥ |S| · |G ∩ K|`, and some nonzero `b ∈ S` has
`Re η_b(G) ≥ (|S|·|G∩K| − |G|)/(|S| − 1)`. For `G = μ_N` with `N = 2^k`, `q` odd fixed and
`ord_N(q) = e ≥ 4`, one has `μ_N ∩ 𝔽_{q^{e/2}} = μ_{N/2}`, so the function-field analogue of the
square-root wall fails by a factor `≥ √N` (`max_b |η_b| ≥ (N/2)(|S|−2)/(|S|−1)`). -/

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype L] [DecidableEq K]

/-- The additive subgroup `ker Tr_{L/K}`, as a finset. -/
noncomputable def kerTr (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype L]
    [DecidableEq K] : Finset L :=
  univ.filter (fun b => Algebra.trace K L b = 0)

theorem mem_kerTr {b : L} : b ∈ kerTr K L ↔ Algebra.trace K L b = 0 := by
  simp [kerTr]

/-- Translation invariance: `s = ψ(Tr(b₀ x)) · s` for `b₀ ∈ ker Tr`. -/
theorem kerTr_sum_translate (ψ : AddChar K ℂ) (x b0 : L) (hb0 : b0 ∈ kerTr K L) :
    (∑ b ∈ kerTr K L, ψ (Algebra.trace K L (b * x)))
      = ψ (Algebra.trace K L (b0 * x)) * ∑ b ∈ kerTr K L, ψ (Algebra.trace K L (b * x)) := by
  rw [Finset.mul_sum]
  have hb0' := (mem_kerTr (K := K)).mp hb0
  refine Finset.sum_nbij' (fun b => b - b0) (fun b => b + b0) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_coe, mem_kerTr] at hb ⊢
    rw [map_sub, hb, hb0', sub_zero]
  · intro b hb
    simp only [mem_coe, mem_kerTr] at hb ⊢
    rw [map_add, hb, hb0', add_zero]
  · intro b _; simp
  · intro b _; simp
  · intro b _
    rw [← AddChar.map_add_eq_mul, ← map_add]
    congr 2
    ring

/-- Each inner character sum over `ker Tr` is `0` or `|ker Tr|`. -/
theorem kerTr_sum_cases (ψ : AddChar K ℂ) (x : L) :
    (∑ b ∈ kerTr K L, ψ (Algebra.trace K L (b * x))) = 0 ∨
      (∑ b ∈ kerTr K L, ψ (Algebra.trace K L (b * x))) = ((kerTr K L).card : ℂ) := by
  by_cases hs : (∑ b ∈ kerTr K L, ψ (Algebra.trace K L (b * x))) = 0
  · exact Or.inl hs
  · right
    have h1 : ∀ b0 ∈ kerTr K L, ψ (Algebra.trace K L (b0 * x)) = 1 := by
      intro b0 hb0
      have h := kerTr_sum_translate ψ x b0 hb0
      have : (ψ (Algebra.trace K L (b0 * x)) - 1)
          * (∑ b ∈ kerTr K L, ψ (Algebra.trace K L (b * x))) = 0 := by
        rw [sub_mul, one_mul, ← h, sub_self]
      rcases mul_eq_zero.mp this with h' | h'
      · exact sub_eq_zero.mp h'
      · exact absurd h' hs
    rw [Finset.sum_congr rfl h1]
    simp

theorem kerTr_sum_re_nonneg (ψ : AddChar K ℂ) (x : L) :
    0 ≤ (∑ b ∈ kerTr K L, ψ (Algebra.trace K L (b * x))).re := by
  rcases kerTr_sum_cases ψ x with h | h <;> rw [h] <;> simp

theorem kerTr_sum_of_mem_base (ψ : AddChar K ℂ) (c : K) :
    (∑ b ∈ kerTr K L, ψ (Algebra.trace K L (b * algebraMap K L c)))
      = ((kerTr K L).card : ℂ) := by
  have h1 : ∀ b ∈ kerTr K L, ψ (Algebra.trace K L (b * algebraMap K L c)) = 1 := by
    intro b hb
    have hb' := (mem_kerTr (K := K)).mp hb
    have : b * algebraMap K L c = c • b := by rw [Algebra.smul_def, mul_comm]
    rw [this, LinearMap.map_smul, hb', smul_zero, AddChar.map_zero_eq_one]
  rw [Finset.sum_congr rfl h1]
  simp

open Classical in
/-- **Averaged lower bound.** `Re ∑_{b ∈ ker Tr} η_b(G) ≥ |ker Tr| · |G ∩ K|`. -/
theorem kerTr_sum_eta_re_ge (ψ : AddChar K ℂ) (G : Finset L) :
    ((kerTr K L).card : ℝ) * (G.filter (fun x => x ∈ Set.range (algebraMap K L))).card
      ≤ (∑ b ∈ kerTr K L, ∑ x ∈ G, ψ (Algebra.trace K L (b * x))).re := by
  classical
  rw [Finset.sum_comm, Complex.re_sum]
  rw [← Finset.sum_filter_add_sum_filter_not G (fun x => x ∈ Set.range (algebraMap K L))]
  have hA : ∑ x ∈ G.filter (fun x => x ∈ Set.range (algebraMap K L)),
      (∑ b ∈ kerTr K L, ψ (Algebra.trace K L (b * x))).re
        = ((kerTr K L).card : ℝ) * (G.filter (fun x => x ∈ Set.range (algebraMap K L))).card := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    obtain ⟨c, rfl⟩ := (Finset.mem_filter.mp hx).2
    rw [kerTr_sum_of_mem_base]
    simp
  have hB : 0 ≤ ∑ x ∈ G.filter (fun x => x ∉ Set.range (algebraMap K L)),
      (∑ b ∈ kerTr K L, ψ (Algebra.trace K L (b * x))).re :=
    Finset.sum_nonneg (fun x _ => kerTr_sum_re_nonneg ψ x)
  linarith

open Classical in
/-- **A subgroup meeting a proper subfield has a large period at some nonzero frequency.**
If `ker Tr_{L/K}` has at least two elements, some `b ≠ 0` with `Tr b = 0` satisfies
`(|S| · |G ∩ K| − |G|) / (|S| − 1) ≤ Re η_b(G)`, `S = ker Tr`. -/
theorem exists_ne_zero_period_re_ge (ψ : AddChar K ℂ) (G : Finset L)
    (hS : 2 ≤ (kerTr K L).card) :
    ∃ b ∈ kerTr K L, b ≠ 0 ∧
      (((kerTr K L).card : ℝ) * (G.filter (fun x => x ∈ Set.range (algebraMap K L))).card
          - G.card) / (((kerTr K L).card : ℝ) - 1)
        ≤ (∑ x ∈ G, ψ (Algebra.trace K L (b * x))).re := by
  classical
  set S := kerTr K L with hSdef
  set gK : ℝ := ((G.filter (fun x => x ∈ Set.range (algebraMap K L))).card : ℝ)
  have h0 : (0 : L) ∈ S := by rw [hSdef, mem_kerTr]; simp
  have htot := kerTr_sum_eta_re_ge ψ G
  rw [← Finset.add_sum_erase S _ h0] at htot
  have hη0 : (∑ x ∈ G, ψ (Algebra.trace K L (0 * x))).re = G.card := by
    simp
  rw [Complex.add_re, hη0, Complex.re_sum] at htot
  set T := S.erase 0
  have hTcard : (T.card : ℝ) = (S.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem h0]; push_cast [show 1 ≤ S.card by omega]; ring
  have hTpos : (0 : ℝ) < (S.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  by_contra hcon
  push Not at hcon
  have hlt : ∑ b ∈ T, (∑ x ∈ G, ψ (Algebra.trace K L (b * x))).re
      < ∑ _b ∈ T, ((S.card : ℝ) * gK - G.card) / ((S.card : ℝ) - 1) := by
    apply Finset.sum_lt_sum_of_nonempty
    · have : 1 ≤ T.card := by rw [Finset.card_erase_of_mem h0]; omega
      exact Finset.card_pos.mp this
    · intro b hb
      exact hcon b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  rw [Finset.sum_const, nsmul_eq_mul, hTcard, mul_div_cancel₀ _ hTpos.ne'] at hlt
  linarith

end PartialSubfield

section TwoAdicOrder

/-- **Fixed-`q` function fields are thin.** If `q` is odd and `2^k ∣ q^e − 1` then
`2^k ≤ (q² − 1) · e`. (Lifting-the-exponent at `p = 2`.) -/
theorem two_pow_le_of_dvd_pow_sub_one {q e k : ℕ} (hq : ¬ 2 ∣ q) (hq1 : 1 < q) (he : 0 < e)
    (hdvd : 2 ^ k ∣ q ^ e - 1) : 2 ^ k ≤ (q ^ 2 - 1) * e := by
  -- pass to the even exponent `2e`
  have hdvd2 : 2 ^ k ∣ q ^ (2 * e) - 1 := by
    have : q ^ e - 1 ∣ q ^ (2 * e) - 1 := by
      have h2 : q ^ (2 * e) - 1 = (q ^ e + 1) * (q ^ e - 1) := by
        rw [show q ^ (2 * e) = (q ^ e) ^ 2 by rw [← pow_mul, mul_comm]]
        rw [← Nat.sq_sub_sq, one_pow]
      rw [h2]; exact Dvd.intro_left _ rfl
    exact dvd_trans hdvd this
  have hxy : 2 ∣ q - 1 := by
    rcases Nat.even_or_odd q with h | h
    · exact absurd (even_iff_two_dvd.mp h) hq
    · exact (Nat.Odd.sub_odd h odd_one).two_dvd
  have hLTE := Nat.two_pow_sub_pow (x := q) (y := 1) hxy hq (n := 2 * e) (even_two_mul e)
  simp only [one_pow] at hLTE
  have hk : (k : ℕ∞) ≤ emultiplicity 2 (q ^ (2 * e) - 1) :=
    (pow_dvd_iff_le_emultiplicity).mp hdvd2
  have hprime : Prime (2 : ℕ) := Nat.prime_two.prime
  have hprod : emultiplicity 2 ((q + 1) * (q - 1) * (2 * e))
      = emultiplicity 2 (q + 1) + emultiplicity 2 (q - 1) + emultiplicity 2 (2 * e) := by
    rw [emultiplicity_mul hprime, emultiplicity_mul hprime]
  have hk1 : ((k + 1 : ℕ) : ℕ∞) ≤ emultiplicity 2 ((q + 1) * (q - 1) * (2 * e)) := by
    rw [hprod, ← hLTE]
    push_cast
    exact add_le_add hk le_rfl
  have hdvd3 : 2 ^ (k + 1) ∣ (q + 1) * (q - 1) * (2 * e) :=
    (pow_dvd_iff_le_emultiplicity).mpr hk1
  have hfac : (q + 1) * (q - 1) * (2 * e) = 2 * ((q ^ 2 - 1) * e) := by
    have : (q + 1) * (q - 1) = q ^ 2 - 1 := by
      rw [← Nat.sq_sub_sq, one_pow]
    rw [this]; ring
  rw [hfac, pow_succ, mul_comm (2 ^ k) 2] at hdvd3
  have hdvd4 : 2 ^ k ∣ (q ^ 2 - 1) * e := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd3
  have hpos : 0 < (q ^ 2 - 1) * e := by
    apply Nat.mul_pos _ he
    have : 4 ≤ q ^ 2 := by nlinarith
    omega
  exact Nat.le_of_dvd hpos hdvd4

end TwoAdicOrder

section FixedDepth

/-- **Fixed-depth moment inputs are compatible with zero cancellation.** For any depth `r ≥ 1`
and family size `F` with `n^r ≤ F`, the family `x = (n, 0, …, 0)` satisfies the diagonal-size
moment bound `∑_b x_b^{2r} ≤ F · n^r` and has maximum `n`. -/
theorem fixedDepth_moment_compatible_trivial (n : ℝ) (hn : 0 ≤ n) (r F : ℕ) (hr : 0 < r)
    (hF0 : 0 < F) (hF : n ^ r ≤ (F : ℝ)) :
    ∃ x : Fin F → ℝ, (∀ b, 0 ≤ x b) ∧ (∑ b, x b ^ (2 * r)) ≤ (F : ℝ) * n ^ r ∧
      ∃ b0, x b0 = n := by
  classical
  let b0 : Fin F := ⟨0, hF0⟩
  refine ⟨fun b => if b = b0 then n else 0, ?_, ?_, b0, by simp⟩
  · intro b; by_cases h : b = b0 <;> simp [h, hn]
  · have hsum : (∑ b : Fin F, (if b = b0 then n else 0) ^ (2 * r)) = n ^ (2 * r) := by
      rw [Finset.sum_eq_single b0]
      · simp
      · intro b _ hb
        simp only [hb, ite_false]
        exact zero_pow (by omega)
      · simp
    rw [hsum, two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right hF (pow_nonneg hn r)

end FixedDepth

#print axioms sum_trace_eq_sum_base
#print axioms exists_subfield_period_eq_card
#print axioms salem_constant_ge_of_subfield
#print axioms two_pow_le_of_dvd_pow_sub_one
#print axioms fixedDepth_moment_compatible_trivial
#print axioms kerTr_sum_eta_re_ge
#print axioms exists_ne_zero_period_re_ge

end ArkLib.ProximityGap.S16L10
